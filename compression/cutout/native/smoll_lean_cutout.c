/*
 * SMOLLSRC1 native Lean-source cutout.
 *
 * The executable performs only deterministic source discovery, framing,
 * hashing, verification and reconstruction.  It never invokes Lean, Lake,
 * Python, tar, a shell, Docker, or a network client.
 */
#define _POSIX_C_SOURCE 200809L
#include <dirent.h>
#include <errno.h>
#include <openssl/evp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>

enum {
    STAGE_COUNT = 3,
    MAX_FILES = 2048,
    MAX_RELATIVE = 1024,
    MAX_FULL_PATH = 4096,
    BUFFER_SIZE = 65536,
    DIGEST_SIZE = 32
};

static const uint64_t MAX_FILE_SIZE = UINT64_C(128) * 1024U * 1024U;
static const uint64_t MAX_STAGE_SIZE = UINT64_C(1024) * 1024U * 1024U;
static const unsigned char MAGIC[16] = {
    'S','M','O','L','L','S','R','C','1',0,0,0,0,0,0,0
};
static const char *const STAGE_NAMES[STAGE_COUNT] = {
    "stage1.spectral-prefix",
    "stage2.row-mass",
    "stage3.cofinal-link"
};

typedef struct {
    char path[MAX_RELATIVE];
    uint64_t size;
    unsigned char digest[DIGEST_SIZE];
    unsigned stage;
} Source;

static Source sources[MAX_FILES];
static size_t source_count;

static void fatal(const char *message) {
    fprintf(stderr, "SMOLL_LEAN_CUTOUT_REJECTED: %s\n", message);
    exit(EXIT_FAILURE);
}

static void require_true(int condition, const char *message) {
    if (!condition) fatal(message);
}

static void join_path(char out[MAX_FULL_PATH], const char *root, const char *relative) {
    int written = snprintf(out, MAX_FULL_PATH, "%s/%s", root, relative);
    if (written < 0 || (size_t)written >= MAX_FULL_PATH)
        fatal("filesystem path exceeds bounded buffer");
}

static int starts_with(const char *text, const char *prefix) {
    size_t length = strlen(prefix);
    return strncmp(text, prefix, length) == 0;
}

static int ends_with(const char *text, const char *suffix) {
    size_t text_length = strlen(text), suffix_length = strlen(suffix);
    return text_length >= suffix_length &&
        strcmp(text + text_length - suffix_length, suffix) == 0;
}

static int valid_relative_path(const char *path) {
    const char *segment;
    const char *cursor;
    if (path == NULL || *path == '\0' || path[0] == '/' ||
        strlen(path) >= MAX_RELATIVE || strchr(path, '\\') != NULL ||
        strchr(path, '\n') != NULL || strchr(path, '\r') != NULL)
        return 0;
    segment = path;
    for (cursor = path; ; ++cursor) {
        if (*cursor == '/' || *cursor == '\0') {
            size_t length = (size_t)(cursor - segment);
            if (length == 0U || (length == 1U && segment[0] == '.') ||
                (length == 2U && segment[0] == '.' && segment[1] == '.'))
                return 0;
            if (*cursor == '\0') break;
            segment = cursor + 1;
        }
    }
    return 1;
}

static unsigned classify_source(const char *path) {
    if (strcmp(path, "OriginTrace.lean") == 0 ||
        starts_with(path, "AWPIRH/") ||
        starts_with(path, "AngularMaster/") ||
        starts_with(path, "RH_HilbertLimit/") ||
        starts_with(path, "RiemannHypothesis/") ||
        starts_with(path, "W9Certificate/"))
        return 1U;
    if (strcmp(path, "SmollReemanian.lean") == 0 ||
        starts_with(path, "SmollReemanian/"))
        return 2U;
    if (starts_with(path, "ci/") || starts_with(path, "candidates/"))
        return 3U;
    return 0U;
}

static int ignored_top_level(const char *name) {
    return strcmp(name, "ci-results") == 0 ||
        strcmp(name, "compression-ci") == 0;
}

static EVP_MD_CTX *sha_begin(void) {
    EVP_MD_CTX *context = EVP_MD_CTX_new();
    if (context == NULL) fatal("SHA-256 allocation failed");
    if (EVP_DigestInit_ex(context, EVP_sha256(), NULL) != 1) {
        EVP_MD_CTX_free(context);
        fatal("SHA-256 initialization failed");
    }
    return context;
}

static void sha_add(EVP_MD_CTX *context, const void *data, size_t length) {
    require_true(EVP_DigestUpdate(context, data, length) == 1,
                 "SHA-256 update failed");
}

static void sha_finish(EVP_MD_CTX *context, unsigned char out[DIGEST_SIZE]) {
    unsigned int length = 0U;
    int ok = EVP_DigestFinal_ex(context, out, &length);
    EVP_MD_CTX_free(context);
    require_true(ok == 1 && length == DIGEST_SIZE,
                 "SHA-256 finalization failed");
}

static void checksum_file(const char *path, unsigned char out[DIGEST_SIZE]) {
    FILE *file = fopen(path, "rb");
    EVP_MD_CTX *context;
    unsigned char buffer[BUFFER_SIZE];
    size_t count;
    if (file == NULL) fatal("cannot open Lean source for hashing");
    context = sha_begin();
    while ((count = fread(buffer, 1U, sizeof(buffer), file)) > 0U)
        sha_add(context, buffer, count);
    require_true(!ferror(file), "Lean source read failed while hashing");
    require_true(fclose(file) == 0, "Lean source close failed");
    sha_finish(context, out);
}

static void scan_directory(const char *root, const char *prefix) {
    char directory_path[MAX_FULL_PATH];
    DIR *directory;
    struct dirent *entry;
    if (*prefix != '\0') join_path(directory_path, root, prefix);
    else {
        int written = snprintf(directory_path, sizeof(directory_path), "%s", root);
        if (written < 0 || (size_t)written >= sizeof(directory_path))
            fatal("source root exceeds bounded buffer");
    }
    directory = opendir(directory_path);
    if (directory == NULL) fatal("cannot open source directory");
    while ((entry = readdir(directory)) != NULL) {
        char relative[MAX_RELATIVE];
        char full[MAX_FULL_PATH];
        struct stat status;
        int written;
        unsigned stage;
        if (strcmp(entry->d_name, ".") == 0 ||
            strcmp(entry->d_name, "..") == 0)
            continue;
        if (entry->d_name[0] == '.') continue;
        if (*prefix == '\0' && ignored_top_level(entry->d_name)) continue;
        written = *prefix != '\0'
            ? snprintf(relative, sizeof(relative), "%s/%s", prefix, entry->d_name)
            : snprintf(relative, sizeof(relative), "%s", entry->d_name);
        if (written < 0 || (size_t)written >= sizeof(relative)) {
            (void)closedir(directory);
            fatal("relative source path exceeds bounded buffer");
        }
        join_path(full, root, relative);
        if (lstat(full, &status) != 0) {
            (void)closedir(directory);
            fatal("cannot stat source-tree entry");
        }
        if (S_ISLNK(status.st_mode)) {
            (void)closedir(directory);
            fatal("source-tree symlink is forbidden");
        }
        if (S_ISDIR(status.st_mode)) {
            scan_directory(root, relative);
        } else if (S_ISREG(status.st_mode)) {
            if (!ends_with(relative, ".lean")) continue;
            require_true(valid_relative_path(relative),
                         "invalid Lean source path");
            stage = classify_source(relative);
            if (stage == 0U) {
                (void)closedir(directory);
                fatal("Lean source is outside the admitted three-stage partition");
            }
            if (source_count >= MAX_FILES || status.st_size < 0) {
                (void)closedir(directory);
                fatal("Lean source count or size exceeds bound");
            }
            require_true((uint64_t)status.st_size <= MAX_FILE_SIZE,
                         "individual Lean source exceeds 128 MiB");
            memcpy(sources[source_count].path, relative, strlen(relative) + 1U);
            sources[source_count].size = (uint64_t)status.st_size;
            sources[source_count].stage = stage;
            checksum_file(full, sources[source_count].digest);
            ++source_count;
        } else {
            (void)closedir(directory);
            fatal("nonregular source-tree entry is forbidden");
        }
    }
    require_true(closedir(directory) == 0, "cannot close source directory");
}

static int compare_sources(const void *left, const void *right) {
    const Source *a = (const Source *)left;
    const Source *b = (const Source *)right;
    if (a->stage < b->stage) return -1;
    if (a->stage > b->stage) return 1;
    return strcmp(a->path, b->path);
}

static void put_le16(unsigned char out[2], uint16_t value) {
    out[0] = (unsigned char)value;
    out[1] = (unsigned char)(value >> 8U);
}

static void put_le32(unsigned char out[4], uint32_t value) {
    unsigned int index;
    for (index = 0U; index < 4U; ++index)
        out[index] = (unsigned char)(value >> (8U * index));
}

static void put_le64(unsigned char out[8], uint64_t value) {
    unsigned int index;
    for (index = 0U; index < 8U; ++index)
        out[index] = (unsigned char)(value >> (8U * index));
}

static uint16_t get_le16(const unsigned char in[2]) {
    return (uint16_t)((uint16_t)in[0] | ((uint16_t)in[1] << 8U));
}

static uint32_t get_le32(const unsigned char in[4]) {
    return (uint32_t)in[0] |
        ((uint32_t)in[1] << 8U) |
        ((uint32_t)in[2] << 16U) |
        ((uint32_t)in[3] << 24U);
}

static uint64_t get_le64(const unsigned char in[8]) {
    uint64_t value = 0U;
    unsigned int index;
    for (index = 0U; index < 8U; ++index)
        value |= (uint64_t)in[index] << (8U * index);
    return value;
}

static void write_prefix(FILE *file, EVP_MD_CTX *overall,
                         const void *data, size_t length) {
    if (length != 0U && fwrite(data, 1U, length, file) != length)
        fatal("source-bundle write failed");
    sha_add(overall, data, length);
}

static void read_prefix(FILE *file, EVP_MD_CTX *overall,
                        void *data, size_t length) {
    if (length != 0U && fread(data, 1U, length, file) != length)
        fatal("source bundle is truncated");
    sha_add(overall, data, length);
}

static void create_new_directory(const char *path, const char *error) {
    if (mkdir(path, 0755) != 0) {
        if (errno == EEXIST) fatal(error);
        fatal("cannot create output directory");
    }
}

static void write_stage_bundle(const char *root, const char *output,
                               unsigned stage, size_t count) {
    char bundle_path[MAX_FULL_PATH];
    FILE *bundle;
    EVP_MD_CTX *overall;
    unsigned char version[4], tag[4], count_bytes[4];
    unsigned char buffer[BUFFER_SIZE];
    size_t index;
    join_path(bundle_path, output, STAGE_NAMES[stage - 1U]);
    bundle = fopen(bundle_path, "wbx");
    if (bundle == NULL) fatal("cannot create stage bundle");
    overall = sha_begin();
    put_le32(version, 1U);
    tag[0] = (unsigned char)stage;
    tag[1] = tag[2] = tag[3] = 0U;
    put_le32(count_bytes, (uint32_t)count);
    write_prefix(bundle, overall, MAGIC, sizeof(MAGIC));
    write_prefix(bundle, overall, version, sizeof(version));
    write_prefix(bundle, overall, tag, sizeof(tag));
    write_prefix(bundle, overall, count_bytes, sizeof(count_bytes));
    for (index = 0U; index < source_count; ++index) {
        Source *source = &sources[index];
        char source_path[MAX_FULL_PATH];
        FILE *input;
        EVP_MD_CTX *rehash;
        unsigned char observed[DIGEST_SIZE];
        unsigned char name_length[2], size_bytes[8];
        uint64_t remaining;
        size_t path_length;
        if (source->stage != stage) continue;
        path_length = strlen(source->path);
        require_true(path_length <= UINT16_MAX,
                     "Lean source path exceeds wire-format bound");
        put_le16(name_length, (uint16_t)path_length);
        put_le64(size_bytes, source->size);
        write_prefix(bundle, overall, name_length, sizeof(name_length));
        write_prefix(bundle, overall, size_bytes, sizeof(size_bytes));
        write_prefix(bundle, overall, source->digest, DIGEST_SIZE);
        write_prefix(bundle, overall, source->path, path_length);
        join_path(source_path, root, source->path);
        input = fopen(source_path, "rb");
        if (input == NULL) fatal("cannot reopen Lean source");
        rehash = sha_begin();
        remaining = source->size;
        while (remaining > 0U) {
            size_t needed = remaining > BUFFER_SIZE ? BUFFER_SIZE : (size_t)remaining;
            require_true(fread(buffer, 1U, needed, input) == needed,
                         "Lean source changed or became truncated");
            sha_add(rehash, buffer, needed);
            write_prefix(bundle, overall, buffer, needed);
            remaining -= needed;
        }
        require_true(fgetc(input) == EOF && !ferror(input),
                     "Lean source length changed during cutout");
        require_true(fclose(input) == 0, "Lean source close failed");
        sha_finish(rehash, observed);
        require_true(memcmp(observed, source->digest, DIGEST_SIZE) == 0,
                     "Lean source changed during cutout");
    }
    {
        unsigned char trailer[DIGEST_SIZE];
        sha_finish(overall, trailer);
        require_true(fwrite(trailer, 1U, DIGEST_SIZE, bundle) == DIGEST_SIZE,
                     "source-bundle trailer write failed");
    }
    require_true(fclose(bundle) == 0, "source-bundle close failed");
}

static void build_cutout(const char *root, const char *output) {
    size_t counts[STAGE_COUNT] = {0U, 0U, 0U};
    uint64_t totals[STAGE_COUNT] = {0U, 0U, 0U};
    size_t index;
    source_count = 0U;
    scan_directory(root, "");
    require_true(source_count > 0U, "no Lean sources were found");
    qsort(sources, source_count, sizeof(sources[0]), compare_sources);
    for (index = 0U; index < source_count; ++index) {
        unsigned stage = sources[index].stage;
        if (index > 0U && sources[index - 1U].stage == stage &&
            strcmp(sources[index - 1U].path, sources[index].path) >= 0)
            fatal("duplicate or unsorted Lean source path");
        require_true(sources[index].size <= MAX_STAGE_SIZE - totals[stage - 1U],
                     "stage source payload exceeds 1 GiB");
        totals[stage - 1U] += sources[index].size;
        ++counts[stage - 1U];
    }
    for (index = 0U; index < STAGE_COUNT; ++index)
        require_true(counts[index] > 0U, "one source stage is empty");
    create_new_directory(output, "cutout output directory already exists");
    for (index = 0U; index < STAGE_COUNT; ++index)
        write_stage_bundle(root, output, (unsigned)index + 1U, counts[index]);
    printf("SMOLL_LEAN_CUTOUT_BUILD=PASS FILES=%zu STAGE1=%zu STAGE2=%zu STAGE3=%zu\n",
           source_count, counts[0], counts[1], counts[2]);
}

static void mkdir_checked(const char *path) {
    struct stat status;
    if (mkdir(path, 0755) == 0) return;
    if (errno != EEXIST) fatal("cannot create reconstructed directory");
    if (lstat(path, &status) != 0 || !S_ISDIR(status.st_mode) ||
        S_ISLNK(status.st_mode))
        fatal("reconstruction component is not a safe directory");
}

static void ensure_parents(const char *target, size_t root_length) {
    char path[MAX_FULL_PATH];
    size_t length = strlen(target), index;
    if (length >= sizeof(path)) fatal("reconstruction path exceeds bound");
    memcpy(path, target, length + 1U);
    for (index = root_length + 1U; index < length; ++index) {
        if (path[index] == '/') {
            path[index] = '\0';
            mkdir_checked(path);
            path[index] = '/';
        }
    }
}

static size_t verify_stage_bundle(const char *directory, unsigned stage,
                                  const char *destination) {
    char bundle_path[MAX_FULL_PATH];
    FILE *bundle;
    EVP_MD_CTX *overall;
    unsigned char magic[16], version[4], tag[4], count_bytes[4];
    uint32_t count, index;
    uint64_t total = 0U;
    char previous[MAX_RELATIVE] = "";
    unsigned char buffer[BUFFER_SIZE];
    join_path(bundle_path, directory, STAGE_NAMES[stage - 1U]);
    bundle = fopen(bundle_path, "rb");
    if (bundle == NULL) fatal("cannot open source stage bundle");
    overall = sha_begin();
    read_prefix(bundle, overall, magic, sizeof(magic));
    read_prefix(bundle, overall, version, sizeof(version));
    read_prefix(bundle, overall, tag, sizeof(tag));
    read_prefix(bundle, overall, count_bytes, sizeof(count_bytes));
    require_true(memcmp(magic, MAGIC, sizeof(MAGIC)) == 0,
                 "invalid source-bundle magic");
    require_true(get_le32(version) == 1U,
                 "unsupported source-bundle version");
    require_true(tag[0] == stage && tag[1] == 0U && tag[2] == 0U && tag[3] == 0U,
                 "wrong source-bundle stage or reserved bytes");
    count = get_le32(count_bytes);
    require_true(count > 0U && count <= MAX_FILES,
                 "invalid source-bundle file count");
    for (index = 0U; index < count; ++index) {
        unsigned char name_length_bytes[2], size_bytes[8];
        unsigned char expected[DIGEST_SIZE], observed[DIGEST_SIZE];
        uint16_t name_length;
        uint64_t size, remaining;
        char relative[MAX_RELATIVE];
        EVP_MD_CTX *file_hash;
        FILE *output = NULL;
        read_prefix(bundle, overall, name_length_bytes, sizeof(name_length_bytes));
        read_prefix(bundle, overall, size_bytes, sizeof(size_bytes));
        read_prefix(bundle, overall, expected, DIGEST_SIZE);
        name_length = get_le16(name_length_bytes);
        size = get_le64(size_bytes);
        require_true(name_length > 0U && name_length < MAX_RELATIVE,
                     "invalid bundled source path length");
        require_true(size <= MAX_FILE_SIZE,
                     "bundled source exceeds 128 MiB");
        require_true(size <= MAX_STAGE_SIZE - total,
                     "bundled stage exceeds 1 GiB");
        total += size;
        read_prefix(bundle, overall, relative, name_length);
        relative[name_length] = '\0';
        require_true(valid_relative_path(relative) && ends_with(relative, ".lean"),
                     "invalid bundled Lean source path");
        require_true(classify_source(relative) == stage,
                     "bundled Lean source belongs to another stage");
        require_true(index == 0U || strcmp(previous, relative) < 0,
                     "bundled Lean paths are duplicated or unsorted");
        memcpy(previous, relative, name_length + 1U);
        if (destination != NULL) {
            char target[MAX_FULL_PATH];
            join_path(target, destination, relative);
            ensure_parents(target, strlen(destination));
            output = fopen(target, "wbx");
            if (output == NULL) fatal("cannot create reconstructed Lean source");
        }
        file_hash = sha_begin();
        remaining = size;
        while (remaining > 0U) {
            size_t needed = remaining > BUFFER_SIZE ? BUFFER_SIZE : (size_t)remaining;
            read_prefix(bundle, overall, buffer, needed);
            sha_add(file_hash, buffer, needed);
            if (output != NULL && fwrite(buffer, 1U, needed, output) != needed)
                fatal("reconstructed Lean source write failed");
            remaining -= needed;
        }
        if (output != NULL)
            require_true(fclose(output) == 0,
                         "reconstructed Lean source close failed");
        sha_finish(file_hash, observed);
        require_true(memcmp(expected, observed, DIGEST_SIZE) == 0,
                     "bundled Lean source SHA-256 mismatch");
    }
    {
        unsigned char expected[DIGEST_SIZE], observed[DIGEST_SIZE];
        int trailing;
        sha_finish(overall, observed);
        require_true(fread(expected, 1U, DIGEST_SIZE, bundle) == DIGEST_SIZE,
                     "source-bundle trailer is truncated");
        require_true(memcmp(expected, observed, DIGEST_SIZE) == 0,
                     "source-bundle prefix SHA-256 mismatch");
        trailing = fgetc(bundle);
        require_true(trailing == EOF && !ferror(bundle),
                     "trailing source-bundle bytes are forbidden");
    }
    require_true(fclose(bundle) == 0, "source-bundle close failed");
    return (size_t)count;
}

static void verify_cutout(const char *directory) {
    size_t counts[STAGE_COUNT];
    size_t index;
    for (index = 0U; index < STAGE_COUNT; ++index)
        counts[index] = verify_stage_bundle(directory, (unsigned)index + 1U, NULL);
    printf("SMOLL_LEAN_CUTOUT_VERIFY=PASS FILES=%zu STAGE1=%zu STAGE2=%zu STAGE3=%zu\n",
           counts[0] + counts[1] + counts[2], counts[0], counts[1], counts[2]);
}

static void unpack_cutout(const char *directory, const char *destination) {
    size_t counts[STAGE_COUNT];
    size_t index;
    create_new_directory(destination, "reconstruction destination already exists");
    for (index = 0U; index < STAGE_COUNT; ++index)
        counts[index] = verify_stage_bundle(directory, (unsigned)index + 1U,
                                            destination);
    printf("SMOLL_LEAN_CUTOUT_UNPACK=PASS FILES=%zu STAGE1=%zu STAGE2=%zu STAGE3=%zu\n",
           counts[0] + counts[1] + counts[2], counts[0], counts[1], counts[2]);
}

static void usage(const char *program) {
    fprintf(stderr,
        "usage:\n"
        "  %s build SOURCE_ROOT NEW_STAGE_DIRECTORY\n"
        "  %s verify STAGE_DIRECTORY\n"
        "  %s unpack STAGE_DIRECTORY NEW_SOURCE_ROOT\n",
        program, program, program);
}

int main(int argc, char **argv) {
    if (argc == 4 && strcmp(argv[1], "build") == 0) {
        build_cutout(argv[2], argv[3]);
        return EXIT_SUCCESS;
    }
    if (argc == 3 && strcmp(argv[1], "verify") == 0) {
        verify_cutout(argv[2]);
        return EXIT_SUCCESS;
    }
    if (argc == 4 && strcmp(argv[1], "unpack") == 0) {
        unpack_cutout(argv[2], argv[3]);
        return EXIT_SUCCESS;
    }
    usage(argv[0]);
    return EXIT_FAILURE;
}
