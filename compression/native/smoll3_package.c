/*
 * SMOLL3PKG1 native C11 transport.
 *
 * This program validates only lossless package structure and integrity.
 * It never claims mathematical soundness and never invokes Lean, Lake,
 * Python, Docker, tar, a shell, or a network client.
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

#if !defined(UINT64_C)
#error "A C11 uint64_t implementation is required"
#endif

enum {
    STAGE_COUNT = 3,
    DIGEST_SIZE = 32,
    BUFFER_SIZE = 65536,
    PATH_BUFFER = 4096,
    NAME_BUFFER = 96
};

static const uint64_t MAX_STAGE_SIZE = UINT64_C(256) * 1024U * 1024U;
static const uint64_t MAX_TOTAL_SIZE = UINT64_C(512) * 1024U * 1024U;
static const unsigned char MAGIC[16] = {
    'S', 'M', 'O', 'L', 'L', '3', 'P', 'K', 'G', '1', 0, 0, 0, 0, 0, 0
};

struct stage_spec {
    unsigned char id;
    const char *name;
};

struct stage_meta {
    uint64_t size;
    unsigned char digest[DIGEST_SIZE];
};

static const struct stage_spec STAGES[STAGE_COUNT] = {
    {1U, "stage1.spectral-prefix"},
    {2U, "stage2.row-mass"},
    {3U, "stage3.cofinal-link"}
};

static void reject(const char *message) {
    fprintf(stderr, "SMOLL3_REJECTED: %s\n", message);
    exit(EXIT_FAILURE);
}

static void require_true(int condition, const char *message) {
    if (!condition) {
        reject(message);
    }
}

static void join_path(char out[PATH_BUFFER], const char *root, const char *name) {
    int written = snprintf(out, PATH_BUFFER, "%s/%s", root, name);
    if (written < 0 || written >= PATH_BUFFER) {
        reject("path exceeds bounded buffer");
    }
}

static EVP_MD_CTX *sha256_begin(void) {
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    if (ctx == NULL) {
        reject("SHA-256 context allocation failed");
    }
    if (EVP_DigestInit_ex(ctx, EVP_sha256(), NULL) != 1) {
        EVP_MD_CTX_free(ctx);
        reject("SHA-256 initialization failed");
    }
    return ctx;
}

static void sha256_add(EVP_MD_CTX *ctx, const void *data, size_t length) {
    if (EVP_DigestUpdate(ctx, data, length) != 1) {
        reject("SHA-256 update failed");
    }
}

static void sha256_finish(EVP_MD_CTX *ctx, unsigned char out[DIGEST_SIZE]) {
    unsigned int length = 0U;
    int ok = EVP_DigestFinal_ex(ctx, out, &length);
    EVP_MD_CTX_free(ctx);
    require_true(ok == 1 && length == DIGEST_SIZE, "SHA-256 finalization failed");
}

static void put_le16(unsigned char out[2], uint16_t value) {
    out[0] = (unsigned char)value;
    out[1] = (unsigned char)(value >> 8U);
}

static void put_le32(unsigned char out[4], uint32_t value) {
    unsigned int i;
    for (i = 0U; i < 4U; ++i) {
        out[i] = (unsigned char)(value >> (8U * i));
    }
}

static void put_le64(unsigned char out[8], uint64_t value) {
    unsigned int i;
    for (i = 0U; i < 8U; ++i) {
        out[i] = (unsigned char)(value >> (8U * i));
    }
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
    unsigned int i;
    for (i = 0U; i < 8U; ++i) {
        value |= (uint64_t)in[i] << (8U * i);
    }
    return value;
}

static void write_prefix(FILE *file, EVP_MD_CTX *overall, const void *data, size_t length) {
    if (length != 0U && fwrite(data, 1U, length, file) != length) {
        reject("binary write failed");
    }
    sha256_add(overall, data, length);
}

static void read_prefix(FILE *file, EVP_MD_CTX *overall, void *data, size_t length) {
    if (length != 0U && fread(data, 1U, length, file) != length) {
        reject("binary package is truncated");
    }
    sha256_add(overall, data, length);
}

static int stage_index_for_name(const char *name) {
    size_t i;
    for (i = 0U; i < STAGE_COUNT; ++i) {
        if (strcmp(name, STAGES[i].name) == 0) {
            return (int)i;
        }
    }
    return -1;
}

static void require_exact_input_directory(const char *root) {
    DIR *directory = opendir(root);
    struct dirent *entry;
    int seen[STAGE_COUNT] = {0, 0, 0};
    size_t i;

    if (directory == NULL) {
        reject("cannot open input directory");
    }
    while ((entry = readdir(directory)) != NULL) {
        char full[PATH_BUFFER];
        struct stat status;
        int index;

        if (strcmp(entry->d_name, ".") == 0 || strcmp(entry->d_name, "..") == 0) {
            continue;
        }
        index = stage_index_for_name(entry->d_name);
        if (index < 0) {
            (void)closedir(directory);
            reject("input directory contains an unexpected entry");
        }
        if (seen[index] != 0) {
            (void)closedir(directory);
            reject("input directory contains a duplicate stage");
        }
        join_path(full, root, entry->d_name);
        if (lstat(full, &status) != 0) {
            (void)closedir(directory);
            reject("cannot stat an input stage");
        }
        if (S_ISLNK(status.st_mode) || !S_ISREG(status.st_mode)) {
            (void)closedir(directory);
            reject("each input stage must be a regular non-symlink file");
        }
        seen[index] = 1;
    }
    require_true(closedir(directory) == 0, "cannot close input directory");
    for (i = 0U; i < STAGE_COUNT; ++i) {
        require_true(seen[i] != 0, "a required input stage is missing");
    }
}

static void stage_metadata(const char *path, struct stage_meta *meta) {
    struct stat status;
    FILE *file;
    EVP_MD_CTX *ctx;
    unsigned char buffer[BUFFER_SIZE];
    size_t count;

    require_true(lstat(path, &status) == 0, "cannot stat a stage payload");
    require_true(!S_ISLNK(status.st_mode) && S_ISREG(status.st_mode),
                 "stage payload is not a regular file");
    require_true(status.st_size >= 0, "stage payload has a negative size");
    meta->size = (uint64_t)status.st_size;
    require_true(meta->size <= MAX_STAGE_SIZE, "stage payload exceeds 256 MiB");

    file = fopen(path, "rb");
    if (file == NULL) {
        reject("cannot open a stage payload");
    }
    ctx = sha256_begin();
    while ((count = fread(buffer, 1U, sizeof(buffer), file)) > 0U) {
        sha256_add(ctx, buffer, count);
    }
    require_true(!ferror(file), "stage payload read failed while hashing");
    require_true(fclose(file) == 0, "stage payload close failed");
    sha256_finish(ctx, meta->digest);
}

static void pack_directory(const char *root, const char *archive_path) {
    struct stage_meta metadata[STAGE_COUNT];
    uint64_t total = 0U;
    size_t i;
    FILE *archive;
    EVP_MD_CTX *overall;
    unsigned char version[4];
    unsigned char count[4];
    unsigned char buffer[BUFFER_SIZE];

    require_exact_input_directory(root);
    for (i = 0U; i < STAGE_COUNT; ++i) {
        char path[PATH_BUFFER];
        join_path(path, root, STAGES[i].name);
        stage_metadata(path, &metadata[i]);
        require_true(metadata[i].size <= MAX_TOTAL_SIZE - total,
                     "combined stage payload exceeds 512 MiB");
        total += metadata[i].size;
    }

    archive = fopen(archive_path, "wbx");
    if (archive == NULL) {
        reject("archive exists or cannot be created");
    }
    overall = sha256_begin();
    put_le32(version, 1U);
    put_le32(count, STAGE_COUNT);
    write_prefix(archive, overall, MAGIC, sizeof(MAGIC));
    write_prefix(archive, overall, version, sizeof(version));
    write_prefix(archive, overall, count, sizeof(count));

    for (i = 0U; i < STAGE_COUNT; ++i) {
        unsigned char tag[4] = {STAGES[i].id, 0U, 0U, 0U};
        unsigned char name_length[2];
        unsigned char payload_length[8];
        char source[PATH_BUFFER];
        FILE *payload;
        EVP_MD_CTX *stage_hash;
        uint64_t remaining;
        unsigned char observed[DIGEST_SIZE];
        size_t name_size = strlen(STAGES[i].name);

        require_true(name_size < NAME_BUFFER && name_size <= UINT16_MAX,
                     "fixed stage name is too long");
        put_le16(name_length, (uint16_t)name_size);
        put_le64(payload_length, metadata[i].size);
        write_prefix(archive, overall, tag, sizeof(tag));
        write_prefix(archive, overall, name_length, sizeof(name_length));
        write_prefix(archive, overall, payload_length, sizeof(payload_length));
        write_prefix(archive, overall, metadata[i].digest, DIGEST_SIZE);
        write_prefix(archive, overall, STAGES[i].name, name_size);

        join_path(source, root, STAGES[i].name);
        payload = fopen(source, "rb");
        if (payload == NULL) {
            reject("cannot reopen a stage payload");
        }
        stage_hash = sha256_begin();
        remaining = metadata[i].size;
        while (remaining > 0U) {
            size_t needed = remaining > BUFFER_SIZE ? BUFFER_SIZE : (size_t)remaining;
            require_true(fread(buffer, 1U, needed, payload) == needed,
                         "stage payload changed or became truncated");
            sha256_add(stage_hash, buffer, needed);
            write_prefix(archive, overall, buffer, needed);
            remaining -= needed;
        }
        require_true(fgetc(payload) == EOF && !ferror(payload),
                     "stage payload length changed during packaging");
        require_true(fclose(payload) == 0, "stage payload close failed");
        sha256_finish(stage_hash, observed);
        require_true(memcmp(observed, metadata[i].digest, DIGEST_SIZE) == 0,
                     "stage payload changed during packaging");
    }

    {
        unsigned char trailer[DIGEST_SIZE];
        sha256_finish(overall, trailer);
        require_true(fwrite(trailer, 1U, DIGEST_SIZE, archive) == DIGEST_SIZE,
                     "package trailer write failed");
    }
    require_true(fclose(archive) == 0, "package close failed");
    printf("SMOLL3_PACK=PASS RECORDS=3 PAYLOAD_BYTES=%llu\n",
           (unsigned long long)total);
}

static void create_new_directory(const char *path) {
    if (mkdir(path, 0755) != 0) {
        if (errno == EEXIST) {
            reject("unpack destination already exists");
        }
        reject("cannot create unpack destination");
    }
}

static void verify_or_unpack(const char *archive_path, const char *destination) {
    FILE *archive = fopen(archive_path, "rb");
    EVP_MD_CTX *overall;
    unsigned char magic[16];
    unsigned char version[4];
    unsigned char count[4];
    unsigned char buffer[BUFFER_SIZE];
    uint64_t total = 0U;
    size_t i;

    if (archive == NULL) {
        reject("cannot open binary package");
    }
    overall = sha256_begin();
    read_prefix(archive, overall, magic, sizeof(magic));
    read_prefix(archive, overall, version, sizeof(version));
    read_prefix(archive, overall, count, sizeof(count));
    require_true(memcmp(magic, MAGIC, sizeof(MAGIC)) == 0, "invalid package magic");
    require_true(get_le32(version) == 1U, "unsupported package version");
    require_true(get_le32(count) == STAGE_COUNT, "package must contain exactly three records");

    if (destination != NULL) {
        create_new_directory(destination);
    }

    for (i = 0U; i < STAGE_COUNT; ++i) {
        unsigned char tag[4];
        unsigned char name_length_bytes[2];
        unsigned char payload_length_bytes[8];
        unsigned char expected_digest[DIGEST_SIZE];
        unsigned char observed_digest[DIGEST_SIZE];
        uint16_t name_length;
        uint64_t payload_length;
        uint64_t remaining;
        char name[NAME_BUFFER];
        EVP_MD_CTX *stage_hash;
        FILE *output = NULL;

        read_prefix(archive, overall, tag, sizeof(tag));
        read_prefix(archive, overall, name_length_bytes, sizeof(name_length_bytes));
        read_prefix(archive, overall, payload_length_bytes, sizeof(payload_length_bytes));
        read_prefix(archive, overall, expected_digest, DIGEST_SIZE);

        require_true(tag[0] == STAGES[i].id && tag[1] == 0U && tag[2] == 0U && tag[3] == 0U,
                     "stage identifier, order, or reserved bytes are invalid");
        name_length = get_le16(name_length_bytes);
        payload_length = get_le64(payload_length_bytes);
        require_true(name_length > 0U && name_length < NAME_BUFFER,
                     "stage name length is invalid");
        require_true(payload_length <= MAX_STAGE_SIZE, "stage payload exceeds 256 MiB");
        require_true(payload_length <= MAX_TOTAL_SIZE - total,
                     "combined stage payload exceeds 512 MiB");
        total += payload_length;

        read_prefix(archive, overall, name, name_length);
        name[name_length] = '\0';
        require_true(strcmp(name, STAGES[i].name) == 0,
                     "stage name does not match its fixed identifier");

        if (destination != NULL) {
            char output_path[PATH_BUFFER];
            join_path(output_path, destination, name);
            output = fopen(output_path, "wbx");
            if (output == NULL) {
                reject("cannot create unpacked stage file");
            }
        }

        stage_hash = sha256_begin();
        remaining = payload_length;
        while (remaining > 0U) {
            size_t needed = remaining > BUFFER_SIZE ? BUFFER_SIZE : (size_t)remaining;
            read_prefix(archive, overall, buffer, needed);
            sha256_add(stage_hash, buffer, needed);
            if (output != NULL && fwrite(buffer, 1U, needed, output) != needed) {
                reject("unpacked stage write failed");
            }
            remaining -= needed;
        }
        if (output != NULL) {
            require_true(fclose(output) == 0, "unpacked stage close failed");
        }
        sha256_finish(stage_hash, observed_digest);
        require_true(memcmp(observed_digest, expected_digest, DIGEST_SIZE) == 0,
                     "stage SHA-256 mismatch");
    }

    {
        unsigned char observed_package[DIGEST_SIZE];
        unsigned char expected_package[DIGEST_SIZE];
        int trailing;
        sha256_finish(overall, observed_package);
        require_true(fread(expected_package, 1U, DIGEST_SIZE, archive) == DIGEST_SIZE,
                     "package trailer is truncated");
        require_true(memcmp(observed_package, expected_package, DIGEST_SIZE) == 0,
                     "package-prefix SHA-256 mismatch");
        trailing = fgetc(archive);
        require_true(trailing == EOF && !ferror(archive), "trailing package bytes are forbidden");
    }
    require_true(fclose(archive) == 0, "binary package close failed");

    if (destination == NULL) {
        printf("SMOLL3_VERIFY=PASS RECORDS=3 PAYLOAD_BYTES=%llu\n",
               (unsigned long long)total);
    } else {
        printf("SMOLL3_UNPACK=PASS RECORDS=3 PAYLOAD_BYTES=%llu\n",
               (unsigned long long)total);
    }
}

static void describe(void) {
    size_t i;
    puts("SMOLL3PKG1 version=1 records=3");
    for (i = 0U; i < STAGE_COUNT; ++i) {
        printf("stage=%u name=%s\n", (unsigned int)STAGES[i].id, STAGES[i].name);
    }
}

static void usage(const char *program) {
    fprintf(stderr,
            "usage:\n"
            "  %s describe\n"
            "  %s pack INPUT_DIRECTORY PACKAGE\n"
            "  %s verify PACKAGE\n"
            "  %s unpack PACKAGE NEW_OUTPUT_DIRECTORY\n",
            program, program, program, program);
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "describe") == 0) {
        describe();
        return EXIT_SUCCESS;
    }
    if (argc == 4 && strcmp(argv[1], "pack") == 0) {
        pack_directory(argv[2], argv[3]);
        return EXIT_SUCCESS;
    }
    if (argc == 3 && strcmp(argv[1], "verify") == 0) {
        verify_or_unpack(argv[2], NULL);
        return EXIT_SUCCESS;
    }
    if (argc == 4 && strcmp(argv[1], "unpack") == 0) {
        verify_or_unpack(argv[2], argv[3]);
        return EXIT_SUCCESS;
    }
    usage(argv[0]);
    return EXIT_FAILURE;
}
