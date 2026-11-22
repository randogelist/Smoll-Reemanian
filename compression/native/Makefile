CC ?= cc
STRIP ?= strip
CFLAGS ?= -std=c11 -Os -ffunction-sections -fdata-sections -Wall -Wextra -Werror -pedantic
LDFLAGS ?= -Wl,--gc-sections
LDLIBS ?= -lcrypto

BIN_DIR := bin
BUILD_DIR := build
TARGET := $(BIN_DIR)/smoll-runner
SOURCE := smoll3_package.c

.PHONY: all install clean

all: $(TARGET)

$(TARGET): $(SOURCE)
	mkdir -p $(BIN_DIR) $(BUILD_DIR)
	$(CC) $(CFLAGS) $(SOURCE) -o $(TARGET) $(LDFLAGS) $(LDLIBS)
	$(STRIP) --strip-all $(TARGET)

install: all

clean:
	rm -rf $(BIN_DIR) $(BUILD_DIR)
