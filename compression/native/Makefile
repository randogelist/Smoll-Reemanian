CC ?= cc
CFLAGS ?= -std=c11 -O2 -Wall -Wextra -Werror -pedantic
LDFLAGS ?=
LDLIBS ?= -lcrypto

BIN_DIR := bin
BUILD_DIR := build
TARGET := $(BIN_DIR)/smoll3_package
SOURCE := smoll3_package.c

.PHONY: all install clean

all: $(TARGET)

$(TARGET): $(SOURCE)
	mkdir -p $(BIN_DIR) $(BUILD_DIR)
	$(CC) $(CFLAGS) $(SOURCE) -o $(TARGET) $(LDFLAGS) $(LDLIBS)

install: all

clean:
	rm -rf $(BIN_DIR) $(BUILD_DIR)
