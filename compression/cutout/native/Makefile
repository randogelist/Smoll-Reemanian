CC ?= cc
CFLAGS ?= -std=c11 -O2 -Wall -Wextra -Werror -pedantic
LDFLAGS ?=
LDLIBS ?= -lcrypto

BIN_DIR := bin
TARGET := $(BIN_DIR)/smoll_lean_cutout
SOURCE := smoll_lean_cutout.c

.PHONY: all clean

all: $(TARGET)

$(TARGET): $(SOURCE)
	mkdir -p $(BIN_DIR)
	$(CC) $(CFLAGS) $(SOURCE) -o $(TARGET) $(LDFLAGS) $(LDLIBS)

clean:
	rm -rf $(BIN_DIR)
