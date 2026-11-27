# SPDX-License-Identifier: Apache-2.0
CC ?= gcc
CFLAGS := -std=c11 -O2 -Wall -Wextra -Wpedantic -Wconversion -Werror
SANFLAGS := -std=c11 -O1 -g -Wall -Wextra -Wpedantic -Wconversion -Werror -fsanitize=address,undefined -fno-omit-frame-pointer

.PHONY: all test sanitize fuzz clean

all: build/magic_cli build/fuzz_magic

build:
	mkdir -p build

build/magic_cli: magic_core.c magic_core.h magic_cli.c | build
	$(CC) $(CFLAGS) magic_core.c magic_cli.c -o $@

build/fuzz_magic: magic_core.c magic_core.h fuzz_magic.c | build
	$(CC) $(CFLAGS) magic_core.c fuzz_magic.c -o $@

test: all
	./build/magic_cli --json
	./build/fuzz_magic 10000

sanitize: | build
	$(CC) $(SANFLAGS) magic_core.c magic_cli.c -o build/magic_cli_san
	$(CC) $(SANFLAGS) magic_core.c fuzz_magic.c -o build/fuzz_magic_san
	./build/magic_cli_san --json
	./build/fuzz_magic_san 25000

fuzz: build/fuzz_magic
	./build/fuzz_magic 100000

clean:
	rm -rf build
