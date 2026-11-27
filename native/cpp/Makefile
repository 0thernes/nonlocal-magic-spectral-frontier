# SPDX-License-Identifier: Apache-2.0
CXX ?= g++
CXXFLAGS := -std=c++20 -O2 -Wall -Wextra -Werror

.PHONY: all test clean

all: build/quasispin_verifier

build:
	mkdir -p build

build/quasispin_verifier: quasispin_verifier.cpp | build
	$(CXX) $(CXXFLAGS) quasispin_verifier.cpp -o $@

test: all
	./build/quasispin_verifier --json

clean:
	rm -rf build
