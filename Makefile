LLVM_CONFIG ?= llvm-config-10
CXX = clang++-10
PYTHON ?= python3
CYTHON ?= cython
EXT_SUFFIX := $(shell $(PYTHON) -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')
PY_INCLUDE := $(shell $(PYTHON) -c 'import sysconfig; print(sysconfig.get_path("include"))')

build/ir-dump: ir_dump.cpp lifetime_origins.h
	mkdir -p build
	$(CXX) $$($(LLVM_CONFIG) --cxxflags) -O2 $< -o $@ $$($(LLVM_CONFIG) --ldflags --libs core irreader analysis support --system-libs)

build/size-bounds: size_bounds.cpp write_bounds.h local_string_facts.h returned_strings.h call_string_inputs.h token_lines.h
	mkdir -p build
	$(CXX) $$($(LLVM_CONFIG) --cxxflags) -std=c++14 -O1 $< -o $@ $$($(LLVM_CONFIG) --ldflags) -l:libclang-cpp.so.10 $$($(LLVM_CONFIG) --libs --system-libs)

build/target-index: benchmarks/target_index.cpp
	mkdir -p build
	$(CXX) $$($(LLVM_CONFIG) --cxxflags) -O2 $< -o $@ $$($(LLVM_CONFIG) --ldflags --libs core irreader support --system-libs)

build/ordered-sites: ordered_sites.cpp
	mkdir -p build
	$(CXX) $$($(LLVM_CONFIG) --cxxflags) -O2 $< -o $@ $$($(LLVM_CONFIG) --ldflags --libs core irreader support --system-libs)

build/narrowing-checks: narrowing_checks.cpp
	mkdir -p build
	$(CXX) $$($(LLVM_CONFIG) --cxxflags) -O2 $< -o $@ $$($(LLVM_CONFIG) --ldflags --libs core irreader analysis support --system-libs)

build/call-extents: call_extents.cpp
	mkdir -p build
	$(CXX) $$($(LLVM_CONFIG) --cxxflags) -O2 $< -o $@ $$($(LLVM_CONFIG) --ldflags --libs core irreader analysis support --system-libs)

build/call-extents-joins: call_extents_joins.cpp extent_strings.h extent_accesses.h
	mkdir -p build
	$(CXX) $$($(LLVM_CONFIG) --cxxflags) -O2 $< -o $@ $$($(LLVM_CONFIG) --ldflags --libs core irreader analysis support --system-libs)

build/size-bounds-joins: size_bounds_joins.cpp write_bounds_joins.h call_string_inputs_joins.h extent_live_arms.h local_string_facts.h returned_strings.h token_lines.h
	mkdir -p build
	$(CXX) $$($(LLVM_CONFIG) --cxxflags) -std=c++14 -O1 $< -o $@ $$($(LLVM_CONFIG) --ldflags) -l:libclang-cpp.so.10 $$($(LLVM_CONFIG) --libs --system-libs)

build/allocation-width: allocation_width.cpp
	mkdir -p build
	$(CXX) $$($(LLVM_CONFIG) --cxxflags) -O2 $< -o $@ $$($(LLVM_CONFIG) --ldflags --libs core irreader analysis support --system-libs)

.PHONY: native test test-native
native: build/leesa_native$(EXT_SUFFIX)

build/leesa_native.cpp: leesa_native.pyx engine.py
	mkdir -p build
	$(CYTHON) --cplus -3 -o $@ $<

build/leesa_native$(EXT_SUFFIX): build/leesa_native.cpp
	$(CXX) -std=c++14 -O3 -fPIC -shared -I$(PY_INCLUDE) $< -o $@.tmp
	mv $@.tmp $@

test: build/ir-dump build/size-bounds build/ordered-sites build/target-index build/narrowing-checks build/call-extents build/allocation-width
	$(PYTHON) -m unittest discover -s tests -v

test-native: native build/ir-dump build/size-bounds build/ordered-sites build/target-index build/narrowing-checks build/call-extents build/allocation-width
	$(PYTHON) -c 'from backends import engine_for; engine_for("native")'
	$(PYTHON) -m unittest discover -s tests -v
