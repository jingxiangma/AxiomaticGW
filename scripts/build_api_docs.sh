#!/usr/bin/env bash
# Run from the repository root on the documentation runner.
set -euo pipefail

toolchain=$(cat lean-toolchain)
mkdir -p docbuild
cat > docbuild/lakefile.toml <<EOF
name = "docbuild"
reservoir = false
version = "0.1.0"
packagesDir = "../.lake/packages"

[[require]]
name = "axiomatic_gw"
path = "../"

[[require]]
scope = "leanprover"
name = "doc-gen4"
rev = "${toolchain#*:}"
EOF

cd docbuild
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update axiomatic_gw
lake build @doc-gen4/coreDocs

# Lake lists workspace imports before their consumers. Only two fresh doc-gen4
# processes can run in each batch, including while reading large certificates.
lake -J query +AxiomaticGW:transImports > imports.json
jq -je '. + ["AxiomaticGW"] | .[] | "+" + . + ":docInfo\u0000"' imports.json > module-targets
xargs -0 -n 2 lake build < module-targets

# Use doc-gen4's normal HTML, source-link and search-index generation.
lake build AxiomaticGW:docs
test -s .lake/build/doc/AxiomaticGW.html
mkdir -p pages
mv .lake/build/doc pages/docs
