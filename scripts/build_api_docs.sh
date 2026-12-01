#!/usr/bin/env bash
# Run from the repository root on the documentation runner.
set -euo pipefail

toolchain=$(cat lean-toolchain)
mkdir -p docbuild
cat > docbuild/lakefile.lean <<EOF
import Lake
open Lake DSL

package docbuild where
  reservoir := false
  version := v!"0.1.0"
  packagesDir := "../.lake/packages"

require axiomatic_gw from ".."
require "leanprover" / «doc-gen4» @ git "${toolchain#*:}"
EOF

cat >> docbuild/lakefile.lean <<'EOF'

target serialApiDocs : Unit := do
  let some root := (← getWorkspace).findTargetModule? `AxiomaticGW
    | error "missing AxiomaticGW root module"
  -- Each dependency has finished before its consumer asks doc-gen4 for it.
  let modules ← (← root.transImports.fetch).await
  for mod in modules.push root do
    discard <| (← mod.fetchFacetJob `docInfo).await
  -- Render the complete library, including its source links and search index.
  discard <| (← root.lib.fetchFacetJob `docs).await
  return Job.pure ()
EOF

cd docbuild
MATHLIB_NO_CACHE_ON_UPDATE=1 lake -f lakefile.lean update axiomatic_gw
lake -f lakefile.lean build @doc-gen4/coreDocs
lake -f lakefile.lean build serialApiDocs
test -s .lake/build/doc/AxiomaticGW.html
mkdir -p pages
mv .lake/build/doc pages/docs
