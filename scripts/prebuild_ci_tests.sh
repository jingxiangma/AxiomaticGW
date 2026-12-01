#!/usr/bin/env bash
# Run from the repository root after restoring the compiled library and mathlib.
set -euo pipefail

config_dir=$(mktemp -d)
trap 'rm -r -- "$config_dir"' EXIT
config="$config_dir/lakefile.lean"
lake translate-config lean "$config"
cat >> "$config" <<'EOF'

target prebuildCiTests : Unit := do
  let pkg ← getRootPackage
  let some tests := pkg.findLeanLib? pkg.testDriver.toName
    | error s!"expected a library test driver, found '{pkg.testDriver}'"
  let roots ← (← tests.modules.fetch).await
  let mut seen : ModuleSet := ∅
  for root in roots do
    -- A test may import fixtures outside the main library's import closure.
    for mod in (← (← root.transImports.fetch).await).push root do
      unless seen.contains mod do
        discard <| (← mod.leanArts.fetch).await
        seen := seen.insert mod
  return Job.pure ()
EOF

# Keep the workspace, manifest, package cache, and build directory used by `lake test`.
lake -f "$config" build prebuildCiTests
