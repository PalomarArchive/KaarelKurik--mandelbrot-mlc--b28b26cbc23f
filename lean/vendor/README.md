# External libraries (not ours)

Tau Ceti: https://github.com/TauCetiProject/TauCeti, release `v4.36.0`, commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0, Apache License 2.0.
Unchanged; a Git dependency in `lakefile.toml`, pinned to this commit, so Lake fetches it into `.lake/packages/TauCeti/`. It uses exactly our Lean version and Mathlib commit.

To get the prebuilt files of the modules that are imported (about 14 MB for the Schoenflies theorem), without compiling them (otherwise `lake build` compiles them):

    export LAKE_CONFIG=$PWD/vendor/lake-cache-config.toml LAKE_CACHE_DIR=<new empty folder>
    lake cache get --package=TauCeti --service=tauceti --repo=TauCetiProject/TauCeti --rev=d91980bdc255e6e50506be147ad9bcb88eb9fcc0 --mappings-only
    LAKE_ARTIFACT_CACHE=true lake build --no-build TauCeti.<module>

(run through the memory cap of `check.sh`). The cache folder also gets local copies of Mathlib files (4 GB) and can be deleted afterwards.

Check of the prebuilt files (2026-12-23): the first 522 modules were re-verified here with `leanchecker` (Lean's kernel). 516 passed. On 6 the checker crashed or was stopped
(`AlgebraicTopology.Disk`, `Analysis.Calculus.ContDiff.PiecewiseC1On`, `Analysis.Contour.Cycle.Winding`, `Analysis.Normed.Module.Ball`, `LinearAlgebra.BilinearForm.Isometry`, `Topology.UnitInterval`);
these compile here from source without errors.

86 more modules (fetched for `MLC/Slod*.lean` and the next steps) passed. `vendor/recheck.sh` verifies whatever was fetched since; `vendor/verified.txt` is its list.
