module

public import MLC.RectFactC
public import MLC.UzD

public section

/-!
# `CoverFacts.PlaneUnif`

`planeUnif`: a plane domain that omits two points is covered by the disk. PROVED in `MLC/UzD.lean`; the two hypotheses are proved and not used.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section
namespace MLC.Unif
open MLC.SCov MLC.RectF
open MLC.Harnack (differentiableOn_of_lift)

/-- **PlaneUniformization of plane domains.** -/
theorem planeUnif (_ : CovFact) (_ : PlaneUniformization) : CoverFacts.PlaneUnif := Uz.planeUnif

end MLC.Unif
