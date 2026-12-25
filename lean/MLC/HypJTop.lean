module

public import MLC.JulExtB
public import MLC.TopBase

public section

/-! # The top theorem with the facts on hyperbolic Julia sets and on the rays at a vertex proved -/

open Set Filter Topology Metric Complex

namespace MLC
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim

/-- `JuliaRays` from the Riemann mapping theorem -/
lemma juliaRays (hRM : Ident.RiemannMapping) : JuliaRays := ⟨HypJ.juliaExt, HypJ.allRays hRM⟩

end MLC
