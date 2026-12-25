module

public import MLC.ArcSys
public import MLC.RectFact
public import MLC.AlignActualFinal
public import MLC.ModelFactsD
public import MLC.PlaneArcsA
public import MLC.QuadMapC
public import MLC.TopBase

@[expose] public section

/-! # The top theorem without `ArcSystem`, `RectFact` and the lower bound for primitive periods -/

open Set Filter Topology Metric Complex

namespace MLC
open MLC.Annul MLC.Primitive MLC.SatFam

/-- Textbook facts on surfaces and Carathéodory's theorem, used for linear amplification. ALL FIELDS ARE ACCEPTED, except `arcs₂`, which is true but argued in [Jas26a, proof of Lemma 3.7]; its proof is in progress. -/
structure SurfaceRest : Prop where
  /-- Carathéodory: the Riemann map of the complement of a full locally connected continuum extends to the circle -/
  cara : KahnTreeB.CaraExt
  /-- Gauss-Bonnet: the area of the convex core -/
  core : CanonProof.CoreArea
  /-- [Kahn-Lyubich 2009, Annals, Lemma 2.6], the number of disjoint arcs -/
  count : CanonProof.ArcCount
  /-- the number of disjoint arcs between two boundary circles of one surface -/
  arcs₂ : SCov.ArcFact
  /-- existence of coverings [Hatcher, Proposition 1.36] -/
  cov : SCov.CovFact
  /-- the uniformization theorem for simply connected Riemann surfaces -/
  unif : RectF.PlaneUniformization
  /-- Schreier's index formula for coverings of a punctured plane -/
  punct : SCov.PunctFact

/-- **[Jas26a, Theorem 3.1], linear amplification** -/
theorem theorem31_rest (E : BaseFacts) (G : SurfaceRest) {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} (B'' : RayRest Y Φ) (hC : JuliaRays) : Height.Theorem31 :=
  have hBJ := KahnTree.basinJordan E.schoenflies E.riemann E.hyp
  have P := E.plane
  AlignActual.theorem31_final (hS := E.schoenflies) (hBJ := hBJ) (hCF := P.collapse) (hDC := P.disk) (hE := extRiemann E.riemann) (hO := PlaneArcs.outerArc)
    (hK := ArcSys.kahnFact E.schoenflies hBJ P.jordan P.arc (extRiemann E.riemann) G.cara RayL.janiszewski E.unif) (hPM := MFacts.modelFacts' P B'' (hC.vertex E))
    (hRM := E.riemann) (hQM := QuadMap.quadMap) (hPU := E.unif) (hCA := G.core) (hAC := G.count) (hMal := PlaneArcs.malnormal E.unif) (hSM := E.mrmt) (hR := RectF.rectFact E.schoenflies G.cov G.unif) (hA := G.arcs₂) (hB := G.cov) (hP := G.punct)

end MLC
