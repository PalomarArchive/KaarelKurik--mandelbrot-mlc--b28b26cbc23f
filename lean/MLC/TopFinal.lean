module

public import MLC.TopBase
public import MLC.AlignActualFinal
public import MLC.KahnFinal
public import MLC.ModelFactsD
public import MLC.PlaneArcsA
public import MLC.PlaneArcsB
public import MLC.QuadMapC

@[expose] public section

/-! # The top theorem with linear amplification [Jas26a, Theorem 3.1] proved -/

open Set Filter Topology Metric Complex

namespace MLC
open MLC.Annul MLC.Primitive MLC.SatFam

/-- Textbook topology of surfaces, hyperbolic area, and Carathéodory's theorem for locally connected continua, used for linear amplification. ALL FIELDS ARE ACCEPTED; citations at the definitions. -/
structure SurfaceFacts : Prop where
  /-- Carathéodory: the Riemann map of the complement of a full locally connected continuum extends to the circle -/
  cara : KahnTreeB.CaraExt
  /-- simultaneous minimal position with respect to a system of arcs -/
  arcs : KahnTreeB.ArcSystem
  /-- Gauss-Bonnet: the area of the convex core -/
  core : CanonProof.CoreArea
  /-- [Kahn-Lyubich 2009, Annals, Lemma 2.6], the number of disjoint arcs -/
  count : CanonProof.ArcCount
  /-- disjoint homotopic arcs bound a rectangle [Kahn-Lyubich 2009, Lemma 2.1] -/
  rect : SCov.RectFact
  /-- the number of disjoint arcs between two boundary circles of one surface -/
  arcs₂ : SCov.ArcFact
  /-- existence of coverings [Hatcher, Proposition 1.36] -/
  cov : SCov.CovFact
  /-- Schreier's index formula for coverings of a punctured plane -/
  punct : SCov.PunctFact

/-- **[Jas26a, Theorem 3.1], linear amplification**, from ACCEPTED facts. -/
theorem theorem31_proved (E : BaseFacts) (G : SurfaceFacts) {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} (B'' : RayRest Y Φ) (hC : JuliaRays) : Height.Theorem31 :=
  have hBJ := KahnTree.basinJordan E.schoenflies E.riemann E.hyp
  have P := E.plane
  AlignActual.theorem31_final (hS := E.schoenflies) (hBJ := hBJ) (hCF := P.collapse) (hDC := P.disk) (hE := extRiemann E.riemann) (hO := PlaneArcs.outerArc)
    (hK := KahnFinal.kahnFact E.schoenflies hBJ P.jordan P.arc (extRiemann E.riemann) G.cara RayL.janiszewski G.arcs) (hPM := MFacts.modelFacts' P B'' (hC.vertex E))
    (hRM := E.riemann) (hQM := QuadMap.quadMap) (hPU := E.unif) (hCA := G.core) (hAC := G.count) (hMal := PlaneArcs.malnormal E.unif) (hSM := E.mrmt) (hR := G.rect) (hA := G.arcs₂) (hB := G.cov) (hP := G.punct)

end MLC
