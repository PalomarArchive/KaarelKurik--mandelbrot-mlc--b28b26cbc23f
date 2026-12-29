module

public import MLC.ArB

@[expose] public section

/-! # The area of the boundary of `M`, III: the root bound for the constructed tuning data

`rootBd`: [Jaswal, (3.2)], from the charts of the satellite components (`SatFam.exists_satComps`) and `Chart.lemma_2_2`. The set-up is that of `Bd.sizes₁`. -/

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Ar
open MLC.Wr MLC.Bd MLC.Fib MLC.StarRot MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize MLC.Lit
open MLC.Tn (Sys TT KK)

/-- the bound from the charts -/
lemma rootBd_of {T : TuningData} {rot : T.P → ℝ} (F : SizeFacts T) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) {ψ : List T.P → ℂ → ℂ} (hW : ∀ w, (∀ i ∈ w, T.satellite i) → WordChart T κ w (ψ w))
    (hR : ∀ w i, (∀ j ∈ w, T.satellite j) → T.satellite i → T.root (w ++ [i]) = ψ w (Chart.e (rot i))) : ∃ C, RootBd T C := by
  obtain ⟨C, hC, h1, h2, -⟩ := Chart.lemma_2_2 koebe hκ
  refine ⟨C, fun w hw => ⟨ψ w, ⟨(hW w hw).comp.chart.diff.mono (ball_subset_ball (by linarith [hκ.1])), (hW w hw).inj, (hW w hw).image, center_eq F (hW w hw)⟩, fun i hi => ?_⟩⟩
  have h3 : ‖Chart.e (rot i)‖ < 1 + κ / 2 := by rw [Chart.norm_e]; linarith [hκ.1]
  rw [hR w i hw hi, ← center_eq F (hW w hw)]
  rcases (hW w hw).comp.chart with h | h
  · exact ((h1 _ h).2.1 _ h3).2.2
  · rw [h]; exact (h2 _ h3).2

theorem sizeF (hT : Tun.DHT) : SizeFacts (TT hT) := by
  have G := Tn.good_of hT TnI.tuneRay
  have E : BaseFacts := Fbr.base
  have A := copyLit hT
  have hq := NoSize.quarter A.small A.card G.sat (RootMap.oneCycle E.flower)
  obtain ⟨a1, a2⟩ := small_tuning A.small A.card A.tuning hq (NoSize.card_disj A.small A.card G.sat)
  exact sizeFacts_of hq E.charts Gehr.hybHol Btt.rays G.sat a2 a1

theorem quarterI (hT : Tun.DHT) : (TT hT).Quarter :=
  ⟨NoSize.quarter (copyLit hT).small (copyLit hT).card (Tn.good_of hT TnI.tuneRay).sat (RootMap.oneCycle Fbr.base.flower)⟩

theorem rootBd (hT : Tun.DHT) : ∃ C, RootBd (TT hT) C := by
  have G := Tn.good_of hT TnI.tuneRay
  have E : BaseFacts := Fbr.base
  have hPar := PlaneRest.parabolicFact E.flower
  have hRL := RayL.raysLand E.flower
  have hN := MilS.mil00bL Qch.charts MilS.mil00bS
  have N' : ParamFacts.Mil00bOrbit Btt.Phi Btt.Rb := MilS.itf.mil_orbit
  have N := hN.full E Btt.extMap N'
  have hF : PortraitFacts := portraitFacts hPar E.sat.unif' E.sat.gaussBonnet N N' Btt.rays Btt.boe Btt.hRY
  have := quarterI hT
  have F := sizeF hT
  have hSL := ParamFacts.satLink E.sat Gehr.hybHol Btt.rays G.sat F
  obtain ⟨r₁, hr₁, hRE⟩ := exists_rootExt E.riemann E.sat
  obtain ⟨κ, hκ, εF, -, -, HX⟩ := exists_satComps E.sat.unif E.sat.unif' E.sat.gaussBonnet E.sat.schottky E.sat.leauFatou E.sat.charts hF hr₁ hRE
  obtain ⟨ψ, -, hW, hR⟩ := HX hSL
  exact rootBd_of F hκ hW fun w i hw hi => (hR w i hw hi).1

end MLC.Ar
