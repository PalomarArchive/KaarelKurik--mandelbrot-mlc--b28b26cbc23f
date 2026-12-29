module

public import MLC.TrH
public import MLC.ReA
public import MLC.TnLA
public import MLC.TnEA

@[expose] public section

/-! # The interior of `M`, I: one lemma for each kind of parameter

Towards `interior M = Att` ("every component of the interior of `M` is hyperbolic", conjecture (HG2) of Douady and Hubbard).

* `par_off`, `neutral_off`: a parameter with a cycle whose multiplier has modulus `1` is not in the interior: rays land at the parabolic ones, and these are dense among the others;
* `cuts_off`: a parameter that finite sets cut from all points of `M` outside a countable set is not in the interior;
* `nonren_off`: a nonrenormalizable parameter of `Mrep` is not in the interior: it has small neighborhoods whose frontiers meet `M` in finite sets;
* `inf_off`: an infinitely renormalizable parameter that is alone in its small copies is not in the interior (`Re.int_copy`);
* `att_of_off`: if no parameter of `Mrep` is in the interior, then `interior M ⊆ Att`. -/

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Hyp
open MLC.FinOrb MLC.Fib MLC.MilS MLC.ParamFacts MLC.LitRen MLC.Tr
open MLC.Btt (Phi)

variable {c : ℂ}

/-! ## 1. Neutral cycles -/

/-- a parameter ray lands only at points outside the interior -/
lemma land_off {θ : ℝ} (h : PLands Phi θ c) : c ∉ interior M := fun hc => by
  obtain ⟨u, h1, h2⟩ := ((h : Tendsto _ _ _).eventually (isOpen_interior.mem_nhds hc) |>.and self_mem_nhdsWithin).exists
  exact Crossing.rayG_notMem itf.ext θ h2 (interior_subset h1)

/-- a parabolic parameter is not in the interior -/
lemma par_off (h : c ∈ TnL.Par) : c ∉ interior M := by
  obtain ⟨N, hN, hr⟩ := h
  by_cases h4 : c = 1 / 4
  · rw [h4]; exact TnE.quart
  · obtain ⟨t, -, t', -, -, hl, -⟩ := itf.two_rays hN hr h4
    exact land_off hl

/-- a parameter with a neutral cycle is not in the interior -/
lemma neutral_off {p : ℕ} {w m : ℂ} (C : IsCycle c p w m) (hm : ‖m‖ = 1) : c ∉ interior M := fun hc => by
  obtain ⟨x, h1, h2⟩ := mem_closure_iff_nhds.1 (TnL.par_of_neutral C hm) _ (isOpen_interior.mem_nhds hc)
  exact par_off h2 h1

/-- in the interior, a cycle that does not repel attracts -/
lemma att_of_not_rep (hc : c ∈ interior M) (h : ¬ AllRep c) : ∃ p, c ∈ AttP p := by
  simp only [AllRep, not_forall, not_lt] at h
  obtain ⟨n, hn, w, hw, hd⟩ := h
  obtain ⟨p, m, C, hm⟩ := exists_cycle hn hw hd
  exact ⟨p, w, m, C, lt_of_le_of_ne hm fun h => neutral_off C h hc⟩

/-! ## 2. The parameters of `Mrep` -/

/-- a parameter that is cut from all points of `M` outside a countable set -/
theorem cuts_off {E : Set ℂ} (hE : E.Countable) (h : ∀ y ∈ M, y ∉ E → y ≠ c → Cutp M c y) : c ∉ interior M := fun hc => by
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hBM : ball c ε ⊆ M := hB.trans interior_subset
  obtain ⟨y, hy, hyE⟩ := ((hE.insert c).dense_compl ℝ).inter_open_nonempty _ isOpen_ball ⟨c, mem_ball_self hε⟩
  rw [mem_compl_iff, mem_insert_iff, not_or] at hyE
  obtain ⟨F, hF, U, hU, V, hV, hcut⟩ := h y (hBM hy) hyE.2 hyE.1
  have hd : Dense Fᶜ := hF.countable.dense_compl ℝ
  have key : ∀ {x W}, x ∈ ball c ε → W ∈ 𝓝 x → ((ball c ε \ F) ∩ W).Nonempty := fun {x W} hx hW => by
    obtain ⟨a, ha, haF⟩ := mem_closure_iff_nhds.1 (hd x) _ (inter_mem (isOpen_ball.mem_nhds hx) hW)
    exact ⟨a, ⟨ha.1, haF⟩, ha.2⟩
  exact hcut _ (sdiff_subset_sdiff_left hBM) (Surf.isPreconnected_sdiff_finite isOpen_ball (convex_ball _ _).isPreconnected hF) (key (mem_ball_self hε) hU) (key hy hV)

/-- a nonrenormalizable parameter -/
theorem nonren_off (hm : c ∈ Mrep) (hr : ∀ p, ¬ Renorm c p) : c ∉ interior M := fun hc => by
  obtain ⟨Θ, W, α, -, -, h⟩ := Yoc.traps hm hr
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  obtain ⟨m, h1, -, h3, h4, h5, h6⟩ := h ε hε
  exact Tn.no_finite h4 (h3.isBounded.subset subset_closure) ⟨c, h5⟩ h6 (subset_inter ((frontier_subset_closure.trans h1).trans (hB.trans interior_subset)) Subset.rfl)

/-- an infinitely renormalizable parameter that is alone in its small copies -/
theorem inf_off {c : M} (hi : (renPeriods c).Infinite) (hu : ∀ c' : M, Wr.SameCopies c c' → c' = c) : (c : ℂ) ∉ interior M := fun hc => by
  have hB : IsOpen (connectedComponentIn (interior M) (c : ℂ)) := isOpen_interior.connectedComponentIn
  obtain ⟨y, hy, hne⟩ := (dense_compl_singleton (c : ℂ)).inter_open_nonempty _ hB ⟨c, mem_connectedComponentIn hc⟩
  have hyM : y ∈ M := interior_subset (connectedComponentIn_subset _ _ hy)
  exact hne (congrArg Subtype.val (hu ⟨y, hyM⟩ fun n t t' r P h => Re.int_copy P hc h (Fbr.mcM81 hi).2 hy))

/-! ## 3. The interior -/

/-- **If no parameter of `Mrep` is in the interior of `M`, all parameters there have an attracting cycle.** The parameters with a finite critical orbit are countable, so near such a parameter there is an attracting one; and the parameters with an attracting cycle of period `p` are open and closed in the interior. -/
theorem att_of_off (h : ∀ c ∈ Mrep, c ∉ interior M) : interior M ⊆ Att := fun c hc => by
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  obtain ⟨a, haB, ha⟩ := (Bd.mis_countable.dense_compl ℝ).inter_open_nonempty _ isOpen_ball ⟨c, mem_ball_self hε⟩
  have haM : a ∈ interior M := hB haB
  obtain ⟨p, hp⟩ := att_of_not_rep haM fun hr => ha (mis_of_not (interior_subset haM) (fun h' => h a h' haM) hr)
  refine attP_sub ((convex_ball c ε).isPreconnected.subset_of_closure_inter_subset (attP_open Qch.charts p) ⟨a, haB, hp⟩ ?_ (mem_ball_self hε))
  rintro x ⟨hx, hxB⟩
  obtain ⟨q, hq⟩ := att_of_not_rep (hB hxB) (closure_attP hx)
  obtain ⟨b, hb, hb'⟩ := mem_closure_iff_nhds.1 hx _ ((attP_open Qch.charts q).mem_nhds hq)
  rwa [attP_unique hb' hb]

/-- the parameters with an attracting cycle are in the interior -/
lemma att_int : Att ⊆ interior M := fun c hc => by
  obtain ⟨p, hp⟩ := TnL.exists_attP hc
  have h : AttP p ⊆ M := fun b ⟨_, _, C, hm⟩ => mem_M_of_attr itf.riem C hm
  exact interior_maximal h (attP_open Qch.charts p) hp

end MLC.Hyp
