module

public import MLC.PlanarPairs
public import MLC.RdA

@[expose] public section

/-! # Conjugate planar pairs

`F` and `F₁` are planar pairs over `U` and `V = h(U)`, and the homeomorphism `h` of the plane conjugates `F` on `F⁻¹(U)` to `F₁` on `F₁⁻¹(V)` (`Cnj`). It is not a conjugacy elsewhere.
* `orient_comp`: a homeomorphism of the plane that preserves the orientation of circles preserves `Orient`;
* `Cnj.cycle`: primitive cycles correspond;
* `Cnj.marked`: **the marking of [Jas26a, Section 2.4] passes from `F₁` to `F`.** -/

open Set Filter Topology Complex Metric
open scoped Real ContDiff

noncomputable section
namespace MLC.Ub
open MLC.Height MLC.PlanarPairs MLC.HC

/-! ## 1. Orientation -/

/-- **a homeomorphism of the plane that preserves the orientation of circles can be composed with any map that preserves the orientation** -/
theorem orient_comp {E : ℂ ≃ₜ ℂ} (hE : ∀ z : ℂ, WindAt E z 1) {h : ℂ → ℂ} {A : Set ℂ} (ho : Orient h A) : Orient (fun z => E (h z)) A := by
  intro z hz
  obtain ⟨r, hr, h1, θ, t1, t2, t3⟩ := ho z hz
  refine ⟨r, hr, h1, ?_⟩
  set p := h z with hp
  -- the lift of `ζ ↦ E (p + exp ζ) - E p`
  have hu : IsSimplyConnected (univ : Set ℂ) := by
    have : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
    unfold IsSimplyConnected; infer_instance
  obtain ⟨Ψ, hc, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hu isOpen_univ (g := fun ζ => E (p + exp ζ) - E p) (by have := E.continuous; fun_prop) (by
    rintro ⟨ζ, -, h⟩
    have h2 : p + exp ζ = p := E.injective (sub_eq_zero.1 h)
    exact exp_ne_zero ζ (by linear_combination h2))
  have hc : Continuous Ψ := continuousOn_univ.1 hc
  have he : ∀ ζ, exp (Ψ ζ) = E (p + exp ζ) - E p := fun ζ => he (mem_univ ζ)
  have hdisc : ∀ u : ℂ → ℂ, Continuous u → (∀ x, exp (u x) = 1) → ∀ x y, u x = u y := fun u hu h x y =>
    Harnack.const_of_exp_eq_one (U := univ) (f := u) isPreconnected_univ hu.continuousOn (fun x _ => h x) (mem_univ x) (mem_univ y)
  obtain ⟨θ₁, s1, s2, s3⟩ := hE p
  have a1 : ∀ ζ, Ψ (ζ + 2 * π * I) - Ψ ζ = Ψ (0 + 2 * π * I) - Ψ 0 := fun ζ => by
    refine hdisc (fun ζ => Ψ (ζ + 2 * π * I) - Ψ ζ) (by fun_prop) (fun ζ => ?_) ζ 0
    rw [exp_sub, he, he, exp_periodic, div_self]
    rw [← he]; exact exp_ne_zero _
  have a2 : ∀ t : ℝ, Ψ (t * I) - θ₁ t = Ψ ((0 : ℝ) * I) - θ₁ 0 := fun t => by
    refine hdisc (fun ζ : ℂ => Ψ (ζ.re * I) - θ₁ ζ.re) (by fun_prop) (fun ζ => ?_) t 0
    generalize ζ.re = t
    rw [exp_sub, he, ← s2, ofReal_one, one_mul, div_self]
    have := exp_ne_zero (θ₁ t)
    rwa [← s2, ofReal_one, one_mul] at this
  have a3 : Ψ (0 + 2 * π * I) - Ψ 0 = 2 * π * I := by
    have h2 := a2 (2 * π)
    rw [s3] at h2
    push_cast at h2
    simp only [zero_mul] at h2
    rw [zero_add]; linear_combination h2
  refine ⟨fun t => Ψ (θ t), hc.comp t1, fun t => ?_, ?_⟩
  · rw [he, ← t2, add_sub_cancel]
  · beta_reduce
    rw [t3]; linear_combination a1 (θ 0) + a3

/-! ## 2. Conjugate pairs -/

/-- `h` conjugates `F` over `U` to `F₁` over `V` -/
structure Cnj (F F₁ : ℂ → ℂ) (U V : Set ℂ) (h : ℂ ≃ₜ ℂ) : Prop where
  sub : F ⁻¹' U ⊆ U
  sub₁ : F₁ ⁻¹' V ⊆ V
  dom : ∀ z, z ∈ U ↔ h z ∈ V
  dom' : ∀ z, F z ∈ U ↔ F₁ (h z) ∈ V
  dyn : ∀ z, F z ∈ U → h (F z) = F₁ (h z)

namespace Cnj
variable {F F₁ : ℂ → ℂ} {U V : Set ℂ} {h : ℂ ≃ₜ ℂ} (C : Cnj F F₁ U V h)
include C

lemma symm : Cnj F₁ F V U h.symm where
  sub := C.sub₁
  sub₁ := C.sub
  dom z := by rw [C.dom, h.apply_symm_apply]
  dom' z := by rw [C.dom', h.apply_symm_apply]
  dyn z hz := by
    have h1 := C.dyn (h.symm z) (by rwa [C.dom', h.apply_symm_apply])
    rw [h.apply_symm_apply] at h1
    rw [← h1, h.symm_apply_apply]

omit C in
lemma first {F : ℂ → ℂ} {U : Set ℂ} (hs : F ⁻¹' U ⊆ U) : ∀ (n : ℕ) (z : ℂ), F^[n] z ∈ U → z ∈ U
  | 0, _, h => h
  | n + 1, z, h => hs (first hs n (F z) h)

lemma iter : ∀ (n : ℕ) (z : ℂ), (F^[n] z ∈ U ↔ F₁^[n] (h z) ∈ V) ∧ (F^[n] z ∈ U → h (F^[n] z) = F₁^[n] (h z))
  | 0, z => ⟨C.dom z, fun _ => rfl⟩
  | n + 1, z => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases hz : F z ∈ U
    · have := iter n (F z)
      rwa [C.dyn z hz] at this
    · have h1 : F^[n] (F z) ∉ U := fun h' => hz (first C.sub n _ h')
      have h2 : F₁^[n] (F₁ (h z)) ∉ V := fun h' => hz ((C.dom' z).2 (first C.sub₁ n _ h'))
      exact ⟨iff_of_false h1 h2, fun h' => absurd h' h1⟩

variable {p : ℕ} {K : ℕ → Set ℂ}

omit C in
lemma cyc_pre : cyc p (fun j => h ⁻¹' K j) = h ⁻¹' cyc p K := by
  ext z; simp [Height.cyc]

/-- primitive cycles correspond -/
theorem cycle {x : ℂ} (P : PrimitiveCycle F₁ V (h x) p K) : PrimitiveCycle F U x p fun j => h ⁻¹' K j where
  two_le := P.two_le
  cyc := by rw [P.cyc]
  compact i hi := h.isCompact_preimage.2 (P.compact i hi)
  conn i hi := by rw [← h.image_symm]; exact (P.conn i hi).image _ h.symm.continuous.continuousOn
  nondeg i hi := by rw [← h.image_symm]; exact (P.nondeg i hi).image h.symm.injective
  full i hi := by rw [← preimage_compl, ← h.image_symm]; exact (P.full i hi).image _ h.symm.continuous.continuousOn
  sub i hi z hz := by
    obtain ⟨h1, h2⟩ := P.sub i hi hz
    exact ⟨(C.dom' z).2 h1, (C.dom z).2 h2⟩
  disj i hi j hj hij := (P.disj i hi j hj hij).preimage h
  crit := P.crit
  pre := by
    have h1 : K 1 ⊆ V := fun w hw => (P.sub 1 P.two_le hw).2
    ext z
    simp only [mem_preimage]
    constructor
    · intro hz
      have hz' : F z ∈ U := (C.dom _).2 (h1 hz)
      rw [C.dyn z hz'] at hz
      exact P.pre.subset hz
    · intro hz
      have h2 : F₁ (h z) ∈ K 1 := P.pre.symm.subset hz
      rwa [C.dyn z ((C.dom' z).2 (h1 h2))]
  inj j h1 hj a ha b hb hab := by
    have ha' := (C.dom' a).2 (P.sub j hj ha).1
    have hb' := (C.dom' b).2 (P.sub j hj hb).1
    exact h.injective (P.inj j h1 hj ha hb (by rw [← C.dyn a ha', ← C.dyn b hb', hab]))
  onto j h1 hj := by
    have e := P.onto j h1 hj
    ext w
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [C.dyn z ((C.dom' z).2 (P.sub j hj hz).1), ← e]; exact mem_image_of_mem _ hz
    · intro hw
      obtain ⟨u, hu, he⟩ := e.symm.subset hw
      refine ⟨h.symm u, by rwa [h.apply_symm_apply], h.injective ?_⟩
      rw [C.dyn _ ((C.dom' _).2 (by rw [h.apply_symm_apply]; exact (P.sub j hj hu).1)), h.apply_symm_apply, he]

omit C in
/-- the inverse of `h` is a homeomorphism of `B` onto `h⁻¹(B)` -/
lemma homeoOn_symm (B : Set ℂ) : Height.HomeoOn h.symm B (h ⁻¹' B) :=
  ⟨h.symm.continuous.continuousOn, fun z hz => by rwa [mem_preimage, h.apply_symm_apply], h, h.continuous.continuousOn, fun _ hz => hz, fun z _ => h.apply_symm_apply z, fun z _ => h.symm_apply_apply z⟩

omit C in
lemma outer_symm {k : ℂ → ℂ} {B : Set ℂ} (ho : Outer k B) : Outer (fun z => h.symm (k z)) (h ⁻¹' B) := fun D hD hDc => by
  filter_upwards [ho (h '' D) (by rintro _ ⟨z, hz, rfl⟩; exact hD hz) (hDc.image h.continuous)] with z hz hz'
  exact hz ⟨_, hz', h.apply_symm_apply _⟩

omit C in
lemma htpy_symm {H : ℝ × ℂ → ℂ} {u v : ℂ → ℂ} {A B : Set ℂ} (hH : Htpy H u v A B) : Htpy (fun x => h.symm (H x)) (fun z => h.symm (u z)) (fun z => h.symm (v z)) A (h ⁻¹' B) :=
  ⟨h.symm.continuous.comp_continuousOn hH.cont, fun x hx => by rw [mem_preimage, h.apply_symm_apply]; exact hH.maps hx, fun z hz => by simp only [hH.zero z hz], fun z hz => by simp only [hH.one z hz]⟩

/-- **the marking passes from `F₁` to `F`** -/
theorem marked (ho : ∀ z : ℂ, WindAt h.symm z 1) {a : ℂ} {N : ℕ} (M : Marked a F₁ V p K N) : Marked a F U p (fun j => h ⁻¹' K j) N := by
  have hU : ∀ n : ℕ, F^[n] ⁻¹' U = h ⁻¹' (F₁^[n] ⁻¹' V) := fun n => by ext z; exact (C.iter n z).1
  refine ⟨M.model, fun n hn => ?_, fun n h1 hn => ?_⟩
  · obtain ⟨k, k', k1, k2, k3, k4, k5, k6, k7, H, k8⟩ := M.first n hn
    have e1 : F^[n] ⁻¹' U \ cyc p (fun j => h ⁻¹' K j) = h ⁻¹' (F₁^[n] ⁻¹' V \ cyc p K) := by rw [hU, cyc_pre]; rfl
    have hsub : ∀ w, F₁^[n + 1] w ∈ V → F₁ w ∈ V := fun w hw => first C.sub₁ n _ hw
    have e2 : F^[n + 1] ⁻¹' U \ F ⁻¹' cyc p (fun j => h ⁻¹' K j) = h ⁻¹' (F₁^[n + 1] ⁻¹' V \ F₁ ⁻¹' cyc p K) := by
      rw [hU, cyc_pre]
      ext z
      refine and_congr_right fun hz => not_congr ?_
      change h (F z) ∈ cyc p K ↔ F₁ (h z) ∈ cyc p K
      rw [C.dyn z ((C.dom' z).2 (hsub _ hz))]
    unfold Mark₁
    rw [e1, e2, hU n, hU (n + 1)]
    refine ⟨fun z => h.symm (k z), fun z => h.symm (k' z), homeoOn_trans k1 (homeoOn_symm _), orient_comp ho k2, outer_symm k3, homeoOn_trans k4 (homeoOn_symm _), orient_comp ho k5, outer_symm k6, fun z hz => ?_, _, htpy_symm k8⟩
    have h2 : F₁ (k' z) ∈ V := hsub _ (k4.2.1 hz).1
    refine h.injective ?_
    rw [h.apply_symm_apply, C.dyn _ ((C.dom' _).2 (by rwa [h.apply_symm_apply])), h.apply_symm_apply, k7 z hz]
  · obtain ⟨Φ, k1, k2, H, k3, W, k4, k5, k6⟩ := M.second n h1 hn
    have e1 : F^[n] ⁻¹' U \ cyc p (fun j => h ⁻¹' K j) = h ⁻¹' (F₁^[n] ⁻¹' V \ cyc p K) := by rw [hU, cyc_pre]; rfl
    have e0 : U = h ⁻¹' V := by ext z; exact C.dom z
    have e2 : U \ cyc p (fun j => h ⁻¹' K j) = h ⁻¹' (V \ cyc p K) := by rw [e0, cyc_pre]; rfl
    have hh : ∀ B : Set ℂ, Height.HomeoOn h (h ⁻¹' B) B := fun B => ⟨h.continuous.continuousOn, fun _ hz => hz, h.symm, h.symm.continuous.continuousOn, fun z hz => by rwa [mem_preimage, h.apply_symm_apply], fun z _ => h.symm_apply_apply z, fun z _ => h.apply_symm_apply z⟩
    refine ⟨fun z => h.symm (Φ (h z)), ?_, ?_, fun x => h.symm (H (x.1, h x.2)), ⟨?_, ?_, ?_, ?_⟩, h ⁻¹' W, k4.preimage h.continuous, ?_, ?_⟩
    · rw [hU]
      conv_rhs => rw [e0]
      exact homeoOn_trans (homeoOn_trans (hh _) k1) (homeoOn_symm _)
    · rw [cyc_pre, ← h.image_symm, image_image]
      simp only [h.apply_symm_apply]
      conv_rhs => rw [← k2, image_image]
    · refine h.symm.continuous.comp_continuousOn (k3.cont.comp (by fun_prop) fun x hx => ⟨hx.1, ?_⟩)
      have := hx.2; rw [e1] at this; exact this
    · intro x hx
      have h2 := hx.2; rw [e1] at h2
      rw [e2, mem_preimage, h.apply_symm_apply]
      exact k3.maps (x := (x.1, h x.2)) ⟨hx.1, h2⟩
    · intro z hz
      rw [e1] at hz
      simp only [k3.zero _ hz, id, h.symm_apply_apply]
    · intro z hz
      rw [e1] at hz
      simp only [k3.one _ hz]
    · rw [cyc_pre]; exact preimage_mono k5
    · intro t ht z hz
      rw [e1] at hz
      simp only [k6 t ht _ hz, h.symm_apply_apply]

end Cnj

end MLC.Ub
