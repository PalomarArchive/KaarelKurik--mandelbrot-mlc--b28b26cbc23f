module

public import MLC.QbG

@[expose] public section

/-! # Injectivity on the horseshoe, II: a tower is determined by the germ of its map of level 0

* `Ch`: the levels of a tower in the plane of level 0: quadratic-like maps `g 0, g 1, …`, each an iterate of the next near its filled set, whose ranges exhaust the plane;
* `Ch.far`: if `g 0` and `g' 0` have the same germ at `0`, each `g m` is an iterate of all `g' i` with `i` large, and conversely;
* `Ch.per`: **the periods of the levels 1 agree.** Take `g' 1`, then `g i` above it, then `g' l` above that. In the second tower `g' 1` is a simple renormalization of `g' l`, so (`renorm_tr`) of `g i`; and the periods of the simple renormalizations of `g i` are those of the levels of the first tower;
* `Ch.uniq`: all levels agree;
* `tow_inj`: **the germ at `0` of the map of a tower determines the two-sided sequence.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lit MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b N : ℕ}

/-- the letters of a parameter are unique -/
lemma itin_uniq {x : M} {l l' : ℕ → (𝕋).P} (h : (𝕋).Itin x l) (h' : (𝕋).Itin x l') : l = l' := by
  have e : ∀ n, (𝕋).pre l n = (𝕋).pre l' n := fun n => by
    rcases (𝕋).prefix_or_prefix (h n) (h' n) with k | k
    · exact k.eq_of_length (by rw [TuningData.pre_length, TuningData.pre_length])
    · exact (k.eq_of_length (by rw [TuningData.pre_length, TuningData.pre_length])).symm
  funext j
  exact List.map_inj_left.1 (e (j + 1)) j (List.mem_range.2 (Nat.lt_succ_self j))

/-! ## 1. Chains in one plane -/

/-- the period of the level `m` in the level `m + j` -/
def Pd (ω : ℤ → (𝕋).P) (m j : ℕ) : ℕ := ∏ i ∈ Finset.range j, (𝕋).period (ω (-((m + i : ℕ) : ℤ)))

lemma Pd_pos (ω : ℤ → (𝕋).P) (m j : ℕ) : 1 ≤ Pd ω m j := Finset.prod_pos fun _ _ => two_pos.trans_le ((𝕋).two_le_period _)

lemma Pd_add (ω : ℤ → (𝕋).P) (m i j : ℕ) : Pd ω m (i + j) = Pd ω m i * Pd ω (m + i) j := by
  rw [Pd, Finset.prod_range_add]; simp only [Pd, Nat.add_assoc]

lemma Pd_one (ω : ℤ → (𝕋).P) (m : ℕ) : Pd ω m 1 = (𝕋).period (ω (-(m : ℤ))) := by simp [Pd]

lemma Pd_mono (ω : ℤ → (𝕋).P) (m : ℕ) {i j : ℕ} (h : i ≤ j) : Pd ω m i ≤ Pd ω m j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Pd_add]; exact Nat.le_mul_of_pos_right _ (Pd_pos _ _ _)

/-- the levels above the level `i`, as levels of the parameter -/
lemma lvl_Pd (ω : ℤ → (𝕋).P) {i j : ℕ} (h : j ≤ i) : (𝕋).lvlPeriod (fun k : ℕ => ω (1 - i + k)) j = Pd ω (i - j) j := by
  rw [TuningData.lvlPeriod, Pd, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  congr 2; omega

/-- the levels of a tower in the plane of level 0 -/
structure Ch (ω : ℤ → (𝕋).P) (g : ℕ → ℂ → ℂ) (U V : ℕ → Set ℂ) (y : ℕ → M) : Prop where
  ql : ∀ m, QL (g m) (U m) (V m)
  cls : ∀ m, Cls (y m) (g m) (U m)
  it : ∀ m : ℕ, (𝕋).Itin (y m) fun j : ℕ => ω (1 - m + j)
  rt : ∀ m : ℕ, Rt ((𝕋).period (ω (-m))) (g m) (U m) (g (m + 1)) (U (m + 1))
  exh : ∀ R : ℝ, ∃ m, ∀ n ≥ m, ball (0 : ℂ) R ⊆ V n

namespace Ch
variable {ω ω' : ℤ → (𝕋).P} {g g' : ℕ → ℂ → ℂ} {U V U' V' : ℕ → Set ℂ} {y y' : ℕ → M}

lemma qc (C : Ch ω g U V y) (m : ℕ) : Qc (g m) (U m) (y m) := ⟨⟨_, C.ql m⟩, C.cls m, Bd.renPeriods_infinite₀ Ck.out (C.it m)⟩

lemma up (C : Ch ω g U V y) (m j : ℕ) : Rt (Pd ω m j) (g m) (U m) (g (m + j)) (U (m + j)) := by
  induction j with
  | zero => exact Rt.refl _ _
  | succ j ih =>
    rw [Pd_add, Pd_one, Nat.mul_comm]
    exact ih.trans (C.qc _) (C.rt (m + j))

lemma up' (C : Ch ω g U V y) {m i : ℕ} (h : m ≤ i) : Rt (Pd ω m (i - m)) (g m) (U m) (g i) (U i) := by
  have := C.up m (i - m); rwa [Nat.add_sub_cancel' h] at this

/-- the chain without its first level -/
lemma tail (C : Ch ω g U V y) : Ch (fun j => ω (j - 1)) (fun m => g (m + 1)) (fun m => U (m + 1)) (fun m => V (m + 1)) fun m => y (m + 1) where
  ql _ := C.ql _
  cls _ := C.cls _
  it m := by
    have := C.it (m + 1)
    refine (iff_of_eq ?_).1 this
    congr 1; funext j; congr 1; push_cast; ring
  rt m := by
    have := C.rt (m + 1)
    rwa [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by push_cast; ring] at this
  exh R := let ⟨m, hm⟩ := C.exh R; ⟨m, fun n hn => hm _ (by omega)⟩

/-- the simple renormalizations of a level: the levels below -/
lemma ren (C : Ch ω g U V y) {m i : ℕ} (h : m < i) : Renorm (y i : ℂ) (Pd ω m (i - m)) := by
  have h1 : Pd ω m (i - m) ∈ renPeriods (y i : ℂ) := by
    rw [Ck.periods_eq (C.it i)]
    refine ⟨i - m - 1, ?_⟩
    change (𝕋).lvlPeriod (fun k : ℕ => ω (1 - i + k)) (i - m - 1 + 1) = _
    rw [lvl_Pd ω (by omega), show i - m - 1 + 1 = i - m by omega, show i - (i - m) = m by omega]
  exact h1

/-- … and there are no others -/
lemma ren_only (C : Ch ω g U V y) {i r P : ℕ} (hP : 2 ≤ P) (hr : Renorm (y i : ℂ) r) (h : r * P = Pd ω 0 i) : ∃ j, 1 ≤ j ∧ P = Pd ω 0 j := by
  have h1 : r ∈ renPeriods (y i : ℂ) := hr
  rw [Ck.periods_eq (C.it i)] at h1
  obtain ⟨n, rfl⟩ := h1
  change (𝕋).lvlPeriod (fun k : ℕ => ω (1 - i + k)) (n + 1) * P = _ at h
  rcases Nat.lt_or_ge i (n + 1) with hn | hn
  · exfalso
    have h2 : Pd ω 0 i ≤ (𝕋).lvlPeriod (fun k : ℕ => ω (1 - i + k)) (n + 1) := by
      have h3 := lvl_Pd ω (le_refl i)
      rw [Nat.sub_self] at h3
      rw [← h3]
      exact (strictMono_nat_of_lt_succ (TuningData.lvlPeriod_lt _ _)).monotone hn.le
    have h4 := Pd_pos ω 0 i
    have h5 := Nat.mul_le_mul h2 hP
    omega
  · rw [lvl_Pd ω hn] at h
    have h2 : Pd ω 0 i = Pd ω 0 (i - (n + 1)) * Pd ω (i - (n + 1)) (n + 1) := by
      have := Pd_add ω 0 (i - (n + 1)) (n + 1)
      rwa [Nat.sub_add_cancel hn, Nat.zero_add] at this
    rw [h2, Nat.mul_comm] at h
    have h3 := Nat.eq_of_mul_eq_mul_right (Pd_pos ω _ _) h
    refine ⟨_, Nat.pos_of_ne_zero fun h4 => ?_, h3⟩
    rw [h4] at h3; simp [Pd] at h3; omega

/-- **each level is an iterate of the high levels of the other chain** -/
lemma far (C : Ch ω g U V y) (C' : Ch ω' g' U' V' y') (he : g 0 =ᶠ[𝓝 0] g' 0) (m : ℕ) : ∃ i₀, ∀ i ≥ i₀, ∃ r, 1 ≤ r ∧ r * Pd ω 0 m = Pd ω' 0 i ∧ Rt r (g m) (U m) (g' i) (U' i) := by
  obtain ⟨R, hR⟩ := ((C.ql m).2.1.isBounded.subset subset_closure).subset_ball 0
  obtain ⟨i₀, hi⟩ := C'.exh R
  refine ⟨i₀, fun i hin => ?_⟩
  have h1 := (C.up' (Nat.zero_le m)).2 0 (C.cls 0).1
  have h2 := (C'.up' (Nat.zero_le i)).2 0 (C'.cls 0).1
  rw [Nat.sub_zero] at h1 h2
  obtain ⟨h3, h4⟩ := nest_sub (C.ql m) (C'.ql i) (C.cls m).1 (C.cls m).2.1.isPreconnected (C'.cls i).1 (Pd_pos ω' 0 i) (h1.symm.trans (he.trans h2)) (hR.trans (hi i hin))
  exact exists_rt (C.qc m) (C'.qc i) (Pd_pos ω 0 m) h3 h4

/-- the period of the level 1 of the second chain is the period of a level of the first -/
lemma per₁ (C : Ch ω g U V y) (C' : Ch ω' g' U' V' y') (he : g 0 =ᶠ[𝓝 0] g' 0) : ∃ j, 1 ≤ j ∧ Pd ω' 0 1 = Pd ω 0 j := by
  have h2 : 2 ≤ Pd ω' 0 1 := by rw [Pd_one]; exact (𝕋).two_le_period _
  obtain ⟨i₀, hi⟩ := C'.far C he.symm 1
  obtain ⟨r, r1, r2, R⟩ := hi (max i₀ 1) (le_max_left _ _)
  set i := max i₀ 1
  rcases Nat.lt_or_ge 1 r with hr | hr
  · obtain ⟨l₀, hl⟩ := C.far C' he i
    obtain ⟨n, n1, n2, R'⟩ := hl (max l₀ 2) (le_max_left _ _)
    set l := max l₀ 2
    have hl1 : 1 < l := lt_of_lt_of_le one_lt_two (le_max_right _ _)
    refine C.ren_only h2 (renorm_tr (C'.qc 1) (C.qc i) (C'.qc l) R R' hr n1 ?_) r2
    have h3 : n * r = Pd ω' 1 (l - 1) := by
      have h4 := Pd_add ω' 0 1 (l - 1)
      rw [Nat.add_sub_cancel' hl1.le, ← n2, ← r2, ← Nat.mul_assoc, Nat.mul_comm (Pd ω' 0 1)] at h4
      exact Nat.eq_of_mul_eq_mul_right (Pd_pos ω' 0 1) h4
    rw [h3]; exact C'.ren hl1
  · obtain rfl : r = 1 := le_antisymm hr r1
    exact ⟨i, le_max_right _ _, by rw [← r2, Nat.one_mul]⟩

/-- **the periods of the levels 1 agree** -/
theorem per (C : Ch ω g U V y) (C' : Ch ω' g' U' V' y') (he : g 0 =ᶠ[𝓝 0] g' 0) : Pd ω 0 1 = Pd ω' 0 1 := by
  obtain ⟨j, j1, h1⟩ := C.per₁ C' he
  obtain ⟨k, k1, h2⟩ := C'.per₁ C he.symm
  have h3 := Pd_mono ω 0 j1
  have h4 := Pd_mono ω' 0 k1
  omega

/-- levels with the same period agree -/
theorem same (C : Ch ω g U V y) (C' : Ch ω' g' U' V' y') (he : g 0 =ᶠ[𝓝 0] g' 0) {m m' : ℕ} (hm : Pd ω 0 m = Pd ω' 0 m') : Kf (g m) (U m) = Kf (g' m') (U' m') ∧ (∀ w ∈ Kf (g m) (U m), g m =ᶠ[𝓝 w] g' m') ∧ y m = y' m' := by
  obtain ⟨i₀, hi⟩ := C'.far C he.symm m'
  obtain ⟨r, r1, r2, R⟩ := hi (max i₀ m) (le_max_left _ _)
  set i := max i₀ m
  have hmi : m ≤ i := le_max_right _ _
  have R₁ := C.up' hmi
  have h1 : Pd ω m (i - m) = r := by
    have h2 := Pd_add ω 0 m (i - m)
    rw [Nat.add_sub_cancel' hmi, ← r2, Nat.zero_add, hm, Nat.mul_comm] at h2
    exact (Nat.eq_of_mul_eq_mul_left (Pd_pos ω' 0 m') h2).symm
  rw [h1] at R₁
  obtain ⟨H, O, L⟩ := (C.qc i).gl
  have hK : Kf (g m) (U m) = Kf (g' m') (U' m') := H.injective.image_injective ((R₁.push (C.qc m) (C.qc i) r1 L).1.symm.trans (R.push (C'.qc m') (C.qc i) r1 L).1)
  have hg : ∀ w ∈ Kf (g m) (U m), g m =ᶠ[𝓝 w] g' m' := fun w hw => (R₁.2 w hw).trans (R.2 w (hK ▸ hw)).symm
  refine ⟨hK, hg, ?_⟩
  have h2 : Cls (y m) (g' m') (U' m') := (C.cls m).transfer hK.symm (N := interior {z | g m z = g' m' z}) isOpen_interior (fun w hw => mem_interior_iff_mem_nhds.2 (hg w hw)) fun z hz => interior_subset (s := {z | g m z = g' m' z}) hz
  exact Ly.cls_inj (C'.ql m') h2 (C'.cls m')

/-- **all levels agree** -/
theorem uniq (n : ℕ) : ∀ {ω ω' : ℤ → (𝕋).P} {g g' : ℕ → ℂ → ℂ} {U V U' V' : ℕ → Set ℂ} {y y' : ℕ → M}, Ch ω g U V y → Ch ω' g' U' V' y' → g 0 =ᶠ[𝓝 0] g' 0 → y n = y' n := by
  induction n with
  | zero => intro ω ω' g g' U V U' V' y y' C C' he; exact (C.same C' he (m := 0) (m' := 0) rfl).2.2
  | succ n ih =>
    intro ω ω' g g' U V U' V' y y' C C' he
    exact ih C.tail C'.tail ((C.same C' he (C.per C' he)).2.1 0 (C.cls 1).1)

/-- **the germ of level 0 determines the letters** -/
theorem inj (C : Ch ω g U V y) (C' : Ch ω' g' U' V' y') (he : g 0 =ᶠ[𝓝 0] g' 0) : ω = ω' := by
  funext j
  have h1 := C.it (1 - j).toNat
  have h2 := C'.it (1 - j).toNat
  rw [uniq _ C C' he] at h1
  have h3 := congrFun (itin_uniq h1 h2) (j - (1 - (1 - j).toNat)).toNat
  rwa [show (1 : ℤ) - ((1 - j).toNat : ℤ) + ((j - (1 - (1 - j).toNat)).toNat : ℤ) = j by omega] at h3

end Ch

/-! ## 2. Towers -/

/-- the levels of a tower in the plane of level 0 -/
theorem Tow.ch {ρ : ℝ} (K : Tc b B δ θ N ρ) {ω : ℤ → (𝕋).P} {s : ℕ → Co} {y : ℕ → M} (T : Tow b B δ θ ω s y) :
    ∃ g U V, Ch ω g U V y ∧ g 0 = G (s 0) := by
  have hδ := K.hδ
  have hθ := K.hθ
  have H := K.hi _ _ _ _ T.pr
  set a : ℕ → ℂ := fun m => ar ((𝕋).period (ω (-m))) (G (s (m + 1)))
  set A : ℕ → ℂ := fun m => scl a 0 m
  have hA : ∀ m, A m ≠ 0 := fun m => H.scl_ne 0 m
  have hA' : ∀ m, (A m)⁻¹ ≠ 0 := fun m => inv_ne_zero (hA m)
  have hs : ∀ m, A (m + 1) = A m * a m := fun m => by have := scl_succ a 0 m; rwa [Nat.zero_add] at this
  have hinv : ∀ m z, (A (m + 1))⁻¹ * z = (A m)⁻¹ * z / a m := fun m z => by rw [hs, mul_inv, div_eq_mul_inv]; ring
  refine ⟨fun m => sc (A m)⁻¹ (G (s m)), fun m => pre (A m)⁻¹ (src (s m)), fun m => pre (A m)⁻¹ (tgt (s m)), ⟨fun m => (H.ql hθ m).sc (hA' m), fun m => (H.cls m).sc (hA' m), T.it, fun m => ⟨fun w hw => ?_, fun w hw => ?_⟩, fun R => ?_⟩, ?_⟩
  · rw [Kf_sc (hA' _)] at hw ⊢
    change (A (m + 1))⁻¹ * w ∈ Kf (G (s (m + 1))) (src (s (m + 1)))
    rw [hinv]; exact (T.pr m).nest _ hw
  · rw [Kf_sc (hA' _)] at hw
    have ho := (stay_dom (H.ql hθ m) (H.cls m).1 N).1
    have hc : ContinuousAt (fun z => (A m)⁻¹ * z) w := by fun_prop
    filter_upwards [hc.eventually_mem (ho.mem_nhds (kf_stay N hw))] with z hz
    have h1 := H.link m _ hz
    rw [sc_iterate (hA' _), inv_inv, hinv, hs, sc, inv_inv, h1]; ring
  · obtain ⟨m, hm⟩ := (tendsto_atTop.1 (H.scl_top hδ hθ 0) (|R| / ρ)).exists_forall_of_atTop
    refine ⟨m, fun n hn z hz => (H.ql hθ n).subset ?_⟩
    have h1 : |R| / ρ ≤ ‖A n‖ := hm n hn
    have h2 : ‖(A n)⁻¹ * z‖ ≤ ρ := by
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (hA n))]
      rw [div_le_iff₀ K.hρ] at h1
      exact ((mem_ball_zero_iff.1 hz).le.trans (le_abs_self R)).trans h1
    refine K.th _ (H.box n) _ (H.cls n) ?_ 0 (Nat.zero_le _)
    refine mem_cthickening_of_dist_le _ 0 _ _ (H.cls n).1 ?_
    rw [dist_zero_right]; linarith [K.hρ]
  · have : A 0 = 1 := by simp [A, scl]
    funext z; simp [this, sc]

/-- **The germ at `0` of the map of a tower determines the two-sided sequence.** -/
theorem tow_inj {ρ : ℝ} (K : Tc b B δ θ N ρ) {ω ω' : ℤ → (𝕋).P} {s s' : ℕ → Co} {y y' : ℕ → M} (T : Tow b B δ θ ω s y) (T' : Tow b B δ θ ω' s' y') (he : G (s 0) =ᶠ[𝓝 0] G (s' 0)) : ω = ω' := by
  obtain ⟨g, U, V, C, e⟩ := T.ch K
  obtain ⟨g', U', V', C', e'⟩ := T'.ch K
  exact C.inj C' (by rw [e, e']; exact he)

end MLC.Ar
