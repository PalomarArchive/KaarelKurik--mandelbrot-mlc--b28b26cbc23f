module

public import MLC.SnA
public import MLC.ArL

@[expose] public section

/-! # Tuning maps are quasisymmetric, II: curves of maps

* `Curve.isMk`: a curve meets the classes near its class once each;
* `Curve.qs`: **two curves in one slice with near base points correspond quasisymmetrically**;
* `inv_qs`: so this is an invariant property of curves;
* `tau_qs`: **every tuning map is quasisymmetric near every point of `∂M` other than `1/4`**, on the parameters of `∂M` and the centers. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lg MLC.Ly
open MLC.Tun (q4)

local notation "𝕋" => MLC.Tn.TT Tn.dht

variable {y₀ : M} {g : ℂ → ℂ} {U Q T V' : Set ℂ} {γ : ℂ → Tan U}

/-- three points of a family that moves holomorphically without collisions -/
lemma Ogg.fam {K : ℝ} (hK : Ogg K) {R : ℝ} (hR : 0 < R) {a w : ℂ} (hw : ‖w - a‖ ≤ R / 2) {X : Type*} {V : Set X} {F : X → ℂ → ℂ} (hF : ∀ x ∈ V, DifferentiableOn ℂ (F x) (ball a R)) (hi : ∀ u ∈ ball a R, InjOn (fun x => F x u) V)
    {x y z : X} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (hxz : x ≠ z) : ‖F x w - F y w‖ ≤ K * Gg 5 (‖F x a - F y a‖ / ‖F x a - F z a‖) * ‖F x w - F z w‖ := by
  have ham : a ∈ ball a R := mem_ball_self hR
  have hne : ∀ {x y : X}, x ∈ V → y ∈ V → x ≠ y → ∀ u ∈ ball a R, F x u ≠ F y u := fun hx hy h u hu e => h (hi u hu hx hy e)
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith [hK.1]) (gg_nonneg (by positivity))) (norm_nonneg _)
  rcases eq_or_ne y z with rfl | hyz
  · rw [div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne hx hy hxy a ham))), gg_small (by norm_num) zero_le_one le_rfl, Real.one_rpow, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) hK.1
  · exact hK.three hR hw (hF x hx) (hF y hy) (hF z hz) fun u hu => ⟨hne hx hy hxy u hu, hne hx hz hxz u hu, hne hy hz hyz u hu⟩

variable {h₀ e : Tan U} {ρ r : ℝ} {Λ : M → Tan U → ℂ}

theorem Curve.isMk (hy : (y₀ : ℂ) ∈ frontier M) (G : Graph y₀ Q T h₀ e ρ r Λ) (C : Curve y₀ g V' Q γ) (h0 : γ 0 ∈ ball h₀ ρ) : Mk y₀ (mrk Q γ) where
  near V hV := by
    obtain ⟨T', t1, t2, t3⟩ := C.good
    exact C.cont.eventually (near_cls C.uo C.sub t1 t2 t3 C.cls hV)
  hit W hW := by
    obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 hW
    obtain ⟨V, k1, k2, ε, k3, k4, a, X, ⟨-, ha⟩, w1, w2, w3, w4⟩ := C.fam hy G h0 hδ
    filter_upwards [eventually_nhdsWithin_iff.1 k1] with x hx hi
    have h1 := w4 x (hx hi)
    exact ⟨_, hδW (ball_subset_ball k4 h1.1), (h1.2 _ h1.1).2 rfl⟩
  uniq := by
    obtain ⟨T', t1, t2, t3⟩ := C.good
    obtain ⟨δ, hδ, hD⟩ := Metric.eventually_nhds_iff_ball.1 C.inj
    refine ⟨_, inter_mem (ball_mem_nhds 0 hδ) (C.cont.eventually t3), fun t ht t' ht' x x' hx a b => ⟨fun h => ?_, fun h => ?_⟩⟩
    · subst h; exact cls_inj ht.2.ql a b
    · subst h; exact hD (t, t') (by rw [← ball_prod_same]; exact ⟨ht.1, ht'.1⟩) x hx a b

/-- **two curves in one slice, with near base points** -/
theorem Curve.qs (hy : (y₀ : ℂ) ∈ frontier M) (G : Graph y₀ Q T h₀ e ρ r Λ) {g' : ℂ → ℂ} {W' : Set ℂ} {γ' : ℂ → Tan U} (C : Curve y₀ g V' Q γ) (C' : Curve y₀ g' W' Q γ') (h0 : γ 0 ∈ ball h₀ (ρ / 8)) (h0' : γ' 0 ∈ ball h₀ (ρ / 8)) :
    Qs (mrk Q γ) (mrk Q γ') := by
  have hρ := G.hρ
  have hs : ball h₀ (ρ / 8) ⊆ ball h₀ ρ := ball_subset_ball (by linarith)
  obtain ⟨K, hK⟩ := omit_gg
  have hK1 := hK.1
  obtain ⟨V₁, k1, k2, ε, k3, -, a, X, ⟨-, ha⟩, w1, w2, w3, w4⟩ := C.fam hy G (hs h0) one_pos
  obtain ⟨V₂, k1', k2', ε', k3', -, a', X', ⟨-, ha'⟩, w1', w2', w3', w4'⟩ := C'.fam hy G (hs h0') one_pos
  set V := {x | (x ∈ V₁ ∧ x ∈ V₂) ∧ AnalyticOnNhd ℂ (Λ x) (ball h₀ ρ) ∧ ∀ h ∈ ball h₀ ρ, ‖Λ x h‖ < r ∧ ∀ l : ℂ, ‖l‖ ≤ r → (Cls x (fn (h + l • e)) (cs (fn (h + l • e)) U Q) ↔ l = Λ x h)}
  have hV : V ∈ 𝓝[Idx] y₀ := inter_mem (inter_mem k1 k1') G.graph
  have hiV : ∀ h ∈ ball h₀ ρ, InjOn (fun x => Λ x h) V := fun h hh x hx x' hx' e' => by
    have a1 := ((hx.2.2 h hh).2 _ (hx.2.2 h hh).1.le).2 rfl
    have a2 := ((hx'.2.2 h hh).2 (Λ x h) (hx.2.2 h hh).1.le).2 e'
    exact cls_inj (G.good h hh _ (hx.2.2 h hh).1.le).ql a1 a2
  -- between the base points
  have mid : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ z → ‖Λ x (γ' 0) - Λ y (γ' 0)‖ ≤ K * Gg 5 (‖Λ x (γ 0) - Λ y (γ 0)‖ / ‖Λ x (γ 0) - Λ z (γ 0)‖) * ‖Λ x (γ' 0) - Λ z (γ' 0)‖ := fun x hx y hy' z hz hxz => by
    have hR : ‖γ' 0 - γ 0‖ ≤ ρ / 4 := by
      rw [show γ' 0 - γ 0 = (γ' 0 - h₀) - (γ 0 - h₀) by abel]
      exact (norm_sub_le _ _).trans (by linarith [mem_ball_iff_norm.1 h0, mem_ball_iff_norm.1 h0'])
    obtain ⟨L, L1, L2, L3, L4⟩ : ∃ L : ℂ → Tan U, Differentiable ℂ L ∧ MapsTo L (ball 0 1) (ball h₀ ρ) ∧ L 0 = γ 0 ∧ ∃ w : ℂ, ‖w‖ ≤ 1 / 2 ∧ L w = γ' 0 := by
      rcases eq_or_ne (γ' 0) (γ 0) with h | h
      · exact ⟨fun _ => γ 0, by fun_prop, fun _ _ => hs h0, rfl, 0, by simp, h.symm⟩
      · obtain ⟨L, L1, L2, L3, L4⟩ := disk_two hρ (ball_subset_closedBall (ball_subset_ball (by linarith) h0) : γ 0 ∈ closedBall h₀ (ρ / 2)) h
        exact ⟨L, L1, L2, L3, _, by rw [norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ hρ]; linarith, L4⟩
    obtain ⟨w, hw, L4⟩ := L4
    have := hK.fam one_pos (a := 0) (w := w) (V := V) (F := fun x u => Λ x (L u)) (by simpa using hw) (fun x hx => hx.2.1.differentiableOn.comp L1.differentiableOn L2) (fun u hu => hiV _ (L2 hu)) hx hy' hz hxz
    simpa only [L3, L4] using this
  have h1m : ball (1 : ℂ) 2 ⊆ ball 0 3 := fun z hz => by
    rw [mem_ball_iff_norm] at hz; rw [mem_ball_zero_iff]
    have := norm_add_le (z - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
  have h0m : ball (0 : ℂ) 2 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have fst : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ z → ‖Λ x (γ 0) - Λ y (γ 0)‖ ≤ K * Gg 5 (‖X x 1 - X y 1‖ / ‖X x 1 - X z 1‖) * ‖Λ x (γ 0) - Λ z (γ 0)‖ := fun x hx y hy' z hz hxz => by
    have := hK.fam two_pos (a := 1) (w := 0) (V := V₁) (F := X) (by simp) (fun x hx => (w1 x hx).mono h1m) (fun u hu => w2 u (h1m hu)) hx.1.1 hy'.1.1 hz.1.1 hxz
    rw [w3 x hx.1.1, w3 y hy'.1.1, w3 z hz.1.1, ← mul_sub, ← mul_sub, norm_mul, norm_mul]
    calc _ ≤ ‖-a‖ * (K * Gg 5 (‖X x 1 - X y 1‖ / ‖X x 1 - X z 1‖) * ‖X x 0 - X z 0‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by ring
  have lst : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ z → ‖X' x 1 - X' y 1‖ ≤ K * Gg 5 (‖Λ x (γ' 0) - Λ y (γ' 0)‖ / ‖Λ x (γ' 0) - Λ z (γ' 0)‖) * ‖X' x 1 - X' z 1‖ := fun x hx y hy' z hz hxz => by
    have := hK.fam two_pos (a := 0) (w := 1) (V := V₂) (F := X') (by simp) (fun x hx => (w1' x hx).mono h0m) (fun u hu => w2' u (h0m hu)) hx.1.2 hy'.1.2 hz.1.2 hxz
    rwa [w3' x hx.1.2, w3' y hy'.1.2, w3' z hz.1.2, ← mul_sub, ← mul_sub, norm_mul, norm_mul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 (neg_ne_zero.2 ha'))]
  obtain ⟨O, o1, o2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
  refine ⟨K * (K * K ^ (5 : ℝ)) ^ (5 : ℝ), 5 * 5 * 5, ?_, by norm_num, _, inter_mem (inter_mem (ball_mem_nhds 0 k3) (ball_mem_nhds 0 k3')) ((C.isMk hy G (hs h0)).near O o1), fun x s s' hs' hne => ?_⟩
  · have h1 : 1 ≤ K * K ^ (5 : ℝ) := one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_rpow hK1 (by norm_num))
    exact one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_rpow h1 (by norm_num))
  have hx : ∀ i, x i ∈ V := fun i => o2 ⟨(hs' i).2.1.2 _ (hs' i).2.2.2.1, (hs' i).1⟩
  have e1 : ∀ i, s i = X (x i) 1 := fun i => ((w4 _ (hx i).1.1).2 _ (hs' i).2.1.1.1).1 (hs' i).2.2.2.1
  have e2 : ∀ i, s' i = X' (x i) 1 := fun i => ((w4' _ (hx i).1.2).2 _ (hs' i).2.2.1.1.2).1 (hs' i).2.2.2.2
  have hxz : x 0 ≠ x 2 := fun h => hne (by rw [e1, e1, h])
  have m0 : 0 < ‖Λ (x 0) (γ 0) - Λ (x 2) (γ 0)‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hxz (hiV _ (hs h0) (hx 0) (hx 2) h))
  have m1 : 0 < ‖Λ (x 0) (γ' 0) - Λ (x 2) (γ' 0)‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hxz (hiV _ (hs h0') (hx 0) (hx 2) h))
  rw [e1, e1, e1, e2, e2, e2]
  have h5 : (1 : ℝ) ≤ 5 := by norm_num
  have a1 := gg_comp h5 h5 hK1 hK1 (by positivity) (by positivity) ((div_le_iff₀ m0).2 (fst _ (hx 0) _ (hx 1) _ (hx 2) hxz)) (mid _ (hx 0) _ (hx 1) _ (hx 2) hxz) (norm_nonneg _)
  exact gg_comp (by norm_num) h5 (one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_rpow hK1 (by norm_num))) hK1 (by positivity) (by positivity) ((div_le_iff₀ m1).2 a1) (lst _ (hx 0) _ (hx 1) _ (hx 2) hxz) (norm_nonneg _)

/-- **quasisymmetric correspondence with a fixed curve is an invariant property** -/
theorem inv_qs (hy : (y₀ : ℂ) ∈ frontier M) {P₀ : ℂ → M → Prop} (m : Mk y₀ P₀) : Inv y₀ fun P => Qs P₀ P ∧ Qs P P₀ where
  congr _ _ h q := ⟨q.1.congr_right h, q.2.congr_left h⟩
  near _ _ _ _ _ _ _ _ G _ _ _ _ _ _ C C' h0 h0' q := by
    have hs : ∀ {U : Set ℂ} (h₀ : Tan U) {ρ : ℝ}, 0 < ρ → ball h₀ (ρ / 8) ⊆ ball h₀ ρ := fun _ _ hρ => ball_subset_ball (by linarith)
    have m1 := C.isMk hy G (hs _ G.hρ h0)
    have m2 := C'.isMk hy G (hs _ G.hρ h0')
    exact ⟨q.1.trans (C.qs hy G C' h0 h0') m m1, (C'.qs hy G C h0' h0).trans q.2 m2 m1⟩

/-- the parameters near `y₀` as a curve -/
def par (y₀ : M) (t : ℂ) (x : M) : Prop := (x : ℂ) = y₀ + t

lemma par_mk (y₀ : M) : Mk y₀ (par y₀) where
  near V hV := by
    obtain ⟨O, o1, o2⟩ := mem_nhds_subtype M y₀ V |>.1 hV
    have h1 : Tendsto (fun t : ℂ => (y₀ : ℂ) + t) (𝓝 0) (𝓝 y₀) := (continuous_const.add continuous_id).tendsto' _ _ (add_zero _)
    filter_upwards [h1.eventually o1] with t ht x hx
    exact o2 (by rw [mem_preimage, show (x : ℂ) = y₀ + t from hx]; exact ht)
  hit W hW := by
    have h1 : Tendsto (fun x : M => (x : ℂ) - y₀) (𝓝 y₀) (𝓝 0) := (continuous_subtype_val.sub continuous_const).tendsto' _ _ (sub_self _)
    filter_upwards [h1.eventually hW] with x hx _
    exact ⟨_, hx, (add_sub_cancel _ _).symm⟩
  uniq := ⟨univ, univ_mem, fun t _ t' _ x x' _ (a : _ = _) (b : _ = _) => by rw [Subtype.ext_iff, a, b, add_right_inj]⟩

/-- **every normalized map of class `y₀`** -/
theorem has_qs (hy : (y₀ : ℂ) ∈ frontier M) {g : ℂ → ℂ} {V' V : Set ℂ} (hg : QL g V' V) (hn : Nrm g) (hc : Cls y₀ g V') : Has (fun P => Qs (par y₀) P ∧ Qs P (par y₀)) y₀ g V' := by
  refine (has_class (inv_qs hy (par_mk y₀)) hy hg hn hc).2 ?_
  obtain ⟨U, Q, γ, C, key⟩ := quad_curve y₀
  have h1 : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 * Gg 1 ρ := fun ρ h => by simp [Gg]
  have key2 : ∀ {a b c a' b' c' : ℂ}, a = a' → b = b' → c = c' → a ≠ c → ‖a' - b'‖ ≤ 1 * Gg 1 (‖a - b‖ / ‖a - c‖) * ‖a' - c'‖ := by
    rintro a b c _ _ _ rfl rfl rfl h
    exact (div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 h))).1 (h1 _ (by positivity))
  refine ⟨U, Q, γ, C, ⟨1, 1, le_rfl, le_rfl, _, key, fun x s s' hs hne => ?_⟩, ⟨1, 1, le_rfl, le_rfl, _, key, fun x s s' hs hne => ?_⟩⟩
  · have e : ∀ i, s i = s' i := fun i => add_left_cancel ((hs i).2.2.2.1.symm.trans ((hs i).2.2.1 _ (hs i).2.2.2.2))
    exact key2 (e 0) (e 1) (e 2) hne
  · have e : ∀ i, s i = s' i := fun i => add_left_cancel (((hs i).2.1 _ (hs i).2.2.2.1).symm.trans (hs i).2.2.2.2)
    exact key2 (e 0) (e 1) (e 2) hne

/-- **tuning maps are quasisymmetric near the points of `∂M` other than `1/4`** -/
theorem tau_qs (w : List (𝕋).P) (i : (𝕋).P) (hy4 : y₀ ≠ q4) (hy : (y₀ : ℂ) ∈ frontier M) : ∃ K A : ℝ, 1 ≤ K ∧ 1 ≤ A ∧ ∃ N ∈ 𝓝 y₀, ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, x ∈ Idx → y ∈ Idx → z ∈ Idx → x ≠ z →
    ‖pt 𝕋 w i x - pt 𝕋 w i y‖ ≤ K * Gg A (‖(x - y : ℂ)‖ / ‖(x - z : ℂ)‖) * ‖pt 𝕋 w i x - pt 𝕋 w i z‖ := by
  obtain ⟨g, V', V, U, Q, γ, hq, hn, hc, C, key⟩ := ren_curve w i hy4
  obtain ⟨K, A, hK, hA, W, hW, H⟩ := ((C.has_iff (inv_qs hy (par_mk y₀)) hy hq hn hc).1 (has_qs hy hq hn hc)).1
  have h1 : Tendsto (fun x : M => (x : ℂ) - y₀) (𝓝 y₀) (𝓝 0) := (continuous_subtype_val.sub continuous_const).tendsto' _ _ (sub_self _)
  have h2 : Tendsto (fun x : M => pt 𝕋 w i x - pt 𝕋 w i y₀) (𝓝 y₀) (𝓝 0) := ((continuous_subtype_val.comp ((𝕋).continuous_comp (w ++ [i]))).sub continuous_const).tendsto' _ _ (sub_self _)
  refine ⟨K, A, hK, hA, _, inter_mem (h1.eventually hW) (h2.eventually (inter_mem hW key)), fun x hx y hy z hz ix iy iz hxz => ?_⟩
  have := H ![x, y, z] (fun j => (![x, y, z] j : ℂ) - y₀) (fun j => pt 𝕋 w i (![x, y, z] j) - pt 𝕋 w i y₀) (fun j => by
    have hj : ∀ v ∈ {v : M | (v : ℂ) - y₀ ∈ W} ∩ {v | pt 𝕋 w i v - pt 𝕋 w i y₀ ∈ W ∩ {d | ∀ x : M, mrk Q γ d x ↔ (pt 𝕋 w i x : ℂ) = pt 𝕋 w i y₀ + d}}, v ∈ Idx → v ∈ Idx ∧ (v : ℂ) - y₀ ∈ W ∧ pt 𝕋 w i v - pt 𝕋 w i y₀ ∈ W ∧ par y₀ ((v : ℂ) - y₀) v ∧ mrk Q γ (pt 𝕋 w i v - pt 𝕋 w i y₀) v :=
      fun v hv iv => ⟨iv, hv.1, hv.2.1, (add_sub_cancel _ _).symm, (hv.2.2 v).2 (add_sub_cancel _ _).symm⟩
    fin_cases j
    · exact hj x hx ix
    · exact hj y hy iy
    · exact hj z hz iz) (fun h => hxz (Subtype.ext (sub_left_injective h)))
  simpa using this

end MLC.Ar
