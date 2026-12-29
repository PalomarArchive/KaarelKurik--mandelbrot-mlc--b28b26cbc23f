module

public import MLC.SnH
public import MLC.QbG
public import MLC.Primitive
public import MLC.CpA
public import MLC.ArZN

@[expose] public section

/-! # Escaping maps, VI: preimages of the critical point near a little filled set

* `pre_dense`: in the filled Julia set of a map of a class of bounded type the preimages of `0` are dense;
* **`exists_tgt`: for two consecutive levels, there are preimages of `0` in the filled set of the first, off the filled set of the second and arbitrarily near it.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ} {B δ θ : ℝ}

lemma bdd_of_iter {F : ℂ → ℂ} {z : ℂ} {m : ℕ} (h : Bornology.IsBounded (range fun n : ℕ => F^[n] (F^[m] z))) : Bornology.IsBounded (range fun n : ℕ => F^[n] z) := by
  refine (h.union ((Finset.range m).finite_toSet.image fun n => F^[n] z).isBounded).subset ?_
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n m with h1 | h1
  · exact .inr ⟨n, by simpa using h1, rfl⟩
  · exact .inl ⟨n - m, by simp only [← iterate_add_apply]; congr 2; omega⟩

/-- a function whose iterates do not take the value `0` near a point with a bounded orbit has bounded orbits near it -/
lemma fpre_dense {y : ℂ} (hy : y ≠ 0) (hi : interior {z : ℂ | Bornology.IsBounded (range fun n : ℕ => (f y)^[n] z)} = ∅) {O : Set ℂ} (hO : IsOpen O) {ζ : ℂ} (hζ : ζ ∈ O) (hb : Bornology.IsBounded (range fun n : ℕ => (f y)^[n] ζ)) :
    ∃ a ∈ O, ∃ m, (f y)^[m] a = 0 := by
  by_contra! hcon
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = -y := ⟨(-y) ^ (1 / 2 : ℂ), by rw [← cpow_nat_mul]; norm_num⟩
  have hs0 : s ≠ 0 := by rintro rfl; exact hy (by linear_combination hs)
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO ζ hζ
  obtain ⟨C, hC⟩ := Bd.schottky.disk (R / ‖s‖)
  have h1 : ∀ z ∈ ball ζ (r / 2), Bornology.IsBounded (range fun n : ℕ => (f y)^[n] z) := fun z hz => by
    refine isBounded_iff_forall_norm_le.2 ⟨C * ‖s‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h2 := hC (fun u => (f y)^[n] u / s) ζ r hr ((fun u _ => ((Pseudo.f_iter_diff y n u).div_const s).differentiableWithinAt)) (fun u hu => ⟨div_ne_zero (hcon u (hrO hu) n) hs0, fun h => hcon u (hrO hu) (n + 1) (by
      rw [iterate_succ_apply', (div_eq_one_iff_eq hs0).1 h]
      show s ^ 2 + y = 0
      rw [hs]; ring)⟩) (by rw [norm_div]; exact div_le_div_of_nonneg_right (hR _ ⟨n, rfl⟩) (norm_nonneg _)) z hz
    rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 hs0)] at h2
  have h3 : ball ζ (r / 2) ⊆ interior {z : ℂ | Bornology.IsBounded (range fun n : ℕ => (f y)^[n] z)} := interior_maximal h1 isOpen_ball
  rw [hi] at h3
  exact h3 (mem_ball_self (by positivity))

lemma bty_ne0 {y : M} (hy : Bty b y) : (y : ℂ) ≠ 0 := fun h => by
  obtain ⟨l, hl, -⟩ := hy
  exact (itin_frontier hl).2 (center_off one_pos (by rw [h]; simp [f]))

/-- **the preimages of `0` are dense** -/
theorem pre_dense {g : ℂ → ℂ} {U V : Set ℂ} {y : M} (hy : Bty b y) (hQ : QL g U V) (h : Cls y g U) {O : Set ℂ} (hO : IsOpen O) {ζ : ℂ} (hζ : ζ ∈ O) (hζK : ζ ∈ Kf g U) : ∃ a ∈ O, a ∈ Kf g U ∧ ∃ m, g^[m] a = 0 := by
  obtain ⟨h0, -, N, H, L, a1, a2, a3, a4, -, -, a7, a8, -⟩ := h
  have hi : interior {z | Bornology.IsBounded (range fun n : ℕ => (f (y : ℂ))^[n] z)} = ∅ := by
    obtain ⟨l, hl, -⟩ := hy
    exact Pc.no_interior (itin_frontier hl) (Pc.deep_of_itin (Tn.sys Tn.dht) Tn.dht hl)
  have hm : ∀ z ∈ Kf g U, H z ∈ {z | Bornology.IsBounded (range fun n : ℕ => (f (y : ℂ))^[n] z)} := fun z hz => a8 ▸ mem_image_of_mem H hz
  have hc : ∀ z ∈ Kf g U, H (g z) = f y (H z) := fun z hz => a7 z (a2 hz) (a2 (Kf_maps hz))
  have hit : ∀ n, ∀ z ∈ Kf g U, g^[n] z ∈ Kf g U ∧ H (g^[n] z) = (f y)^[n] (H z) := fun n z hz => by
    induction n with
    | zero => exact ⟨hz, rfl⟩
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply']; exact ⟨Kf_maps ih.1, by rw [hc _ ih.1, ih.2]⟩
  have hH0 : H 0 = 0 := by
    have h1 := hm 0 h0
    have h2 : -H 0 ∈ {z | Bornology.IsBounded (range fun n : ℕ => (f (y : ℂ))^[n] z)} := by
      refine ((h1 : Bornology.IsBounded _).union (Bornology.isBounded_singleton (x := -H 0))).subset ?_
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact .inr rfl
      | succ n => exact .inl ⟨n + 1, by simp only [iterate_succ_apply]; congr 1; simp [f]⟩
    rw [← a8] at h2
    obtain ⟨z, hz, h3⟩ := h2
    have h4 : g z = g 0 := a4 (a2 (Kf_maps hz)) (a2 (Kf_maps h0)) (by rw [hc z hz, hc 0 h0, h3]; simp [f])
    have h5 := Primitive.ql_crit hQ z (Kf_subset hz) h4
    rw [h5] at h3
    linear_combination h3 / 2
  have hO' : IsOpen (H '' (O ∩ N)) := img_op (a3.mono inter_subset_right) (a4.mono inter_subset_right) Subset.rfl (hO.inter a1)
  obtain ⟨_, ⟨a, ha, rfl⟩, m, hm0⟩ := fpre_dense (bty_ne0 hy) hi hO' (mem_image_of_mem H ⟨hζ, a2 hζK⟩) (hm ζ hζK)
  have haK : a ∈ Kf g U := by
    have h1 : H a ∈ {z | Bornology.IsBounded (range fun n : ℕ => (f (y : ℂ))^[n] z)} := by
      have h2 := hm 0 h0
      rw [hH0, ← hm0] at h2
      exact bdd_of_iter h2
    rw [← a8] at h1
    obtain ⟨z, hz, h3⟩ := h1
    rwa [← a4 (a2 hz) ha.2 h3]
  exact ⟨a, ha.1, haK, m, a4 (a2 ((hit m a haK).1)) (a2 h0) (by rw [(hit m a haK).2, hm0, hH0])⟩

/-- **the target**: near the filled set of the second of two consecutive levels, and off it, there are points that the first map takes to the critical point -/
theorem exists_tgt (hθ : θ < 1) {i : (𝕋).P} {s₀ s₁ : Co} {y₀ y₁ : M} {a : ℂ} (H : Pr b B δ θ i s₀ s₁ y₀ y₁ a) (hy₀ : Bty b y₀) {N : Set ℂ} (hN : IsOpen N) (hKN : Kf (G s₁) (src s₁) ⊆ N) :
    ∃ r₀ ∈ N, r₀ ∉ Kf (G s₁) (src s₁) ∧ r₀ / a ∈ Kf (G s₀) (src s₀) ∧ ∃ m, (G s₀)^[m] (r₀ / a) = 0 := by
  have Q₀ := ql_G hθ H.b₀
  have Q₁ := ql_G hθ H.b₁
  have ha := H.ne hθ
  have hp := (𝕋).two_le_period i
  have hdiv : Continuous fun z : ℂ => z / a := continuous_id.div_const a
  have hmul : Continuous fun z : ℂ => a * z := continuous_const.mul continuous_id
  set K₁ : Set ℂ := (fun z => a * z) ⁻¹' Kf (G s₁) (src s₁) with hK₁
  have hKc : IsClosed K₁ := Q₁.isCompact_Kf.isClosed.preimage hmul
  have hsub : K₁ ⊆ Kf (G s₀) (src s₀) := fun z hz => by have := H.nest _ hz; rwa [mul_div_cancel_left₀ _ ha] at this
  -- the second set is smaller
  have hne : ¬ Kf (G s₀) (src s₀) ⊆ K₁ := fun hcon => by
    obtain ⟨u, hu, hu0⟩ := ql_surj Q₀ H.c₀.1
    have hu1 : u ≠ 0 := by rintro rfl; exact g0_ne hθ H.b₀ hy₀ H.c₀ hu0
    have hv := hcon hu
    have hO : ∀ᶠ z in 𝓝 (a * u), z ∈ src s₁ ∧ ∀ j < (𝕋).period i, (G s₀)^[j] (z / a) ∈ src s₀ := by
      refine (show ∀ᶠ z in 𝓝 (a * u), z ∈ src s₁ from Q₁.isOpen.mem_nhds (Kf_subset hv)).and ?_
      have h1 := (stay_dom Q₀ H.c₀.1 ((𝕋).period i)).1.mem_nhds (show u ∈ _ from kf_stay _ hu)
      have h2 : Tendsto (fun z : ℂ => z / a) (𝓝 (a * u)) (𝓝 u) := by have := hdiv.tendsto (a * u); rwa [mul_div_cancel_left₀ _ ha] at this
      filter_upwards [h2.eventually h1] with z hz j hj using hz j hj.le
    have h3 : G s₁ =ᶠ[𝓝 (a * u)] fun z => a * (G s₀)^[(𝕋).period i] (z / a) := hO.mono fun z hz => H.link z hz.1 hz.2
    obtain ⟨p, hp'⟩ : ∃ p, (𝕋).period i = p + 1 + 1 := ⟨(𝕋).period i - 2, by omega⟩
    have hd : ∀ n, ∀ z ∈ Kf (G s₀) (src s₀), DifferentiableAt ℂ (G s₀)^[n] z := fun n => by
      induction n with
      | zero => exact fun z _ => differentiableAt_id
      | succ n ih =>
        intro z hz
        rw [iterate_succ]
        exact (ih _ (Kf_maps hz)).comp z (Q₀.diff.differentiableAt (Q₀.isOpen.mem_nhds (Kf_subset hz)))
    have hG : ∀ z ∈ Kf (G s₀) (src s₀), DifferentiableAt ℂ (G s₀) z := fun z hz => Q₀.diff.differentiableAt (Q₀.isOpen.mem_nhds (Kf_subset hz))
    have h4 : HasDerivAt (G s₀)^[(𝕋).period i] 0 u := by
      rw [hp', iterate_succ, iterate_succ]
      have e1 : HasDerivAt (G s₀) (deriv (G s₀) u) u := (hG u hu).hasDerivAt
      have e2 : HasDerivAt (G s₀) 0 (G s₀ u) := by rw [hu0]; have := (hG 0 H.c₀.1).hasDerivAt; rwa [TnE.deriv_ql Q₀] at this
      have e3 := (hd p _ (Kf_maps (Kf_maps hu))).hasDerivAt
      have := (e3.comp _ e2).comp u e1
      rwa [mul_zero, zero_mul] at this
    have h5 : HasDerivAt (fun z : ℂ => a * (G s₀)^[(𝕋).period i] (z / a)) 0 (a * u) := by
      have e1 : HasDerivAt (fun z : ℂ => z / a) (1 / a) (a * u) := (hasDerivAt_id _).div_const a
      have e2 : HasDerivAt (G s₀)^[(𝕋).period i] 0 (a * u / a) := by rw [mul_div_cancel_left₀ _ ha]; exact h4
      have := (HasDerivAt.comp (h := fun z : ℂ => z / a) (a * u) e2 e1).const_mul a
      rwa [zero_mul, mul_zero] at this
    exact mul_ne_zero ha hu1 (ql_crit Q₁ (Kf_subset hv) (h3.deriv_eq.trans h5.deriv))
  -- points near it
  obtain ⟨ζ, z1, z2, z3⟩ : ∃ ζ ∈ Kf (G s₀) (src s₀), ζ ∉ K₁ ∧ a * ζ ∈ N := by
    by_contra! hcon
    obtain ⟨u, hu, hu1⟩ := Set.not_subset.1 hne
    have h1 := H.c₀.2.1.isPreconnected ((fun z => a * z) ⁻¹' N) K₁ᶜ (hN.preimage hmul) hKc.isOpen_compl (fun z hz => by
      by_cases h : z ∈ K₁
      · exact .inl (hKN h)
      · exact .inr h) ⟨0, H.c₀.1, by show a * 0 ∈ N; rw [mul_zero]; exact hKN H.c₁.1⟩ ⟨u, hu, hu1⟩
    obtain ⟨z, hz, hz1, hz2⟩ := h1
    exact hcon z hz hz2 hz1
  obtain ⟨v, v1, v2, m, v3⟩ := pre_dense hy₀ Q₀ H.c₀ ((hN.preimage hmul).inter hKc.isOpen_compl) ⟨z3, z2⟩ z1
  exact ⟨a * v, v1.1, v1.2, by rwa [mul_div_cancel_left₀ _ ha], m, by rwa [mul_div_cancel_left₀ _ ha]⟩

end MLC.Ar
