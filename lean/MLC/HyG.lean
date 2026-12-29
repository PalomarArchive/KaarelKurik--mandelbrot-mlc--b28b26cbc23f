module

public import MLC.HyF

@[expose] public section

/-! # Shadowing: an orbit near the embedded shift follows one orbit of it -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

lemma Seqz.sft_iter {b : ℕ} (n : ℕ) (ω : Seqz b) (j : ℕ) : (Seqz.sft n)^[j] ω = Seqz.sft (n * j : ℕ) ω := by
  induction j with
  | zero => exact Subtype.ext (funext fun i => by simp [Seqz.sft_apply])
  | succ j ih =>
    rw [iterate_succ_apply', ih]
    exact Subtype.ext (funext fun i => by simp only [Seqz.sft_apply]; congr 1; push_cast; ring)

section
variable {b : ℕ}

/-- **uniform continuity in terms of the windows** -/
lemma Seqz.unif {E : Type*} [MetricSpace E] {h : Seqz b → E} (hc : Continuous h) {ε : ℝ} (hε : 0 < ε) : ∃ m, ∀ ω ω' : Seqz b, Ws ω.1 m ω'.1 → dist (h ω) (h ω') < ε := by
  have h1 : ∀ ω : Seqz b, ∃ m, ∀ ω' : Seqz b, Ws ω.1 m ω'.1 → dist (h ω') (h ω) < ε / 2 := fun ω => by
    obtain ⟨m, hm⟩ := ws_ev ω.2 (P := fun _ ω' => ∀ hb : Bd b ω', dist (h ⟨ω', hb⟩) (h ω) < ε / 2) fun ω' a1 a2 => by
      set v : ℕ → Seqz b := fun k => ⟨ω' k, a1 k⟩ with hv
      have ht : Tendsto v atTop (𝓝 ω) := by
        letI : TopologicalSpace (𝕋).P := ⊥
        haveI : DiscreteTopology (𝕋).P := ⟨rfl⟩
        have hi : IsInducing (Subtype.val : Seqz b → ℤ → (𝕋).P) := ⟨rfl⟩
        refine hi.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun i => ?_)
        rw [nhds_discrete, tendsto_pure]
        exact a2 i
      obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 ((hc.tendsto ω).comp ht) _ (half_pos hε)).exists
      exact ⟨k, fun _ => hk⟩
    exact ⟨m, fun ω' h' => hm ω'.1 ω'.2 h' ω'.2⟩
  choose m hm using h1
  set m' : {ω // Bd b ω} → ℕ := fun ω => m ⟨ω.1, ω.2⟩ with hm'
  obtain ⟨Ω, hΩ⟩ := cover m'
  refine ⟨Ω.sup m', fun ω ω' hw => ?_⟩
  obtain ⟨ω₁, h2, h3⟩ := hΩ ω.1 ω.2
  set ω₀ : Seqz b := ⟨ω₁.1, ω₁.2⟩ with hω₀
  have a1 := hm ω₀ ω h3
  have a2 := hm ω₀ ω' fun i hi => ((hw.mono (Finset.le_sup h2)) i hi).trans (h3 i hi)
  linarith [dist_triangle_right (h ω) (h ω') (h ω₀)]

/-- **sequences that fit together are the shifts of one sequence** -/
lemma Seqz.glue {n m : ℕ} (hn : 0 < n) {w : ℕ → Seqz b} (hw : ∀ j, Ws (Seqz.sft n (w j)).1 m (w (j + 1)).1) : ∃ ω : Seqz b, ∀ j, Ws ((Seqz.sft n)^[j] ω).1 m (w j).1 := by
  set J : ℤ → ℕ := fun i => (i / n).toNat with hJ
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have step : ∀ (j : ℕ) (i : ℤ), |i - n * (j + 1 : ℕ)| ≤ m → (w (j + 1)).1 (i - n * (j + 1 : ℕ)) = (w j).1 (i - n * j) := fun j i hi => by
    rw [hw j _ hi, Seqz.sft_apply]
    congr 1; push_cast; ring
  have steps : ∀ (i : ℤ) (j t : ℕ), (∀ l : ℕ, j < l → l ≤ j + t → |i - n * l| ≤ m) → (w (j + t)).1 (i - n * (j + t : ℕ)) = (w j).1 (i - n * j) := fun i j t => by
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro h
      exact (step (j + t) i (h _ (by omega) le_rfl)).trans (ih fun l h1 h2 => h l h1 (by omega))
  set ω₀ : Seqz b := ⟨fun i => (w (J i)).1 (i - n * J i), fun i => (w (J i)).2 _⟩ with hω₀
  refine ⟨ω₀, fun j i hi => ?_⟩
  have h0 : ((Seqz.sft n)^[j] ω₀).1 i = ω₀.1 (i + (n * j : ℕ)) := by rw [Seqz.sft_iter, Seqz.sft_apply]
  refine Eq.trans ?_ h0.symm
  set p : ℤ := i + (n * j : ℕ) with hp
  have hi' : i = p - n * j := by rw [hp]; push_cast; ring
  show (w j).1 i = (w (J p)).1 (p - n * J p)
  rw [hi']
  rw [hi', abs_le] at hi
  have d1 : n * (p / n) ≤ p := Int.mul_ediv_self_le hn'.ne'
  have d2 : p < n * (p / n + 1) := by rw [mul_comm]; exact Int.lt_ediv_add_one_mul_self p hn'
  have d3 : p / n ≤ (J p : ℤ) := Int.self_le_toNat _
  rcases le_or_gt j (J p) with hle | hlt
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
    refine (ht ▸ steps p j t fun l h1 h2 => ?_ : (w (J p)).1 (p - n * (J p : ℕ)) = _).symm
    have hl : (l : ℤ) ≤ p / n := by
      have h3 : 0 < J p := by omega
      have h4 : (J p : ℤ) = p / n := Int.toNat_of_nonneg (by by_contra hneg; rw [hJ] at h3; simp only at h3; omega)
      rw [← h4]; exact_mod_cast ht ▸ h2
    have a1 : (n : ℤ) * l ≤ p := (mul_le_mul_of_nonneg_left hl hn'.le).trans d1
    have a2 : (n : ℤ) * j ≤ n * l := mul_le_mul_of_nonneg_left (by exact_mod_cast h1.le) hn'.le
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hlt.le
    conv_lhs => rw [ht]
    refine steps p (J p) t fun l h1 h2 => ?_
    have hl : p / n + 1 ≤ (l : ℤ) := by have : ((J p : ℕ) : ℤ) < l := by exact_mod_cast h1
                                        linarith
    have a1 : p < (n : ℤ) * l := d2.trans_le (mul_le_mul_of_nonneg_left hl hn'.le)
    have a2 : (n : ℤ) * l ≤ n * j := mul_le_mul_of_nonneg_left (by exact_mod_cast ht ▸ h2) hn'.le
    rw [abs_le]; constructor <;> linarith

/-- **shadowing**: an orbit that stays near the embedded shift follows one orbit of it -/
theorem Seqz.shadow {E : Type*} [MetricSpace E] {h : Seqz b → E} (hc : Continuous h) (hi : Injective h) {f : E → E} {n : ℕ} (hn : 0 < n) (hf : ∀ ω, f (h ω) = h (Seqz.sft n ω))
    {ε₁ L : ℝ} (h1 : 0 < ε₁) (hL : 1 ≤ L) (hLip : ∀ ω, ∀ g ∈ ball (h ω) ε₁, dist (f g) (f (h ω)) ≤ L * dist g (h ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ g, (∀ j : ℕ, ∃ ω, f^[j] g ∈ ball (h ω) η) → ∃ ω, ∀ j : ℕ, f^[j] g ∈ ball (h ((Seqz.sft n)^[j] ω)) ε := by
  obtain ⟨m, hm⟩ := Seqz.unif hc (half_pos hε)
  obtain ⟨s, hs, hs'⟩ := Seqz.sep hc hi m
  have hL0 : 0 < L := by linarith
  set η := min (min ε₁ (ε / 2)) (s / (L + 1)) with hη
  refine ⟨η, lt_min (lt_min h1 (half_pos hε)) (by positivity), fun g hg => ?_⟩
  choose w hw using hg
  obtain ⟨ω, hω⟩ := Seqz.glue (m := m) hn (w := w) fun j => hs' _ _ (by
    have a1 := hLip (w j) _ (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) (hw j))
    have a2 := mem_ball.1 (hw (j + 1))
    rw [hf, ← iterate_succ_apply' f] at a1
    have a3 : L * dist (f^[j] g) (h (w j)) ≤ L * η := by gcongr; exact (mem_ball.1 (hw j)).le
    have a4 : (L + 1) * η ≤ s := by
      calc (L + 1) * η ≤ (L + 1) * (s / (L + 1)) := by gcongr; exact min_le_right _ _
        _ = s := mul_div_cancel₀ _ (by positivity)
    linarith [dist_triangle_left (h (Seqz.sft n (w j))) (h (w (j + 1))) (f^[j + 1] g)])
  refine ⟨ω, fun j => mem_ball.2 ?_⟩
  have a1 := hm _ _ (hω j)
  have a2 := (mem_ball.1 (hw j)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  rw [dist_comm] at a1
  linarith [dist_triangle (f^[j] g) (h (w j)) (h ((Seqz.sft n)^[j] ω))]

end

end MLC.Ar
