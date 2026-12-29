module

public import MLC.ArZF

@[expose] public section

/-! # Recurrence, and chains for histories

* `ball_stay`: one disk about `0` stays `n` steps, for all maps of the box with a class;
* `scale_top`: the factors `A` of the levels of a parameter of bounded type tend to infinity;
* **`recur`: the critical point is recurrent** for maps of a bounded type class;
* **`chains₁`: uniform chains to a zero, for the maps of a history.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {b N : ℕ} {B δ θ : ℝ}

theorem ball_stay (hδ : 0 < δ) (hθ : θ < 1) (n : ℕ) : ∃ ε > 0, ∀ (s : Co) (y : M), s ∈ Box B δ θ → Cls y (G s) (src s) → ball 0 ε ⊆ Stay (G s) (src s) n := by
  by_contra! hcon
  have hp : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose s y hs hc hne using fun k : ℕ => hcon _ (hp k)
  have hw : ∀ k : ℕ, ∃ w ∈ ball (0 : ℂ) (1 / ((k : ℝ) + 1)), w ∉ Stay (G (s k)) (src (s k)) n := fun k => not_subset.1 (hne k)
  choose w w1 w2 using hw
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨⟨s₀, y₀⟩, hp, φ, hφ, hl⟩ := ((show IsCompact (Box B δ θ) from box_compact hδ hθ).prod (isCompact_univ (X := M))).tendsto_subseq (x := fun k => (s k, y k)) fun k => ⟨hs k, mem_univ _⟩
  have l1 : Tendsto (fun k => s (φ k)) atTop (𝓝 s₀) := (continuous_fst.tendsto _).comp hl
  have l2 : Tendsto (fun k => y (φ k)) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hl
  have hc₀ : Cls y₀ (G s₀) (src s₀) := limclass TnE.lyu413 hδ hθ (fun k => hs _) hp.1 l1 l2 fun k => hc _
  have hw0 : Tendsto w atTop (𝓝 0) := squeeze_zero_norm (fun k => (mem_ball_zero_iff.1 (w1 k)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk⟩ := (orb_ev hδ (fun k => hs (φ k)) hp.1 l1 (hw0.comp hφ.tendsto_atTop) n fun j _ => hc₀.1 j).exists
  exact w2 _ hk

/-- **the factors of the levels tend to infinity** -/
theorem scale_top (hδ : 0 < δ) (hθ : θ < 1) {x : M} {l : ℕ → (𝕋).P} {S : ℕ → Co} {d : ℕ → M} (T : Tw b B δ θ x l S d) : Tendsto (fun L => ‖A ((𝕋).lvlPeriod l (L + 1)) x‖) atTop atTop := by
  obtain ⟨N, hN, -⟩ := lv_lim (B := B) b hδ hθ
  have W := hN _ _ _ _ T.lv
  have key : ∀ L n, 2 * N + 1 ≤ n → ∀ z ∈ Stay (G (S L)) (src (S L)) n, z * A ((𝕋).lvlPeriod l (0 + 1)) x / A ((𝕋).lvlPeriod l (L + 1)) x ∈ Stay (G (S 0)) (src (S 0)) (n + L) := fun L => by
    induction L with
    | zero => exact fun n _ z hz => by rw [mul_div_cancel_right₀ _ (T.ne 0)]; exact hz
    | succ L ih =>
      intro n hn z hz
      have h1 := W.up_time (n := n) (by omega) L hz
      have h2 := ih (n + 1) (by omega) _ fun k hk => h1 k (by
        have hq := Nat.mul_le_mul_right (n - N) ((𝕋).two_le_period (l (L + 1)))
        omega)
      rw [T.mul L]
      have e := T.ne L; have e' := T.lv.ne L
      rw [show z * A ((𝕋).lvlPeriod l (0 + 1)) x / (A ((𝕋).lvlPeriod l (L + 1)) x * ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x)) =
        z / ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x) * A ((𝕋).lvlPeriod l (0 + 1)) x / A ((𝕋).lvlPeriod l (L + 1)) x by field_simp]
      exact fun k hk => h2 k (by omega)
  obtain ⟨ε, hε, hball⟩ := ball_stay (B := B) hδ hθ (2 * N + 1)
  by_contra hcon
  obtain ⟨R, hR⟩ : ∃ R, ∃ᶠ L in atTop, ‖A ((𝕋).lvlPeriod l (L + 1)) x‖ < R := by
    rw [Filter.tendsto_atTop] at hcon; push Not at hcon
    obtain ⟨R, hR⟩ := hcon
    exact ⟨R, hR.mono fun _ h => h⟩
  have hR0 : 0 < R := by obtain ⟨L, hL⟩ := hR.exists; exact (norm_nonneg _).trans_lt hL
  have hA0 := norm_pos_iff.2 (T.ne 0)
  have hin : ball (0 : ℂ) (ε * ‖A ((𝕋).lvlPeriod l (0 + 1)) x‖ / R) ⊆ Kf (G (S 0)) (src (S 0)) := fun u hu n => by
    obtain ⟨L, hL, hLn⟩ := (hR.and_eventually (eventually_ge_atTop n)).exists
    have h1 : u * A ((𝕋).lvlPeriod l (L + 1)) x / A ((𝕋).lvlPeriod l (0 + 1)) x ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, lt_div_iff₀ hR0] at hu
      rw [mem_ball_zero_iff, norm_div, norm_mul, div_lt_iff₀ hA0]
      exact (mul_le_mul_of_nonneg_left hL.le (norm_nonneg _)).trans_lt hu
    have h2 := key L _ le_rfl _ (hball _ _ (T.lv.box L) (T.lv.cls L) h1)
    have e := T.ne L; have e' := T.ne 0
    rw [div_mul_cancel₀ _ e', mul_div_cancel_right₀ _ e] at h2
    exact h2 n (by omega)
  have h3 := interior_maximal hin isOpen_ball (mem_ball_self (by positivity))
  rw [kf_int ⟨_, W.itin 0, fun k => T.lv.per _⟩ (T.lv.cls 0)] at h3
  exact h3

/-- recurrence for the polynomials -/
lemma recur_f {y : M} (hy : Bty b y) {ε : ℝ} (hε : 0 < ε) : ∃ n, 1 ≤ n ∧ ‖(f (y : ℂ))^[n] 0‖ < ε := by
  obtain ⟨l, hl, hb⟩ := hy
  obtain ⟨B, δ, θ, hδ, hθ, h⟩ := exists_lv b
  obtain ⟨S, d, T⟩ := h y l hl hb
  have h1 : Tendsto (fun L => B / ‖A ((𝕋).lvlPeriod l (L + 1)) y‖) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (scale_top hδ hθ T)
  obtain ⟨L, hL⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  obtain ⟨t, t', ρ, v, H⟩ := T.lvm
  refine ⟨(𝕋).lvlPeriod l (L + 1), H.pos _, lt_of_le_of_lt ?_ hL⟩
  have h4 := T.iter' (L := L) (u := 0) 1 fun i _ => (T.lv.cls L).1 i
  rw [zero_div, iterate_one, mul_one] at h4
  rw [← h4, norm_div]
  exact div_le_div_of_nonneg_right (src_bdd hθ (T.lv.box L) ((T.lv.cls L).1 1)) (norm_nonneg _)

/-- the conjugacy to the polynomial near the filled set -/
lemma cnj_self (hθ : θ < 1) {s : Co} (hs : s ∈ Box B δ θ) {y : M} (hc : Cls y (G s) (src s)) : ∃ O D H, Kf (G s) (src s) ⊆ O ∧ Cnj (G s) O D ∅ y H := by
  have hQ := ql_G hθ hs
  obtain ⟨-, O, D, -, H, -, -, hKO, -, C, -⟩ := conj_lim (fun _ : ℕ => hQ) (fun _ => hc) hQ hc.1 tendsto_const_nhds fun K hK _ =>
    ⟨.of_forall fun _ => hK, Metric.tendstoUniformlyOn_iff.2 fun η hη => .of_forall fun _ z _ => by rw [dist_self]; exact hη⟩
  exact ⟨O, D, H, hKO, C⟩

/-- the critical point is not periodic -/
lemma orb_ne (hθ : θ < 1) {s : Co} (hs : s ∈ Box B δ θ) {y : M} (hy : Bty b y) (hc : Cls y (G s) (src s)) {n : ℕ} (hn : 0 < n) : (G s)^[n] 0 ≠ 0 := fun h => by
  obtain ⟨O, D, H, hKO, C⟩ := cnj_self hθ hs hc
  obtain ⟨l, hl, hb⟩ := hy
  obtain ⟨t, t', ρ, v, T, -⟩ := Mx.lvm_run hl hb
  have e := push_iter C.dyn n fun i _ => hKO (kf_iter hc.1 i)
  rw [h, C.zero] at e
  exact aper T 0 hn e.symm

/-- **recurrence** -/
theorem recur (hθ : θ < 1) {s : Co} (hs : s ∈ Box B δ θ) {y : M} (hy : Bty b y) (hc : Cls y (G s) (src s)) {ε : ℝ} (hε : 0 < ε) : ∃ n, 1 ≤ n ∧ ‖(G s)^[n] 0‖ < ε := by
  have hQ := ql_G hθ hs
  obtain ⟨O, D, H, hKO, C⟩ := cnj_self hθ hs hc
  by_contra! hcon
  choose n hn1 hn using fun j : ℕ => recur_f hy (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz, φ, hφ, hl⟩ := hQ.isCompact_Kf.tendsto_subseq (x := fun j => (G s)^[n j] 0) fun j => kf_iter hc.1 _
  have e : ∀ j, H ((G s)^[n j] 0) = (f (y : ℂ))^[n j] 0 := fun j => by rw [push_iter C.dyn _ fun i _ => hKO (kf_iter hc.1 i), C.zero]
  have h1 : Tendsto (fun j => H ((G s)^[n (φ j)] 0)) atTop (𝓝 (H z)) := ((C.cont.continuousAt (C.isOpen.mem_nhds (C.sub (hKO hz)))).tendsto).comp hl
  have h2 : Tendsto (fun j => H ((G s)^[n (φ j)] 0)) atTop (𝓝 0) := by
    refine (squeeze_zero_norm (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun j => H ((G s)^[n j] 0)) atTop (𝓝 0)).comp hφ.tendsto_atTop
    rw [e]; exact (hn j).le
  have h3 : H z = H 0 := (tendsto_nhds_unique h1 h2).trans C.zero.symm
  have h4 : z = 0 := C.inj (C.sub (hKO hz)) (C.sub (hKO hc.1)) h3
  have h5 := ge_of_tendsto' hl.norm fun j => hcon _ (hn1 (φ j))
  rw [h4, norm_zero] at h5; linarith

/-! ## Chains -/

lemma rad_le {c : ℂ} {r B : ℝ} (h : ball c r ⊆ closedBall 0 B) (hr : 0 < r) : r ≤ 2 * B := by
  have h1 := Metric.diam_mono h Metric.isBounded_closedBall
  rw [Metric.diam_ball_eq c hr.le] at h1
  have h2 : 0 ≤ B := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 (h (mem_ball_self hr)))
  have h3 := Metric.diam_closedBall (x := (0 : ℂ)) h2
  linarith

theorem chains₁ (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) (q n₂ : ℕ) : ∃ J : ℕ, ∀ (s : ℕ → Co) (a : ℕ → ℂ) (y : ℕ → M) (ι : ℕ → (𝕋).P) (x : ℕ → M) (l : ℕ → ℕ → (𝕋).P) (S : ℕ → ℕ → Co) (d : ℕ → ℕ → M) (n : ℕ → ℕ),
    Hi b B δ θ N s a y ι → Lm b B δ θ s a x l S d n → ∀ m : ℕ, ∀ z ∈ Stay (G (s m)) (src (s m)) (q + 4), z ∉ Stay (G (s m)) (src (s m)) n₂ →
      ∃ r ζ, Cha (G (s m)) (Stay (G (s m)) (src (s m)) q) J z r ζ := by
  obtain ⟨J, hJ⟩ := chains₀ (B := B) b hδ hθ (q + 1) (n₂ + 1)
  refine ⟨J, fun s a y ι x l S d n H Λ m z hz hz' => ?_⟩
  have hbox : ∀ k, S k (n k - m) ∈ Box B δ θ := fun k => (Λ.tw k).lv.box _
  have hS := Λ.lim m
  have hs := H.box m
  -- the chains at the finite stages
  have hzK : z ∉ Kf (G (s m)) (src (s m)) := fun h => hz' fun k _ => h k
  obtain ⟨e, he⟩ := exists_ext hzK
  have hen : e ≤ n₂ := by
    by_contra! hcon
    exact hz' fun k hk => he.1 k (by omega)
  have hev : ∀ᶠ k in atTop, ∃ r ζ, Cha (G (S k (n k - m))) (Stay (G (S k (n k - m))) (src (S k (n k - m))) (q + 1)) J z r ζ := by
    filter_upwards [exit_ev hδ hθ hbox hs hS (tendsto_const_nhds (x := z)) he, orb_ev hδ hbox hs hS (tendsto_const_nhds (x := z)) (q + 4) hz] with k k1 k2
    refine hJ _ _ _ _ (Λ.tw k).lv (n k - m) z k2 fun h => ?_
    rcases k1 with k1 | k1
    · exact k1.2 (h _ (by omega))
    · exact k1.2 (h _ (by omega))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  choose r ζ hC using fun k => hk₀ (k + k₀) (Nat.le_add_left _ _)
  have hB : ∀ k, ∀ i ≤ J, ball (ζ k i) (r k) ⊆ closedBall 0 B := fun k i hi w hw => mem_closedBall_zero_iff.2 (src_bdd hθ (hbox _) ((hC k).sub i hi hw 0 (Nat.zero_le _)))
  have hrB : ∀ k, r k ∈ Icc (0 : ℝ) (2 * B) := fun k => ⟨(hC k).pos.le, rad_le (hB k 0 (Nat.zero_le _)) (hC k).pos⟩
  obtain ⟨⟨r₀, ζ₀⟩, -, φ, hφ, hl⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * B)).prod (isCompact_univ_pi fun _ : ℕ => isCompact_closedBall (0 : ℂ) B)).tendsto_subseq
    (x := fun k => (r k, fun i => ζ k (min i J))) fun k => ⟨hrB k, fun i _ => hB k _ (min_le_right _ _) (mem_ball_self (hC k).pos)⟩
  have l1 : Tendsto (fun k => r (φ k)) atTop (𝓝 r₀) := (continuous_fst.tendsto _).comp hl
  have l2 : ∀ i ≤ J, Tendsto (fun k => ζ (φ k) i) atTop (𝓝 (ζ₀ i)) := fun i hi => by
    have := (((continuous_apply i).comp continuous_snd).tendsto _).comp hl
    refine this.congr fun k => ?_
    simp [min_eq_left hi]
  have hψ : Tendsto (fun k => φ k + k₀) atTop atTop := (tendsto_add_atTop_nat k₀).comp hφ.tendsto_atTop
  have hS' := hS.comp hψ
  have hin : ∀ i ≤ J, ∀ w ∈ ball (ζ₀ i) r₀, ∀ᶠ k in atTop, w ∈ ball (ζ (φ k) i) (r (φ k)) := fun i hi w hw => by
    have h1 : Tendsto (fun k => dist w (ζ (φ k) i)) atTop (𝓝 (dist w (ζ₀ i))) := tendsto_const_nhds.dist (l2 i hi)
    exact h1.eventually_lt l1 hw
  have hlow : 1 / ((J : ℝ) + 1) ≤ r₀ := ge_of_tendsto' l1 fun k => (hC _).low
  have hr₀ : 0 < r₀ := lt_of_lt_of_le (by positivity) hlow
  have hsub : ∀ i ≤ J, ball (ζ₀ i) r₀ ⊆ Stay (G (s m)) (src (s m)) q := fun i hi w hw =>
    orb_bwd hδ hθ (fun k => hbox (φ k + k₀)) hs hS' (tendsto_const_nhds (x := w)) q ((hin i hi w hw).mono fun k hk => (hC (φ k)).sub i hi hk)
  refine ⟨r₀, ζ₀, hlow, ?_, ?_, hsub, fun i hi j hj => ?_, fun i hi => ?_⟩
  · exact tendsto_nhds_unique (l2 0 (Nat.zero_le _)) (tendsto_const_nhds.congr fun k => ((hC (φ k)).start).symm)
  · have h1 := g_lim hδ hs (box_nw (fun k => hbox (φ k + k₀)) hS') (l2 J le_rfl) (hsub J le_rfl (mem_ball_self hr₀) 0 (Nat.zero_le _))
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ((hC (φ k)).zero).symm)
  · have h1 := orb_fwd hδ (fun k => hbox (φ k + k₀)) hs hS' tendsto_const_nhds (H.cls m).1 j
    have h2 : Tendsto (fun k => dist ((G (S (φ k + k₀) (n (φ k + k₀) - m)))^[j] 0) (ζ (φ k) i)) atTop (𝓝 (dist ((G (s m))^[j] 0) (ζ₀ i))) := h1.dist (l2 i hi)
    obtain ⟨k, hk⟩ := (h2.eventually_lt l1 hj).exists
    exact (hC (φ k)).avoid i hi j hk
  · exact le_of_tendsto_of_tendsto' ((l2 (i + 1) hi).sub (l2 i hi.le)).norm (l1.div_const 4) fun k => (hC (φ k)).step i hi

end MLC.Ar
