module

public import MLC.ArZC

@[expose] public section

/-! # Exits in a limit of levels

* `Lm`: the history `s`, `a` is the limit of the levels `n k, n k - 1, …` of parameters of type `≤ b`;
* `exit_ev`: the exit time of a limit is that of the approximants, up to one step;
* **`exits`: the exponential estimate for a history.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {b N : ℕ} {B δ θ : ℝ}

/-- limits of the levels upward -/
structure Lm (b : ℕ) (B δ θ : ℝ) (s : ℕ → Co) (a : ℕ → ℂ) (x : ℕ → M) (l : ℕ → ℕ → (𝕋).P) (S : ℕ → ℕ → Co) (d : ℕ → ℕ → M) (n : ℕ → ℕ) : Prop where
  tw : ∀ k, Tw b B δ θ (x k) (l k) (S k) (d k)
  top : Tendsto n atTop atTop
  lim : ∀ m, Tendsto (fun k => S k (n k - m)) atTop (𝓝 (s m))
  lima : ∀ m, Tendsto (fun k => ar ((𝕋).period (l k (n k - m))) (Ret ((𝕋).lvlPeriod (l k) (n k - m)) (x k))) atTop (𝓝 (a m))

section
variable {S : ℕ → Co} {s : Co}

lemma orb_tend (hδ : 0 < δ) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (e : ℕ) (hw : ∀ i < e, (G s)^[i] w ∈ src s) :
    ∀ i ≤ e, Tendsto (fun k => (G (S k))^[i] (v k)) atTop (𝓝 ((G s)^[i] w)) := fun i => by
  induction i with
  | zero => exact fun _ => hv
  | succ i ih =>
    intro hi
    have h1 := g_lim hδ hs (box_nw hS hl) (ih (by omega)) (hw i (by omega))
    rw [iterate_succ_apply']
    exact h1.congr fun k => (iterate_succ_apply' _ _ _).symm

lemma orb_in (hδ : 0 < δ) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (e : ℕ) (hw : ∀ i < e, (G s)^[i] w ∈ src s) :
    ∀ᶠ k in atTop, ∀ i < e, (G (S k))^[i] (v k) ∈ src (S k) := by
  have h1 : ∀ i ∈ Finset.range e, ∀ᶠ k in atTop, (G (S k))^[i] (v k) ∈ src (S k) := fun i hi =>
    src_ev hδ hS hs hl (orb_tend hδ hS hs hl hv e hw i (Finset.mem_range.1 hi).le) (hw i (Finset.mem_range.1 hi))
  filter_upwards [(Filter.eventually_all_finset _).2 h1] with k hk i hi using hk i (Finset.mem_range.2 hi)

/-- **exit times of limits** -/
theorem exit_ev (hδ : 0 < δ) (hθ : θ < 1) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) {e : ℕ} (hw : Ext (G s) (src s) w e) :
    ∀ᶠ k in atTop, Ext (G (S k)) (src (S k)) (v k) e ∨ Ext (G (S k)) (src (S k)) (v k) (e + 1) := by
  have h1 := orb_in hδ hS hs hl hv e hw.1
  have h2 : ∀ᶠ k in atTop, ¬ ((G (S k))^[e] (v k) ∈ src (S k) ∧ (G (S k))^[e + 1] (v k) ∈ src (S k)) := by
    by_contra hcon
    obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    refine hw.2 (src_lim hθ (fun k => hS (φ k)) hs (hl.comp hφ.tendsto_atTop) ((orb_tend hδ hS hs hl hv e hw.1 e le_rfl).comp hφ.tendsto_atTop) (.of_forall fun k => ?_))
    have h4 := not_not.1 (h3 k)
    rw [iterate_succ_apply'] at h4
    exact h4
  filter_upwards [h1, h2] with k k1 k2
  by_cases h : (G (S k))^[e] (v k) ∈ src (S k)
  · refine .inr ⟨fun i hi => ?_, fun h' => k2 ⟨h, h'⟩⟩
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h3 | rfl
    exacts [k1 i h3, h]
  · exact .inl ⟨k1, h⟩

lemma deriv_tend (hδ : 0 < δ) (hθ : θ < 1) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (t : ℕ) (hw : ∀ i < t, (G s)^[i] w ∈ src s) :
    Tendsto (fun k => deriv (G (S k))^[t] (v k)) atTop (𝓝 (deriv (G s)^[t] w)) := by
  have hU : ∀ {s : Co}, s ∈ Box B δ θ → IsOpen (src s) := fun hs => (ql_G hθ hs).isOpen
  rw [(deriv_iter_on (hU hs) (G_diff hs) t hw).deriv]
  refine (tendsto_finsetProd (Finset.range t) (f := fun i k => deriv (G (S k)) ((G (S k))^[i] (v k))) fun i hi =>
    box_deriv hδ hS hs hl (orb_tend hδ hS hs hl hv t hw i (Finset.mem_range.1 hi).le) (hw i (Finset.mem_range.1 hi))).congr' ?_
  filter_upwards [orb_in hδ hS hs hl hv t hw] with k hk
  exact (deriv_iter_on (hU (hS k)) (G_diff (hS k)) t hk).deriv.symm

end

lemma Ext.uniq {e₁ e₂ : ℕ} {g : ℂ → ℂ} {U : Set ℂ} {z : ℂ} (h1 : Ext g U z e₁) (h2 : Ext g U z e₂) : e₁ = e₂ := by
  rcases lt_trichotomy e₁ e₂ with h | h | h
  exacts [absurd (h2.1 _ h) h1.2, h, absurd (h1.1 _ h) h2.2]

lemma deriv_cj {A : ℂ} (hA : A ≠ 0) {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z : ℂ) : deriv (fun z => A * F (z / A)) z = deriv F (z / A) := by
  have h := ((hF (z / A)).hasDerivAt.comp z ((hasDerivAt_id z).div_const A)).const_mul A
  refine h.deriv.trans ?_
  field_simp

/-- derivatives in the plane of `f_x` -/
lemma Tw.deriv_iter {x : M} {l : ℕ → (𝕋).P} {S : ℕ → Co} {d : ℕ → M} (T : Tw b B δ θ x l S d) (hθ : θ < 1) {L : ℕ} {u : ℂ} (j : ℕ) (hu : ∀ k < j, (G (S L))^[k] u ∈ src (S L)) :
    deriv (G (S L))^[j] u = deriv (f (x : ℂ))^[(𝕋).lvlPeriod l (L + 1) * j] (u / A ((𝕋).lvlPeriod l (L + 1)) x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hU : IsOpen (src (S L)) := (ql_G hθ (T.lv.box L)).isOpen
    have h1 := hu j j.lt_succ_self
    have e1 : (G (S L))^[j + 1] = G (S L) ∘ (G (S L))^[j] := iterate_succ' _ _
    have d1 : DifferentiableAt ℂ (G (S L)) ((G (S L))^[j] u) := (G_diff (T.lv.box L)).differentiableAt (hU.mem_nhds h1)
    have d2 := (deriv_iter_on hU (G_diff (T.lv.box L)) j fun k hk => hu k (hk.trans j.lt_succ_self)).differentiableAt
    rw [e1, deriv_comp _ d1 d2, ih fun k hk => hu k (hk.trans j.lt_succ_self), Nat.mul_succ, Nat.add_comm ((𝕋).lvlPeriod l (L + 1) * j), deriv_iter_add, ← T.iter' j fun k hk => hu k (hk.trans j.lt_succ_self)]
    congr 1
    have h2 : G (S L) =ᶠ[𝓝 ((G (S L))^[j] u)] Ret ((𝕋).lvlPeriod l (L + 1)) x := by filter_upwards [hU.mem_nhds h1] with z hz using T.lv.eq L hz
    rw [h2.deriv_eq]
    have hA := T.ne L
    have h3 : Ret ((𝕋).lvlPeriod l (L + 1)) x = fun z => A ((𝕋).lvlPeriod l (L + 1)) x * (f (x : ℂ))^[(𝕋).lvlPeriod l (L + 1)] (z / A ((𝕋).lvlPeriod l (L + 1)) x) := funext fun z => Ret_apply _ _ _
    rw [h3]; exact deriv_cj hA (fun z => Pseudo.f_iter_diff _ _ z) _

/-- **the exponential estimate for a history** -/
theorem exits (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) (n₀ : ℕ) : ∃ (n₂ : ℕ) (τ : ℝ), n₀ ≤ n₂ ∧ 0 < τ ∧ τ < 1 ∧ ∀ (s : ℕ → Co) (a : ℕ → ℂ) (y : ℕ → M) (ι : ℕ → (𝕋).P) (x : ℕ → M) (l : ℕ → ℕ → (𝕋).P) (S : ℕ → ℕ → Co) (d : ℕ → ℕ → M) (n : ℕ → ℕ),
    Hi b B δ θ N s a y ι → Lm b B δ θ s a x l S d n → ∀ (m : ℕ), ∀ z ∈ Stay (G (s m)) (src (s m)) n₂, (∀ j, z / scl a m j ∉ Kf (G (s (m + j))) (src (s (m + j)))) →
      ∃ C : ℝ, 0 < C ∧ ∀ j, ∃ t, (∀ i < t, (G (s (m + j)))^[i] (z / scl a m j) ∈ src (s (m + j))) ∧ (G (s (m + j)))^[t] (z / scl a m j) ∈ Stay (G (s (m + j))) (src (s (m + j))) n₀ ∧
        (G (s (m + j)))^[t] (z / scl a m j) ∉ Stay (G (s (m + j))) (src (s (m + j))) n₂ ∧ ‖scl a m j‖ ≤ C * τ ^ j * ‖deriv (G (s (m + j)))^[t] (z / scl a m j)‖ := by
  obtain ⟨n₂, κ, τ, hn, hκ, hτ, hτ1, HE⟩ := exit_exp (B := B) b hδ hθ (n₀ + 1)
  refine ⟨n₂ + 1, τ, by omega, hτ, hτ1, fun s a y ι x l S d n H Λ m z hz hzK => ?_⟩
  have hg0 : G (s m) 0 ≠ 0 := g0_ne hθ (H.box m) (H.bty m) (H.cls m)
  set K := 2 * ‖z‖ / ‖G (s m) 0‖ with hK
  obtain ⟨C, hC, hom⟩ := omit_two K
  have hB : 0 < B := (norm_pos_iff.2 hg0).trans_le (src_bdd hθ (H.box m) ((H.cls m).1 1))
  refine ⟨C * B / κ, by positivity, fun j => ?_⟩
  -- the scales
  have hsc : ∀ i, Tendsto (fun k => A ((𝕋).lvlPeriod (l k) (n k - m + 1)) (x k) / A ((𝕋).lvlPeriod (l k) (n k - m - i + 1)) (x k)) atTop (𝓝 (scl a m i)) := fun i => by
    induction i with
    | zero => exact tendsto_const_nhds.congr fun k => by rw [Nat.sub_zero, div_self ((Λ.tw k).ne _)]; simp [scl]
    | succ i ih =>
      rw [scl_succ]
      refine (ih.mul (Λ.lima (m + i))).congr' ?_
      filter_upwards [Λ.top.eventually_gt_atTop (m + i)] with k hk
      obtain ⟨L, hL⟩ : ∃ L, n k - (m + i) = L + 1 := ⟨n k - (m + i) - 1, by omega⟩
      rw [show n k - m - i = L + 1 by omega, show n k - m - (i + 1) = L by omega, hL, (Λ.tw k).mul L]
      have h1 := (Λ.tw k).ne L; have h2 := (Λ.tw k).lv.ne L
      field_simp
  have hv : ∀ i, Tendsto (fun k => z / A ((𝕋).lvlPeriod (l k) (n k - m + 1)) (x k) * A ((𝕋).lvlPeriod (l k) (n k - m - i + 1)) (x k)) atTop (𝓝 (z / scl a m i)) := fun i =>
    (tendsto_const_nhds.div (hsc i) (H.scl_ne m i)).congr fun k => by have h1 := (Λ.tw k).ne (n k - m); have h2 := (Λ.tw k).ne (n k - m - i); rw [Pi.div_apply]; field_simp
  have hS : ∀ i, Tendsto (fun k => S k (n k - m - i)) atTop (𝓝 (s (m + i))) := fun i => (Λ.lim (m + i)).congr fun k => by rw [Nat.sub_sub]
  have hbox : ∀ i k, S k (n k - m - i) ∈ Box B δ θ := fun i k => (Λ.tw k).lv.box _
  choose e he using fun i => exists_ext (hzK i)
  have hev := fun i => exit_ev hδ hθ (hbox i) (H.box (m + i)) (hS i) (hv i) (he i)
  have hall : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (j + 1), ∃ e', Ext (G (S k (n k - m - i))) (src (S k (n k - m - i))) (z / A ((𝕋).lvlPeriod (l k) (n k - m + 1)) (x k) * A ((𝕋).lvlPeriod (l k) (n k - m - i + 1)) (x k)) e' :=
    (Filter.eventually_all_finset _).2 fun i _ => (hev i).mono fun k hk => hk.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have hst : ∀ᶠ k in atTop, z ∈ Stay (G (S k (n k - m))) (src (S k (n k - m))) n₂ := by
    have := orb_in hδ (hbox 0) (H.box m) (hS 0) (tendsto_const_nhds (x := z)) (n₂ + 1) fun i hi => hz i hi.le
    exact this.mono fun k hk i hi => hk i (Nat.lt_succ_of_le hi)
  have hG0 : ∀ᶠ k in atTop, ‖G (s m) 0‖ / 2 < ‖G (S k (n k - m)) 0‖ := by
    have h1 := g_lim hδ (H.box m) (box_nw (hbox 0) (hS 0)) (tendsto_const_nhds (x := (0 : ℂ))) ((H.cls m).1 0)
    exact h1.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hg0)))
  -- the estimate at the finite stages
  have main : ∀ᶠ k in atTop, ∃ e', (e' = e j ∨ e' = e j + 1) ∧ n₂ < e' ∧ (∀ i < e', (G (S k (n k - m - j)))^[i] (z / A ((𝕋).lvlPeriod (l k) (n k - m + 1)) (x k) * A ((𝕋).lvlPeriod (l k) (n k - m - j + 1)) (x k)) ∈ src (S k (n k - m - j))) ∧
      ‖A ((𝕋).lvlPeriod (l k) (n k - m + 1)) (x k) / A ((𝕋).lvlPeriod (l k) (n k - m - j + 1)) (x k)‖ ≤ C * B / κ * τ ^ j * ‖deriv (G (S k (n k - m - j)))^[e' - n₂ - 1] (z / A ((𝕋).lvlPeriod (l k) (n k - m + 1)) (x k) * A ((𝕋).lvlPeriod (l k) (n k - m - j + 1)) (x k))‖ := by
    filter_upwards [hall, hst, hG0, hev j, Λ.top.eventually_ge_atTop (m + j)] with k k1 k2 k3 k4 k5
    have T := Λ.tw k
    set L₀ := n k - m with hL₀
    set P := z / A ((𝕋).lvlPeriod (l k) (L₀ + 1)) (x k) with hP
    have hA := T.ne L₀
    have hPA : P * A ((𝕋).lvlPeriod (l k) (L₀ + 1)) (x k) = z := div_mul_cancel₀ _ hA
    have hex : ∀ L, L₀ - j ≤ L → L ≤ L₀ → ∃ e', Ext (G (S k L)) (src (S k L)) (P * A ((𝕋).lvlPeriod (l k) (L + 1)) (x k)) e' := fun L h1 h2 => by
      have := k1 (L₀ - L) (Finset.mem_range.2 (by omega))
      rwa [Nat.sub_sub_self h2] at this
    choose! e' he' using hex
    obtain ⟨c1, -, ψ, c2, c3, c4, c5⟩ := HE (x k) (l k) (S k) (d k) T L₀ j P e' (by omega) (by rw [hPA]; exact k2) he'
    have h3 := he' (L₀ - j) le_rfl (Nat.sub_le _ _)
    refine ⟨e' (L₀ - j), k4.imp h3.uniq h3.uniq, c1, h3.1, ?_⟩
    -- the disk omits `0` and the critical value
    set a₀ := G (S k L₀) 0 / A ((𝕋).lvlPeriod (l k) (L₀ + 1)) (x k) with ha₀
    have h0K := (T.lv.cls L₀).1
    have b1 : a₀ ∈ PBw.Lit (x k) ((𝕋).lvlPeriod (l k) (L₀ + 2)) := by
      have h4 := T.iter' (L := L₀) (u := 0) 1 fun i _ => h0K i
      rw [zero_div, iterate_one] at h4
      rw [ha₀, h4]; exact T.lit_mem (by omega) _ (T.zero_kn _)
    have b2 : a₀ ≠ 0 := div_ne_zero (norm_pos_iff.1 (lt_trans (by positivity) k3)) hA
    have b3 : ‖ψ 0‖ ≤ K * ‖a₀‖ := by
      rw [c4, hP, ha₀, norm_div, norm_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      have h5 := norm_pos_iff.2 hg0
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ h5]
      nlinarith [norm_nonneg z]
    have b4 := hom ψ a₀ b2 c2 (fun u hu => ⟨fun h => c3 hu (h ▸ (T.lit_facts (K := L₀ + 2) (by omega)).2.2.2), fun h => c3 hu (h ▸ b1)⟩) b3
    have b5 : ‖a₀‖ ≤ B / ‖A ((𝕋).lvlPeriod (l k) (L₀ + 1)) (x k)‖ := by
      rw [ha₀, norm_div]; exact div_le_div_of_nonneg_right (src_bdd hθ (T.lv.box _) (h0K 1)) (norm_nonneg _)
    rw [T.deriv_iter hθ _ fun i hi => h3.1 i (by omega), mul_div_cancel_right₀ _ (T.ne _), norm_div]
    set D := ‖deriv (f (x k : ℂ))^[(𝕋).lvlPeriod (l k) (L₀ - j + 1) * (e' (L₀ - j) - n₂ - 1)] P‖
    have q1 := norm_pos_iff.2 hA; have q2 := norm_pos_iff.2 (T.ne (L₀ - j))
    have b6 : κ / ‖A ((𝕋).lvlPeriod (l k) (L₀ - j + 1)) (x k)‖ ≤ τ ^ j * D * (C * (B / ‖A ((𝕋).lvlPeriod (l k) (L₀ + 1)) (x k)‖)) :=
      c5.trans (mul_le_mul_of_nonneg_left (b4.trans (mul_le_mul_of_nonneg_left b5 hC.le)) (by positivity))
    rw [div_le_iff₀ q2] at b6 ⊢
    calc _ = κ * (‖A ((𝕋).lvlPeriod (l k) (L₀ + 1)) (x k)‖ / κ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right b6 (by positivity)
      _ = _ := by field_simp
  -- one exit time infinitely often
  obtain ⟨e', he', hfr⟩ : ∃ e', (e' = e j ∨ e' = e j + 1) ∧ ∃ᶠ k in atTop, n₂ < e' ∧ (∀ i < e', (G (S k (n k - m - j)))^[i] (z / A ((𝕋).lvlPeriod (l k) (n k - m + 1)) (x k) * A ((𝕋).lvlPeriod (l k) (n k - m - j + 1)) (x k)) ∈ src (S k (n k - m - j))) ∧
      ‖A ((𝕋).lvlPeriod (l k) (n k - m + 1)) (x k) / A ((𝕋).lvlPeriod (l k) (n k - m - j + 1)) (x k)‖ ≤ C * B / κ * τ ^ j * ‖deriv (G (S k (n k - m - j)))^[e' - n₂ - 1] (z / A ((𝕋).lvlPeriod (l k) (n k - m + 1)) (x k) * A ((𝕋).lvlPeriod (l k) (n k - m - j + 1)) (x k))‖ := by
    have h1 := main.frequently
    have h2 : ∃ᶠ k in atTop, _ ∨ _ := h1.mono fun k ⟨e', h3, h4⟩ => h3.imp (fun h => h ▸ h4) fun h => h ▸ h4
    rcases frequently_or_distrib.1 h2 with h | h
    exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr rfl, h⟩]
  obtain ⟨k₀, hk₀, -, -⟩ := hfr.exists
  have hee : e' ≤ e j + 1 := by rcases he' with rfl | rfl <;> omega
  have hee' : e j ≤ e' := by rcases he' with rfl | rfl <;> omega
  set t := e' - n₂ - 1 with ht
  have horb : ∀ i < t, (G (s (m + j)))^[i] (z / scl a m j) ∈ src (s (m + j)) := fun i hi => (he j).1 i (by omega)
  refine ⟨t, horb, fun i hi => ?_, fun h => ?_, ?_⟩
  · rw [← iterate_add_apply]; exact (he j).1 _ (by omega)
  · have h1 := h (e j - t) (by omega)
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega)] at h1
    exact (he j).2 h1
  · exact le_of_tendsto_of_tendsto_of_frequently (hsc j).norm ((deriv_tend hδ hθ (hbox j) (H.box (m + j)) (hS j) (hv j) t horb).norm.const_mul _) (hfr.mono fun k hk => hk.2.2)

end MLC.Ar
