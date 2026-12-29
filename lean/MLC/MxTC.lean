module

public import MLC.MxTB
public import MLC.MxZA

@[expose] public section

/-! # Theorem A

[DL, Theorem A] for quadratic polynomials of any bounded type: `notes-review/DL-mixed-short.md`, section 1.
* `one_step`, step (C): **the first renormalization of all parameters with relative periods `≤ b` has one modulus** (compactness, `Wd.local_co`);
* `ring_up`, `top_up`: a bound from above for the height of the ring at level `0`;
* `run_ql`: one modulus at all levels of an initial satellite run (`ql_sat`, (C), (T));
* **`thmA`**: the levels before a satellite run are left by (T), from the primitive level before it (`prim_ql`). -/

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Mx
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.CoverFacts MLC.Pt MLC.Wd MLC.Ck
open MLC.HC (Kf)
open MLC.Rg (Bsh lvl_facts bsh_sub)
open MLC.Tun (Kn Po Co Tuned q4)
open MLC.Nc (Chain)
open MLC.PBw (Lit)
open MLC.LitRen (SameOrb)
open MLC.Delay (Om mem_Om isOpen_Om)
open MLC.FinOrb (Gr Gr_nonneg Gr_f Gr_iter)

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ} {x : M} {l : ℕ → (𝕋).P}

/-! ## 1. Itineraries with bounded letters -/

lemma itin_feig (h : (𝕋).Itin x l) (hb : ∀ k, (𝕋).period (l k) ≤ b) : TuningData.FeigType (renPeriods x) b := fun m hm => by
  have hk : ∃ k, m = (𝕋).lvlPeriod l k := by
    rcases hm with rfl | hm
    · exact ⟨0, by simp [TuningData.lvlPeriod]⟩
    · rw [periods_eq h] at hm; obtain ⟨k, rfl⟩ := hm; exact ⟨_, rfl⟩
  obtain ⟨k, rfl⟩ := hk
  refine ⟨(𝕋).lvlPeriod l (k + 1), by rw [periods_eq h]; exact ⟨k, rfl⟩, (𝕋).lvlPeriod_lt l k, ?_⟩
  rw [(𝕋).lvlPeriod_succ, mul_comm]; exact Nat.mul_le_mul_right _ (hb k)

lemma lvl_add (l : ℕ → (𝕋).P) (s n : ℕ) : (𝕋).lvlPeriod l (s + n) = (𝕋).lvlPeriod l s * (𝕋).lvlPeriod (fun k => l (s + k)) n := by
  induction n with
  | zero => simp [TuningData.lvlPeriod]
  | succ n ih => rw [← Nat.add_assoc, (𝕋).lvlPeriod_succ, ih, (𝕋).lvlPeriod_succ, mul_assoc]

/-- the critical point is not periodic -/
lemma nper {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (H : Lvm b x 0 n t t' ρ y) (j : ℕ) (hj : 1 ≤ j) : (f (x : ℂ))^[j] 0 ≠ 0 := fun h => by
  have hlt : j < n (j + 1) := (Nat.lt_succ_self j).trans_le (H.mono.le_apply)
  obtain ⟨y₁, K₁, X₁⟩ := Rg.exists_lv (H.po j) (H.co j).1 (H.co j).2 (H.land j).1
  have T := Rg.exists_pet (H.po j) (H.co j).1 (H.co j).2 X₁
  have h3 := (T.meet 0 j (by omega) hlt 0 (by simpa using T.zero) ⟨0, T.zero, h⟩).1
  exact (X₁.A.O.ne _) h3.symm

/-- the level data of an itinerary -/
lemma lvm_run (h : (𝕋).Itin x l) (hb : ∀ k, (𝕋).period (l k) ≤ b) : ∃ t t' ρ y, Lvm b x 0 ((𝕋).lvlPeriod l) t t' ρ y ∧ (∀ k, SameOrb (t (k + 1)) (t' (k + 1)) ↔ (𝕋).satellite (l k)) ∧
    ∀ L, (∀ k < L, (𝕋).satellite (l k)) → Lvm b x L ((𝕋).lvlPeriod l) t t' ρ y := by
  obtain ⟨t, t', ρ, y, H, hs⟩ := lvm_of h (itin_feig h hb)
  exact ⟨t, t', ρ, y, H, hs, fun L hL => { H with sat := fun k hk => (hs k).2 (hL k hk) }⟩

/-- the renormalization at the level `s ≥ 1` -/
lemma lvl_tuned (h : (𝕋).Itin x l) (s : ℕ) : ∃ (d : M) (t t' : ℝ) (r : ℂ) (τ : M → M), Po ((𝕋).lvlPeriod l (s + 1)) t t' r ∧ Tuned ((𝕋).lvlPeriod l (s + 1)) t t' r τ ∧ τ d = x ∧ d ≠ q4 ∧ (𝕋).Itin d fun k => l (s + 1 + k) := by
  obtain ⟨d, h1, h2⟩ := Wr.shift (s + 1) h
  obtain ⟨t, t', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht ((𝕋).pre l s) (l s)
  have hp : (𝕋).pre l (s + 1) = (𝕋).pre l s ++ [l s] := by simp [TuningData.pre, List.range_succ]
  rw [← hp, ← Lit.lvl_eq] at P T
  exact ⟨d, t, t', _, _, P, T, h1, itin_ne h2, h2⟩

/-! ## 2. One step -/

/-- **(C): the first renormalization has one modulus for all parameters with relative periods `≤ b`** -/
theorem one_step (b : ℕ) {ε : ℝ} (ε0 : 0 < ε) : ∃ ν > 0, ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → QLIn x ((𝕋).period (l 0)) ν {z | Gr x z < ε} := by
  have S := Tn.sys Tn.dht
  set A : Set (𝕋).P := {i | (𝕋).period i ≤ b} with hA
  set E : Set M := {x : M | ∃ l, (𝕋).Itin x l ∧ ∀ k, l k ∈ A} with hE
  -- one letter
  have one : ∀ i ∈ A, ∃ ν > 0, ∀ y ∈ E, QLIn (((𝕋).τ i y : M) : ℂ) ((𝕋).period i) ν {z | Gr (((𝕋).τ i y : M) : ℂ) z < ε} := fun i hi => by
    refine (ca_cpt (le_fin b)).induction_on (p := fun s => ∃ ν > 0, ∀ y ∈ s, QLIn (((𝕋).τ i y : M) : ℂ) ((𝕋).period i) ν {z | Gr (((𝕋).τ i y : M) : ℂ) z < ε}) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s s' hs ⟨ν, h1, h2⟩; exact ⟨ν, h1, fun y hy => h2 y (hs hy)⟩
    · rintro s s' ⟨ν, h1, h2⟩ ⟨ν', h1', h2'⟩
      refine ⟨min ν ν', lt_min h1 h1', fun y hy => ?_⟩
      rcases hy with hy | hy
      · exact (h2 y hy).mono (min_le_left _ _) Subset.rfl
      · exact (h2' y hy).mono (min_le_right _ _) Subset.rfl
    · rintro y₀ ⟨l, hl, hlA⟩
      set c₀ : ℂ := (((𝕋).τ i y₀ : M) : ℂ) with hc₀
      have hcont : Continuous fun y : M => (((𝕋).τ i y : M) : ℂ) := continuous_subtype_val.comp ((𝕋).cont i)
      -- the little Julia set is in `{G = 0}`
      obtain ⟨t, t', ρ, v, H, -⟩ := lvm_run (b := b) (itin_cons hl i) (fun k => by rcases k with _ | k; exacts [hi, hlA k])
      have hK : Kn c₀ ((𝕋).period i) ⊆ {z | Gr c₀ z < ε} := fun z hz => by
        have h1 : (𝕋).lvlPeriod (pro i l) (0 + 1) = (𝕋).period i := lvl_one _
        have h2 : Gr c₀ z = 0 := H.lit_gr (k := 0) (H.mem_lit (k := 0) 0 (by rw [h1]; simpa using hz))
        show Gr c₀ z < ε; rw [h2]; exact ε0
      obtain ⟨p₀, R, ρ', Z, Z₁, Pp, -, -, hZ₁, hZN, hev⟩ := local_co (S.po i) (S.tu i) (itin_ne hl) (isOpen_lt (Delay.Gr_continuous c₀) continuous_const) hK
      have ev1 := near_green hcont hZ₁ (y₀ := y₀) (ε := ε) hZN
      refine ⟨_, mem_nhdsWithin_of_mem_nhds ((hev 1 one_pos).and ev1), Real.log (1 / ρ') / (2 * π) / 2, ?_, fun y hy => ?_⟩
      · have h1 := Real.log_pos ((one_lt_div Pp.nonneg).2 Pp.lt_one)
        have := Real.pi_pos
        positivity
      · obtain ⟨⟨ψ, φ, χ, q, W, X, C, hC, -, hX, -⟩, hG⟩ := hy
        exact (co_ql C (hZ₁.isBounded.subset hX) hC.1 hC.2.1).2.mono le_rfl fun z hz => hG z (hX hz)
  -- all letters
  have all : ∃ ν > 0, ∀ i ∈ A, ∀ y ∈ E, QLIn (((𝕋).τ i y : M) : ℂ) ((𝕋).period i) ν {z | Gr (((𝕋).τ i y : M) : ℂ) z < ε} := by
    refine Set.Finite.induction_on_subset (motive := fun B _ => ∃ ν > 0, ∀ i ∈ B, ∀ y ∈ E, QLIn (((𝕋).τ i y : M) : ℂ) ((𝕋).period i) ν {z | Gr (((𝕋).τ i y : M) : ℂ) z < ε}) A (le_fin b) ⟨1, one_pos, by simp⟩ ?_
    rintro i B hi - - ⟨ν, h1, h2⟩
    obtain ⟨ν', h1', h2'⟩ := one i hi
    refine ⟨min ν ν', lt_min h1 h1', fun j hj y hy => ?_⟩
    rcases hj with rfl | hj
    · exact (h2' y hy).mono (min_le_right _ _) Subset.rfl
    · exact (h2 j hj y hy).mono (min_le_left _ _) Subset.rfl
  obtain ⟨ν, h1, h2⟩ := all
  refine ⟨ν, h1, fun x l hl hb => ?_⟩
  obtain ⟨d, h3, h4⟩ := Wr.shift 1 hl
  have h5 : (𝕋).τ (l 0) d = x := by rw [← h3]; simp [TuningData.pre, TuningData.comp]
  have := h2 (l 0) (hb 0) d ⟨_, h4, fun k => hb _⟩
  rwa [h5] at this

/-! ## 3. The ring at level `0` -/

/-- the height of the ring around a continuum with two points at a distance `≥ d` in a domain in `|z| < D` is bounded -/
theorem ring_up {V B : Set ℂ} {P : ℂ → ℂ} {H D : ℝ} (hV : ∃ ψ a, Unif ψ V a) (hD : V ⊆ ball 0 D) (hB : Cont B) (hBV : B ⊆ V) (A : AC B (V \ B) P H) {u v : ℂ} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
    H ≤ max 2 (16 * D / dist u v) := by
  have hVb : Bornology.IsBounded V := isBounded_ball.subset hD
  obtain ⟨ψ, a, hψ⟩ := id hV
  have hVo : IsOpen V := HC.isOpen_unif hψ
  have hVc : IsConnected V := hψ.image ▸ ((convex_ball (0 : ℂ) 1).isConnected ⟨0, by simp⟩).image ψ hψ.diff.continuousOn
  obtain ⟨m, E₀, F⟩ := Fl.filled_self hVo hVc hVb (hull_of_unif hψ hVb) hBV hB.cpt hB.conn hB.full hB.ntr
  have ho : IsOpen (B ∪ (V \ B)) := by rwa [union_sdiff_cancel hBV]
  refine (ac_mono hB A F.ac Subset.rfl disjoint_sdiff_right disjoint_sdiff_right ho ho).trans ?_
  obtain ⟨E, hE, hsep⟩ := modGE_of_isMod hVo hVb hBV hB.cpt hB.conn F.isMod
  by_contra! hlt
  have m2 : 2 < m := (le_max_left _ _).trans_lt hlt
  have hd : 0 < dist u v := dist_pos.2 huv
  have hm1 : 16 * D < m * dist u v := (div_lt_iff₀ hd).1 ((le_max_right _ _).trans_lt hlt)
  have D0 : 0 < D := by have := mem_ball_zero_iff.1 (hD (hBV hu)); exact (norm_nonneg _).trans_lt this
  -- the middle circle is short
  set z₀ : ℂ := (m / 2 : ℝ) * I with hz₀
  have hz₀' : z₀.im = m / 2 := by simp [hz₀]
  have hsub : ball z₀ (m / 2) ⊆ S m := fun z hz => by
    have h1 := (abs_im_le_norm (z - z₀)).trans_lt (by simpa [dist_eq_norm] using hz)
    rw [sub_im, hz₀', abs_lt] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  set σ : ℝ := 2 * D / (m / 2) with hσ
  have hcirc : Funnel.lvl E (m / 2) ⊆ closedBall (E z₀) σ := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z.im = m / 2 := hz
    have hzS : z ∈ S m := ⟨by rw [hz']; linarith, by rw [hz']; linarith⟩
    set w : ℂ := z + ((-⌊z.re⌋ : ℤ) : ℂ) with hw
    have e1 : E w = E z := by
      have := per_int (f := E) (c := 0) (fun z hz => by rw [hE.period z hz, add_zero]) hzS (-⌊z.re⌋); rwa [mul_zero, add_zero] at this
    have e2 : w - z₀ = ((z.re - ⌊z.re⌋ : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hw, hz₀, sub_eq_add_neg]
      · rw [sub_im, hw, add_im, intCast_im, add_zero, hz', hz₀', sub_self, ofReal_im]
    have e3 : dist w z₀ ≤ 1 := by
      rw [dist_eq_norm, e2, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re]
    have hwb : w ∈ ball z₀ (m / 2) := mem_ball.2 (e3.trans_lt (by linarith))
    have hmaps : MapsTo E (ball z₀ (m / 2)) (ball (E z₀) (2 * D)) := fun y hy => by
      have h1 := mem_ball_zero_iff.1 (hD (hE.maps (hsub hy)).1)
      have h2 := mem_ball_zero_iff.1 (hD (hE.maps (hsub (mem_ball_self (by linarith : 0 < m / 2)))).1)
      rw [mem_ball, dist_eq_norm]; exact (norm_sub_le _ _).trans_lt (by linarith)
    have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hE.diff.mono hsub) (hmaps.mono_right ball_subset_closedBall) hwb
    rw [← e1, mem_closedBall]
    exact h3.trans (mul_le_of_le_one_right (by positivity) e3)
  -- so both points are near it
  have hnear : ∀ w ∈ B, dist w (E z₀) ≤ σ := fun w hw => by
    by_contra! hfar
    -- else the outside of a disk joins the point to the complement of `V`
    have hσ0 : 0 < σ := by positivity
    have hQ : IsPreconnected (closedBall (E z₀) σ)ᶜ := (Sides.compl_closedBall _ _).isPreconnected
    set o : ℂ := ((D + ‖E z₀‖ + σ + 1 : ℝ) : ℂ) with ho'
    have no : ‖o‖ = D + ‖E z₀‖ + σ + 1 := by rw [ho', norm_real, Real.norm_of_nonneg (by positivity)]
    have o1 : o ∉ V := fun h => by have := mem_ball_zero_iff.1 (hD h); rw [no] at this; linarith [norm_nonneg (E z₀)]
    have o2 : o ∈ (closedBall (E z₀) σ)ᶜ := fun h => by
      have h1 := mem_closedBall_iff_norm.1 h
      have h2 := norm_sub_norm_le o (E z₀)
      rw [no] at h2; linarith
    exact hsep (m / 2) ⟨by linarith, by linarith⟩ w hw o o1 (hQ.subset_connectedComponentIn (fun h => not_le.2 hfar (mem_closedBall.1 h)) (compl_subset_compl.2 hcirc) o2)
  have h4 := dist_triangle_right u v (E z₀)
  have h5 : dist u v ≤ 2 * σ := h4.trans (by linarith [hnear u hu, hnear v hv])
  have h6 : 2 * σ * m = 8 * D := by rw [hσ]; field_simp; ring
  nlinarith

/-- **the height of the ring at level `0` is bounded**, for all parameters with relative periods `≤ b` and a satellite first level -/
theorem top_up (b : ℕ) : ∃ M₁ : ℝ, ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → (𝕋).satellite (l 0) → ∀ P h,
    AC (Bsh x ((𝕋).lvlPeriod l 0) ((𝕋).lvlPeriod l 1) 0) (Om x 0 \ Lit x ((𝕋).lvlPeriod l 1)) P h → h ≤ M₁ := by
  -- the parameters stay away from `0`
  have hlow : ∃ η > 0, ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → η ≤ ‖(x : ℂ)‖ := by
    have hc := ca_cpt (le_fin b)
    rcases Set.eq_empty_or_nonempty {x : M | ∃ l, (𝕋).Itin x l ∧ ∀ k, l k ∈ {i | (𝕋).period i ≤ b}} with h | h
    · exact ⟨1, one_pos, fun x l h1 h2 => absurd (show x ∈ {x : M | ∃ l, (𝕋).Itin x l ∧ ∀ k, l k ∈ {i | (𝕋).period i ≤ b}} from ⟨l, h1, h2⟩) (h ▸ notMem_empty x)⟩
    · obtain ⟨x₀, ⟨l₀, h1, h2⟩, hmin⟩ := hc.exists_isMinOn h (f := fun x : M => ‖(x : ℂ)‖) (by fun_prop)
      refine ⟨‖(x₀ : ℂ)‖, norm_pos_iff.2 fun e => ?_, fun x l h3 h4 => hmin ⟨l, h3, h4⟩⟩
      obtain ⟨t, t', ρ, y, H, -⟩ := lvm_run h1 h2
      exact nper H 1 le_rfl (by simp [f, e])
  obtain ⟨η, η0, hη⟩ := hlow
  refine ⟨max 2 (16 * 9 / η), fun x l hl hb hs P h A => ?_⟩
  obtain ⟨t, t', ρ, y, -, -, H⟩ := lvm_run hl hb
  have H1 := H 1 fun k hk => by obtain rfl : k = 0 := by omega
                                exact hs
  have C : Chain x 1 ((𝕋).lvlPeriod l) t t' ρ y := H1.ch 1 le_rfl le_rfl
  have n0 : (𝕋).lvlPeriod l 0 = 1 := H1.zero
  have eL : Lit x ((𝕋).lvlPeriod l 1) = Bsh x ((𝕋).lvlPeriod l 0) ((𝕋).lvlPeriod l 1) 0 := by
    refine Subset.antisymm (fun z hz => ?_) (bsh_lit C 0)
    obtain ⟨i, hi, hz⟩ := (lit_iff C).1 hz
    rw [Nat.sub_self, n0] at hi
    obtain rfl : i = 0 := by omega
    exact hz
  rw [eL] at A
  have h0 : (0 : ℂ) ∈ Bsh x ((𝕋).lvlPeriod l 0) ((𝕋).lvlPeriod l 1) 0 := zero_mem C
  have hx : (x : ℂ) ∈ Bsh x ((𝕋).lvlPeriod l 0) ((𝕋).lvlPeriod l 1) 0 := by rw [← eL]; have := lit_inv C 1 (bsh_lit C 0 h0); simpa [f] using this
  have hxn := hη x l hl hb
  have h9 : Om (x : ℂ) 0 ⊆ ball 0 9 := fun z hz => by
    rw [mem_ball_zero_iff]
    have hx2 := MLC.Btt.M_bdd x.2
    have h1 : FinOrb.Lp z ≤ 1 + Real.log (1 + ‖(x : ℂ)‖) := (Lp_le (x : ℂ) z).trans (by rw [mem_Om, neg_zero, Real.rpow_zero] at hz; linarith)
    have h2 : ‖z‖ ≤ Real.exp 1 * (1 + ‖(x : ℂ)‖) := by
      refine (norm_le_exp_Lp z).trans ((Real.exp_le_exp.2 h1).trans ?_)
      rw [Real.exp_add, Real.exp_log (by positivity)]
    have h3 := Real.exp_one_lt_three
    nlinarith [Real.exp_pos 1]
  have hne : (x : ℂ) ≠ 0 := norm_pos_iff.1 (η0.trans_le hxn)
  refine (ring_up (Tw.om_unif (zero_gr C) 0) h9 (bsh_c C 0) ((bsh_lit C 0).trans (lit_V C)) A hx h0 hne).trans (max_le_max le_rfl ?_)
  rw [dist_zero_right]; exact div_le_div_of_nonneg_left (by norm_num) η0 hxn

/-! ## 4. A satellite run -/

/-- (T) from a level with a known modulus: `x = τ d`, and a restriction for `d` in `{G_d < δ}` -/
theorem tr_unif {μ : ℝ} (hμ : 0 < μ) : ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ {n s : ℕ} {t t' : ℝ} {r : ℂ} {τ : M → M} {d : M} {ν : ℝ} {V : Set ℂ}, Po n t t' r → Tuned n t t' r τ → d ≠ q4 → 0 < s → 0 < ν →
    (∀ j, 1 ≤ j → (f (τ d : M))^[j] 0 ≠ 0) → QLIn (τ d : M) n μ V → QLIn d s ν {z | Gr d z < δ} → QLIn (τ d : M) (n * s) (ν / K / 2) V := by
  obtain ⟨K, δ, δ0, h⟩ := cpy_unif hμ
  refine ⟨max K 1, δ, by positivity, δ0, fun {n s t t' r τ d ν V} P T hd hs hν hper hQ hQ' => ?_⟩
  obtain ⟨X, Y, J, h0, hc, ⟨m, hm, hmod⟩, hV⟩ := hQ
  obtain ⟨g, Φ, C⟩ := h P T hd J.ql hmod hm h0 hc
  refine (tr C (Tn.npos P) hs hν hper (jql_bdd J) hQ').mono ?_ hV
  have h1 := C.qc.1
  rw [max_eq_left h1]

/-- **one modulus for an initial satellite run**: if the letters `0, …, m` are satellite, the level `m + 1` has a quadratic-like restriction in `{G < ε}` with modulus `≥ ν(b, ε)` -/
theorem run_ql (b : ℕ) {ε : ℝ} (ε0 : 0 < ε) : ∃ ν > 0, ∀ (x : M) (l : ℕ → (𝕋).P) (m : ℕ), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → (∀ k ≤ m, (𝕋).satellite (l k)) →
    QLIn x ((𝕋).lvlPeriod l (m + 1)) ν {z | Gr x z < ε} := by
  obtain ⟨K, hK⟩ := wid_run b
  obtain ⟨M₁, hM⟩ := top_up b
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ε0 (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨μ, μ0, h1⟩ := ql_sat b (K := max K 1) (by positivity) M₁ k
  obtain ⟨K₁, δ, K₁0, δ0, h2⟩ := tr_unif μ0
  obtain ⟨ν₁, p1, h3⟩ := one_step b ε0
  obtain ⟨ν₂, p2, h4⟩ := one_step b δ0
  refine ⟨min ν₁ (ν₂ / K₁ / 2), by positivity, fun x l m hl hb hs => ?_⟩
  rcases m with _ | N
  · have := h3 x l hl hb
    rw [← lvl_one l] at this
    exact this.mono (min_le_left _ _) Subset.rfl
  obtain ⟨t, t', ρ, y, H0, -, H⟩ := lvm_run hl hb
  have HL := H (N + 2) fun k hk => hs k (by omega)
  have C : Chain x (N + 2) ((𝕋).lvlPeriod l) t t' ρ y := HL.ch _ (by omega) le_rfl
  have hW : Wb x ((𝕋).lvlPeriod l) (max K 1) (N + 2) := fun j hj => by
    obtain ⟨w, -, hw⟩ := HL.exists_wat (l := j) (by omega)
    exact ⟨w, (hK _ _ _ _ _ _ _ HL j (by omega) w hw).trans (le_max_left _ _), hw⟩
  have hQ := h1 x N _ t t' ρ y C hW (fun j _ => HL.le j) (hM x l hl hb (hs 0 (by omega)))
  obtain ⟨d, s, s', r, τ, P, T, rfl, hd, hl'⟩ := lvl_tuned hl N
  have hQ' := h4 d _ hl' fun k => hb _
  have hp := (𝕋).two_le_period (l (N + 1 + 0))
  have hV : Om ((τ d : M) : ℂ) k ⊆ {z | Gr (τ d : M) z < ε} := fun z hz => by
    rw [mem_Om, Real.rpow_neg two_pos.le, Real.rpow_natCast] at hz
    refine lt_trans hz ?_
    rwa [one_div, inv_pow] at hk
  have := h2 P T hd (by omega) p2 (nper H0) (hQ.mono le_rfl hV) hQ'
  rw [Nat.add_zero, ← (𝕋).lvlPeriod_succ] at this
  exact this.mono (min_le_right _ _) Subset.rfl

/-! ## 5. All levels -/

/-- **[DL, Theorem A] for quadratic polynomials of any bounded type**: one modulus for all levels, which depends on the bound of the relative periods only -/
theorem thmA : ThmA := fun b => by
  obtain ⟨μ₀, p0, h0⟩ := prim_ql
  obtain ⟨K, δ, K0, δ0, h1⟩ := tr_unif p0
  obtain ⟨ν₁, p1, h2⟩ := run_ql b one_pos
  obtain ⟨ν₂, p2, h3⟩ := run_ql b δ0
  refine ⟨min μ₀ (min ν₁ (ν₂ / K / 2)), by positivity, fun c hc hF p hD => ?_⟩
  have hF' := (feig_iff c b).2 hF
  lift c to M using hc
  obtain ⟨l, hl⟩ := (Wr.infRen_of Ck.out.ren (infinite_of hF')).exists_itin
  obtain ⟨t, t', ρ, y, H, hs⟩ := lvm_of hl hF'
  have hb : ∀ k, (𝕋).period (l k) ≤ b := fun k => by
    have h := H.le k
    rw [(𝕋).lvlPeriod_succ, mul_comm] at h
    exact Nat.le_of_mul_le_mul_right h (H.pos k)
  obtain ⟨k, rfl⟩ : ∃ k, (𝕋).lvlPeriod l (k + 1) = p := by have := hD.renorm; change p ∈ renPeriods c at this; rwa [periods_eq hl] at this
  -- a primitive level
  have prim : ∀ j, ¬ (𝕋).satellite (l j) → QLAt c ((𝕋).lvlPeriod l (j + 1)) μ₀ := fun j hj => h0 (H.po j) (fun h => hj ((hs j).1 h)) (H.co j).1 (H.co j).2
  by_cases hk : (𝕋).satellite (l k)
  swap
  · exact (prim k hk).mono (min_le_left _ _)
  -- the satellite run that ends at the level `k + 1`
  by_cases hall : ∀ i ≤ k, (𝕋).satellite (l i)
  · exact (h2 c l k hl hb hall).at.mono ((min_le_right _ _).trans (min_le_left _ _))
  push Not at hall
  classical
  set j := Nat.findGreatest (fun i => ¬ (𝕋).satellite (l i)) k with hj
  obtain ⟨i₀, i1, i2⟩ := hall
  have j1 : ¬ (𝕋).satellite (l j) := Nat.findGreatest_spec (P := fun i => ¬ (𝕋).satellite (l i)) i1 i2
  have j2 : j ≤ k := Nat.findGreatest_le k
  have j3 : j ≠ k := fun e => j1 (e ▸ hk)
  have j4 : ∀ i, j < i → i ≤ k → (𝕋).satellite (l i) := fun i a1 a2 => not_not.1 (Nat.findGreatest_is_greatest a1 a2)
  clear_value j
  obtain ⟨m, rfl⟩ : ∃ m, k = j + 1 + m := ⟨k - (j + 1), by omega⟩
  obtain ⟨d, s, s', r, τ, P, T, rfl, hd, hl'⟩ := lvl_tuned hl j
  have hQ := h3 d _ m hl' (fun i => hb _) fun i hi => j4 _ (by omega) (by omega)
  have := h1 P T hd (Nat.pos_of_ne_zero fun e => absurd (Wr.lvl_mono (fun k => l (j + 1 + k)) (Nat.succ_pos m)) (by rw [e]; exact Nat.not_lt_zero _)) p2 (nper H) (prim j j1).in hQ
  rw [← lvl_add, ← Nat.add_assoc] at this
  exact this.at.mono ((min_le_right _ _).trans (min_le_right _ _))

/-- [DL, Theorem A] for all-satellite type -/
theorem thmASat : ThmASat := thmA.sat

end MLC.Mx
