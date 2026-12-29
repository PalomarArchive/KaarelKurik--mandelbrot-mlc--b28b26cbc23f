module

public import MLC.UcF
public import MLC.QbF

@[expose] public section

/-! # The horseshoe of the primitive types, with no bound on the periods

`PShoe`, `exists_pshoe`: for every two-sided sequence `ω` of primitive letters, of any periods, there is a normalized quadratic-like map `F ω` of absolute modulus, in the class of the parameter with the letters `ω 1, ω 2, …`, such that
* the renormalization of `F ω` is `F` of the shifted sequence;
* the renormalizations of all quadratic-like maps converge to these maps, at an absolute exponential rate, whenever all letters are primitive;
* `F` is continuous, and injective on germs.

So the shift on the sequences of infinitely many letters is conjugate to renormalization on a set that is not compact, and this set attracts all maps of the corresponding classes. The theorem for bounded types, `Ar.exists_shoe`, uses compactness of the set of sequences; this one does not. -/

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ub
open MLC.HC MLC.Tun
open MLC.LitRen (SameOrb)
open MLC.Ar (cf nm Wn box_cv ar ren Cv shf)
open MLC.Mx (ModGe)
open MLC.Ck (JQL)

local notation "𝕋" => Tn.TT Tn.dht

variable {ω ω' : ℤ → (𝕋).P} {n m : ℕ} {ν l ρ B δ θ : ℝ}

/-! ## 1. Uniqueness -/

lemma pc_prw (H : Prw ω) : ∀ n, pc ω n = n
  | 0 => by simp [pc, pct]
  | n + 1 => by rw [pc_gd (H _), pc_prw H n]

lemma pow_lim (K : Cst ν l ρ) (C : ℝ) : Tendsto (fun n : ℕ => C * l ^ n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one K.hl.1.le K.hl.2).const_mul C

/-- the places converge to the limit -/
theorem ff_lim (K : Bcst ν l ρ B δ θ) : ∃ (k₁ : ℕ) (C : ℝ), 0 < C ∧ ∀ (ω : ℤ → (𝕋).P) (s : Co) (u : ℕ → ℕ) (T : ℕ → Co), Prw ω → Lmt B δ θ ω s u T → ∀ n ≥ k₁, cf (f (par ω n))^[Np ω n] ≠ 0 ∧ ∀ z, ‖z‖ ≤ ρ → ‖FF ω n z - G s z‖ ≤ C * l ^ n := by
  obtain ⟨μ₀, hμ₀, hq⟩ := quad_mod
  obtain ⟨k₁, C, hC, h⟩ := attr K μ₀ hμ₀
  refine ⟨k₁, C, hC, fun ω s u T H L n hn => ?_⟩
  obtain ⟨A, A', a1, a2, a3⟩ := hq (par ω n)
  obtain ⟨h1, h2⟩ := h ω s u T H.adw L n (by rwa [pc_prw H]) _ A A' a1 a2 _ a3 (par_itin ω n)
  rw [pc_prw H] at h2
  exact ⟨h1, fun z hz => (h2 z hz).2⟩

/-- **the limit is unique** on the disk -/
lemma Lmt.uniq (K : Bcst ν l ρ B δ θ) (H : Prw ω) {s s' : Co} {u u' : ℕ → ℕ} {T T' : ℕ → Co} (L : Lmt B δ θ ω s u T) (L' : Lmt B δ θ ω s' u' T') {z : ℂ} (hz : ‖z‖ ≤ ρ) : G s z = G s' z := by
  obtain ⟨k₁, C, -, h⟩ := ff_lim K
  have key : ∀ {s : Co} {u : ℕ → ℕ} {T : ℕ → Co}, Lmt B δ θ ω s u T → Tendsto (fun n => FF ω n z) atTop (𝓝 (G s z)) := fun L =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop k₁).mono fun n hn => (h _ _ _ _ H L n hn).2 z hz) (pow_lim K.toCst C))
  exact tendsto_nhds_unique (key L) (key L')

/-- **towers are unique**, near the filled sets -/
theorem Twr.uniq (K : Bcst ν l ρ B δ θ) (H : Prw ω) {s s' : ℕ → Co} (T : Twr B δ θ ω s) (T' : Twr B δ θ ω s') : Kf (G (s 0)) (src (s 0)) = Kf (G (s' 0)) (src (s' 0)) ∧ ∀ w ∈ Kf (G (s 0)) (src (s 0)), G (s 0) =ᶠ[𝓝 w] G (s' 0) := by
  obtain ⟨g, U, V, C, e, e'⟩ := T.ch K
  obtain ⟨g', U', V', C', f, f'⟩ := T'.ch K
  obtain ⟨u, S, L⟩ := T.lmt 0
  obtain ⟨u', S', L'⟩ := T'.lmt 0
  have h0 : g 0 =ᶠ[𝓝 0] g' 0 := by
    rw [e, f]
    filter_upwards [closedBall_mem_nhds (0 : ℂ) K.hρ] with z hz using L.uniq K (H.bk 0) L' (mem_closedBall_zero_iff.1 hz)
  have := C.same C' h0 (m := 0) (m' := 0) rfl
  rw [e, f, e', f'] at this
  exact ⟨this.1, this.2.1⟩

/-- the tower without its first level -/
lemma Twr.tail {s : ℕ → Co} (T : Twr B δ θ ω s) : Twr B δ θ (bk ω 1) fun m => s (m + 1) where
  mem m := T.mem _
  cls m := by
    have e : bk (bk ω 1) m = bk ω (m + 1) := funext fun j => by rw [bk, bk, bk]; congr 1; push_cast; ring
    rw [e]; exact T.cls _
  lk m := by
    have := T.lk (m + 1)
    rwa [show ω (-((m + 1 : ℕ) : ℤ)) = bk ω 1 (-m) by rw [bk]; congr 1; push_cast; ring] at this
  lmt m := by
    have e : bk (bk ω 1) m = bk ω (m + 1) := funext fun j => by rw [bk, bk, bk]; congr 1; push_cast; ring
    rw [e]; exact T.lmt _

/-! ## 2. Continuity -/

/-- the coefficient is continuous -/
lemma cf_lim {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {W : Set ℂ} (C : Cv F g W) (h0 : 0 ∈ W) : Tendsto (fun k => cf (F k)) atTop (𝓝 (cf g)) := by
  obtain ⟨r, r0, hr, hd⟩ := C.ev 0 h0
  have hr2 : closedBall (0 : ℂ) (r / 2) ⊆ W := (closedBall_subset_ball (by linarith)).trans hr
  have h1 : TendstoLocallyUniformlyOn F g atTop (ball 0 (r / 2)) := ((C.unif (isCompact_closedBall _ _) hr2).mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hd' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball 0 (r / 2)) := hd.mono fun k hk => hk.mono (ball_subset_ball (by linarith))
  have h2 := (h1.deriv hd' isOpen_ball).deriv (hd'.mono fun k hk => hk.deriv isOpen_ball) isOpen_ball
  exact (h2.tendsto_at (mem_ball_self (by positivity))).div_const 2

lemma iter_cv {c : ℕ → ℂ} {c₀ : ℂ} (hc : Tendsto c atTop (𝓝 c₀)) (N : ℕ) : Cv (fun k => (f (c k))^[N]) (f c₀)^[N] univ where
  op := isOpen_univ
  hol := (Pseudo.f_iter_diff c₀ N).differentiableOn
  ev w _ := ⟨1, one_pos, subset_univ _, .of_forall fun k => (Pseudo.f_iter_diff (c k) N).differentiableOn⟩
  lim w _ := by
    change Tendsto (fun u : ℕ × ℂ => (f (c u.1))^[N] u.2) (atTop ×ˢ 𝓝 w) (𝓝 ((f c₀)^[N] w))
    induction N with
    | zero => exact tendsto_snd
    | succ N ih =>
      simp only [iterate_succ_apply']
      exact (ih.pow 2).add (hc.comp tendsto_fst)

/-- parameters with more and more letters in common converge -/
lemma par_lim {W : ℕ → ℤ → (𝕋).P} (hW : ∀ j, ∀ᶠ k in atTop, W k j = ω j) (n : ℕ) : Tendsto (fun k => par (W k) n) atTop (𝓝 (par ω n)) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨y, -, ψ, hψ, hl⟩ := (isCompact_univ (X := M)).tendsto_subseq (x := fun k => par (W (φ k)) n) fun _ => mem_univ _
  have hy : (𝕋).Itin y (wl ω n) := fun N => by
    have hc : IsClosed ((𝕋).copy ((𝕋).pre (wl ω n) N)) := (isCompact_range (SatFam.comp_cont (𝕋) _)).isClosed
    refine hc.mem_of_tendsto hl ?_
    have h1 : ∀ᶠ k in atTop, ∀ j ∈ Finset.range N, W k (j - n) = ω (j - n) := (Filter.eventually_all_finset _).2 fun j _ => hW _
    filter_upwards [(hφ.comp hψ.tendsto_atTop).eventually h1] with k hk
    have e : (𝕋).pre (wl (W (φ (ψ k))) n) N = (𝕋).pre (wl ω n) N := List.map_congr_left fun j hj => hk j (Finset.mem_range.2 (List.mem_range.1 hj))
    rw [← e]; exact par_itin _ n N
  exact ⟨ψ, by rwa [Ar.itin_eq (par_itin ω n) hy] at hl⟩

/-- a place is continuous in the word -/
lemma ff_cont {W : ℕ → ℤ → (𝕋).P} (hW : ∀ j, ∀ᶠ k in atTop, W k j = ω j) (hne : cf (f (par ω n))^[Np ω n] ≠ 0) {z : ℕ → ℂ} {z₀ : ℂ} (hz : Tendsto z atTop (𝓝 z₀)) : Tendsto (fun k => FF (W k) n (z k)) atTop (𝓝 (FF ω n z₀)) := by
  have C := iter_cv ((continuous_subtype_val.tendsto _).comp (par_lim hW n)) (Np ω n)
  have h1 := cf_lim C (mem_univ _)
  have h2 := h1.mul (C.at (hz.div h1 hne) (mem_univ _))
  refine h2.congr' ?_
  have h3 : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (n + 1), W k (j - n) = ω (j - n) := (Filter.eventually_all_finset _).2 fun j _ => hW _
  filter_upwards [h3] with k hk
  have e : Np (W k) n = Np ω n := Finset.prod_congr rfl fun j hj => congrArg _ (hk j hj)
  rw [FF, e]; rfl

/-- **the limits are continuous** in the sequence, uniformly on the disk -/
theorem lmt_cont (K : Bcst ν l ρ B δ θ) {s : (ℤ → (𝕋).P) → Co} (hs : ∀ ω, Prw ω → ∃ u S, Lmt B δ θ ω (s ω) u S) (H : Prw ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ ω', Prw ω' → (∀ j : ℤ, |j| ≤ m → ω' j = ω j) → ∀ z, ‖z‖ ≤ ρ → ‖G (s ω') z - G (s ω) z‖ ≤ ε := by
  obtain ⟨k₁, C, hC, h⟩ := ff_lim K
  by_contra! hcon
  choose W hW hWj z hz hzε using hcon
  have hWl : ∀ j, ∀ᶠ k in atTop, W k j = ω j := fun j => by
    filter_upwards [eventually_ge_atTop j.natAbs] with k hk
    exact hWj k j (by rw [Int.abs_eq_natAbs]; exact_mod_cast hk)
  obtain ⟨z₀, hz₀, φ, hφ, hl⟩ := (isCompact_closedBall (0 : ℂ) ρ).tendsto_subseq fun k => mem_closedBall_zero_iff.2 ((hz k).trans le_rfl)
  obtain ⟨u, S, L⟩ := hs ω H
  obtain ⟨n, hn, hn1⟩ := ((eventually_ge_atTop k₁).and ((pow_lim K.toCst C).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  obtain ⟨hne, h1⟩ := h ω _ _ _ H L n hn
  have h2 := ff_cont (n := n) (fun j => hφ.tendsto_atTop.eventually (hWl j)) hne hl
  have h3 := ff_cont (n := n) (W := fun _ : ℕ => ω) (fun j => .of_forall fun _ => rfl) hne hl
  have h4 := (h2.sub h3).norm
  rw [sub_self, norm_zero] at h4
  obtain ⟨k, hk⟩ := (h4.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).exists
  obtain ⟨u', S', L'⟩ := hs _ (hW (φ k))
  have b := (hz (φ k))
  have h5 := (h _ _ _ _ (hW (φ k)) L' n hn).2 _ b
  have h6 := h1 _ b
  have h7 := hzε (φ k)
  have e : G (s (W (φ k))) (z (φ k)) - G (s ω) (z (φ k)) = (FF (W (φ k)) n (z (φ k)) - FF ω n (z (φ k))) + (FF ω n (z (φ k)) - G (s ω) (z (φ k))) - (FF (W (φ k)) n (z (φ k)) - G (s (W (φ k))) (z (φ k))) := by ring
  rw [e] at h7
  have h8 := (norm_sub_le (FF (W (φ k)) n (z (φ k)) - FF ω n (z (φ k)) + (FF ω n (z (φ k)) - G (s ω) (z (φ k)))) (FF (W (φ k)) n (z (φ k)) - G (s (W (φ k))) (z (φ k)))).trans (add_le_add (norm_add_le _ _) le_rfl)
  simp only [comp_apply] at hk
  linarith

/-- **the shift is the renormalization**: the lowest map of a tower of the shifted sequence is the renormalization of the lowest map of a tower of `ω` -/
theorem Twr.shift (K : Bcst ν l ρ B δ θ) (H : Prw ω) {S₁ S₀ : ℕ → Co} (T₁ : Twr B δ θ (shf ω) S₁) (T₀ : Twr B δ θ ω S₀) {w : ℂ} (hw : w ∈ Kf (G (S₁ 0)) (src (S₁ 0))) :
    ∀ᶠ z in 𝓝 w, (∀ i < (𝕋).period (ω 1), (G (S₀ 0))^[i] (z / ar ((𝕋).period (ω 1)) (G (S₀ 0))) ∈ src (S₀ 0)) ∧ G (S₁ 0) z = ren ((𝕋).period (ω 1)) (G (S₀ 0)) z := by
  have e : bk (shf ω) 1 = ω := funext fun j => by rw [bk]; change ω _ = _; congr 1; push_cast; ring
  have T₂ := T₁.tail
  rw [e] at T₂
  obtain ⟨u1, u2⟩ := T₂.uniq K H T₀
  have Lk := T₁.lk 0
  have ep : shf ω (-((0 : ℕ) : ℤ)) = ω 1 := by change ω _ = _; congr 1
  rw [ep] at Lk
  set p := (𝕋).period (ω 1)
  -- the scales agree
  have h0 := (T₂.cls 0).1
  have orb : ∀ v ∈ Kf (G (S₁ 1)) (src (S₁ 1)), ∀ i, (G (S₁ 1))^[i] =ᶠ[𝓝 v] (G (S₀ 0))^[i] := fun v hv i => by
    induction i with
    | zero => exact .of_eq (by rw [iterate_zero, iterate_zero]) -- not `rfl`: that compares the two maps
    | succ i ih =>
      have h1 : ContinuousAt (G (S₁ 1))^[i] v := (Ar.an_iter (isOpen_unif (unif_src (T₂.mem 0))) (G_diff (T₂.mem 0)) i fun j _ => hv j).continuousAt
      filter_upwards [ih, h1.eventually (u2 _ (Ar.kf_iter hv i))] with z a1 a2
      rw [iterate_succ_apply', iterate_succ_apply', a2, a1]
  have ea : ar p (G (S₁ 1)) = ar p (G (S₀ 0)) := by
    have h1 := u2 0 h0
    have k1 := Ar.kf_iter h0 1
    rw [iterate_one] at k1
    have h2 := (orb _ k1 (p - 1)).deriv_eq
    rw [ar, ar, ← h1.self_of_nhds]; exact h2
  have hv := Lk.nest w hw
  have hc : ContinuousAt (fun z => z / ar p (G (S₁ 1))) w := by fun_prop
  have h3 : ∀ i, ∀ᶠ z in 𝓝 w, (G (S₁ 1))^[i] (z / ar p (G (S₁ 1))) = (G (S₀ 0))^[i] (z / ar p (G (S₁ 1))) := fun i => hc.eventually (orb _ hv i)
  have h4 : ∀ i, ∀ᶠ z in 𝓝 w, (G (S₀ 0))^[i] (z / ar p (G (S₀ 0))) ∈ src (S₀ 0) := fun i => by
    have b1 : w / ar p (G (S₀ 0)) ∈ Kf (G (S₀ 0)) (src (S₀ 0)) := by rw [← ea, ← u1]; exact hv
    have b2 : ContinuousAt (G (S₀ 0))^[i] (w / ar p (G (S₀ 0))) := (Ar.an_iter (isOpen_unif (unif_src (T₀.mem 0))) (G_diff (T₀.mem 0)) i fun j _ => b1 j).continuousAt
    have b3 : ContinuousAt (fun z => z / ar p (G (S₀ 0))) w := by fun_prop
    exact (ContinuousAt.comp (f := fun z => z / ar p (G (S₀ 0))) (x := w) b2 b3).eventually_mem ((isOpen_unif (unif_src (T₀.mem 0))).mem_nhds (b1 i))
  have h5 : ∀ᶠ z in 𝓝 w, ∀ i ∈ Finset.range p, (G (S₀ 0))^[i] (z / ar p (G (S₀ 0))) ∈ src (S₀ 0) := (Filter.eventually_all_finset _).2 fun i _ => h4 i
  filter_upwards [Lk.ren w hw, h3 p, h5] with z a1 a2 a3
  refine ⟨fun i hi => a3 i (Finset.mem_range.2 hi), ?_⟩
  rw [a1, ren_apply, ren_apply]
  change ar p (G (S₁ 1)) * (G (S₁ 1))^[p] (z / ar p (G (S₁ 1))) = _
  rw [a2, ea]

/-! ## 3. The theorem -/

/-- **the horseshoe of the primitive types**; `Prw ω` says that all letters of `ω` are primitive. There is no condition on the periods -/
structure PShoe (F : (ℤ → (𝕋).P) → ℂ → ℂ) (U : (ℤ → (𝕋).P) → Set ℂ) (ν ρ : ℝ) : Prop where
  hν : 0 < ν
  hρ : 0 < ρ
  /-- the maps are quadratic-like and normalized: `F ω z = F ω 0 + z² + O(z³)` -/
  ql : ∀ ω, Prw ω → ∃ V, QL (F ω) (U ω) V
  nrm : ∀ ω, Prw ω → Nrm (F ω)
  /-- the domain has a definite size -/
  dom : ∀ ω, Prw ω → closedBall 0 ρ ⊆ U ω ∧ cthickening ρ (Kf (F ω) (U ω)) ⊆ U ω
  /-- the modulus is definite -/
  jql : ∀ ω, Prw ω → ∃ X Y, JQL (F ω) X Y ∧ ModGe X Y ν ∧ Y ⊆ U ω ∧ Kf (F ω) X = Kf (F ω) (U ω)
  /-- the class is that of the parameter with the letters `ω 1, ω 2, …` -/
  cls : ∀ ω, Prw ω → ∀ x : M, (𝕋).Itin x (fun j => ω (j + 1)) → Cls x (F ω) (U ω)
  /-- **the shift is the renormalization**, near the filled set -/
  shift : ∀ ω, Prw ω → ∀ w ∈ Kf (F (shf ω)) (U (shf ω)), ∀ᶠ z in 𝓝 w, (∀ i < (𝕋).period (ω 1), (F ω)^[i] (z / ar ((𝕋).period (ω 1)) (F ω)) ∈ U ω) ∧ F (shf ω) z = ren ((𝕋).period (ω 1)) (F ω) z
  /-- **continuity**, uniformly on a disk of definite size -/
  cont : ∀ ω, Prw ω → ∀ ε > 0, ∃ m : ℕ, ∀ ω', Prw ω' → (∀ j : ℤ, |j| ≤ m → ω' j = ω j) → ∀ z, ‖z‖ ≤ ρ → ‖F ω' z - F ω z‖ ≤ ε
  /-- **injectivity**: the germ at `0` determines the whole sequence, the past letters `ω 0, ω (-1), …` too -/
  inj : ∀ ω ω', Prw ω → Prw ω' → F ω =ᶠ[𝓝 0] F ω' → ω = ω'
  /-- **attraction at an absolute exponential rate**: if `g` has the letters `a`, all primitive, then its normalized renormalization after `n + 1` letters is `C rⁿ`-near `F ω` on `|z| ≤ ρ`, if `ω (j - n) = a j` for all `j ≥ 0`. The base `r` is the same for all maps and all types; `C` and the first depth depend only on a bound for the modulus. -/
  rate : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ μ > 0, ∃ C > 0, ∃ n₁ : ℕ, ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y μ → ∀ (x : M) (a : ℕ → (𝕋).P), Cls x g X → (𝕋).Itin x a → ∀ n ≥ n₁, ∀ ω, Prw ω → (∀ j : ℕ, ω (j - n) = a j) →
    cf g^[(𝕋).lvlPeriod a (n + 1)] ≠ 0 ∧ ∀ z, ‖z‖ ≤ ρ → (∀ i < (𝕋).lvlPeriod a (n + 1), g^[i] (z / cf g^[(𝕋).lvlPeriod a (n + 1)]) ∈ X) ∧ ‖nm g^[(𝕋).lvlPeriod a (n + 1)] z - F ω z‖ ≤ C * r ^ n

/-- **The horseshoe of the primitive types exists.** -/
theorem exists_pshoe : ∃ F U ν ρ, PShoe F U ν ρ := by
  obtain ⟨ν₀, l, ρ, B, δ, θ, K⟩ := exists_bcst
  have hδ := K.hδ
  have hθ := K.hθ
  choose! s T using fun ω (H : Prw ω) => tw_ex K H
  obtain ⟨ν, hν, hJ⟩ := Ar.box_jql (B := B) hδ hθ
  obtain ⟨ρ₀, hρ₀, hth⟩ := Ar.kf_thick (B := B) hδ hθ 0
  have hm : ∀ ω, Prw ω → s ω 0 ∈ Box B δ θ := fun ω H => (T ω H).mem 0
  have hc : ∀ ω, Prw ω → Cls (fut ω) (G (s ω 0)) (src (s ω 0)) := fun ω H => by have := (T ω H).cls 0; rwa [bk_zero] at this
  have hL : ∀ ω, Prw ω → ∃ u S, Lmt B δ θ ω (s ω 0) u S := fun ω H => by have := (T ω H).lmt 0; rwa [bk_zero] at this
  refine ⟨fun ω => G (s ω 0), fun ω => src (s ω 0), ν, min ρ ρ₀, hν, lt_min K.hρ hρ₀, fun ω H => ⟨_, ql_G hθ (hm ω H)⟩, fun ω H => nrm_G hδ (hm ω H), fun ω H => ⟨?_, ?_⟩, fun ω H => ?_, fun ω H x hx => ?_, fun ω H w hw => ?_, fun ω H ε hε => ?_, fun ω ω' H H' he => ?_, l, K.hl.1, K.hl.2, fun μ hμ => ?_⟩
  · exact (closedBall_subset_closedBall (min_le_left _ _)).trans (K.ball _ (hm ω H))
  · exact fun z hz => hth _ (hm ω H) _ (hc ω H) (cthickening_mono (min_le_right _ _) _ hz) 0 le_rfl
  · obtain ⟨X, Y, J, h1, h2, h3⟩ := hJ _ (hm ω H) _ (hc ω H)
    exact ⟨X, Y, J, h2, h3, h1⟩
  · rw [Ar.itin_eq (fut_itin ω) hx]; exact hc ω H
  · exact (T _ fun j => H _).shift K H (T ω H) hw
  · obtain ⟨m, h⟩ := lmt_cont K (s := fun ω => s ω 0) hL H hε
    exact ⟨m, fun ω' H' h1 z hz => h ω' H' h1 z (hz.trans (min_le_left _ _))⟩
  · obtain ⟨g, U, V, C, e, -⟩ := (T ω H).ch K
    obtain ⟨g', U', V', C', e', -⟩ := (T ω' H').ch K
    exact C.inj C' (by rw [e, e']; exact he)
  · obtain ⟨k₁, C, hC, h⟩ := attr K μ hμ
    refine ⟨C, hC, k₁, fun g X Y hQ hM x a hx ha n hn ω H hω => ?_⟩
    obtain ⟨u, S, L⟩ := hL ω H
    have e : wl ω n = a := funext hω
    subst e
    obtain ⟨h1, h2⟩ := h ω _ u S H.adw L n (by rwa [pc_prw H]) g X Y hQ hM x hx ha
    rw [pc_prw H] at h2
    exact ⟨h1, fun z hz => ⟨(h2 z (hz.trans (min_le_left _ _))).1, (h2 z (hz.trans (min_le_left _ _))).2⟩⟩

end MLC.Ub
