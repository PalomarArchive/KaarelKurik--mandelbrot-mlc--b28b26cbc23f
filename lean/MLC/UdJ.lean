module

public import MLC.UdI

@[expose] public section

/-! # The unstable curves of the horseshoe of the primitive types

**`exists_pfan`**: for every two-sided sequence `ω` of primitive letters, with no bound on the periods, there are holomorphic curves `s ↦ Φ m s`, `m ≥ 0`, through the maps `F (bk ω m)` of the horseshoe `PShoe` along the backward orbit of `ω`, and
numbers `t m ∈ (0, 1]`, such that `Φ m s` is the renormalization of `Φ (m + 1) (t m * s)`. So the maps of the curve have backward orbits, and since the products of the `t m` tend to `0` at an absolute exponential rate, these converge to the backward orbit of `F ω`.
All constants are absolute: the size `κ` of the disks, the size `κ'` on which the renormalization relation holds, the speed of the curves, the rate.

On the curve each class of `∂M` occurs at most once, the class of `F ω` only for `s = 0`, and all classes in a neighborhood of definite size of that class occur.

The curve `Φ m` is the limit of the returns `R_c` for the parameters `c = x_n + d_{n,m} s`, where `x_n` is the point of `M` with the letters `ω (-n), ω (1 - n), …`, and `d_{n,m}` is the diameter of the copy with the letters `ω (-n), …, ω (-m)`. -/

open Set Filter Topology Metric Function

noncomputable section
namespace MLC.Ub
open MLC.HC MLC.LitRen MLC.Tun MLC.Bd MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize
open MLC.Ar (ar ren A_mul Ret_mul tan_ext cf nm)
open MLC.Lg (Graph Idx Good)

local notation "𝕋" => Tn.TT Tn.dht

variable {J : Type} {b D θ L κ δ : ℝ} {Y : J → M} {X : ∀ j, HC.Chart (Y j) b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ} {ω : ℤ → (𝕋).P} {m n : ℕ}

/-! ## 1. The words -/

/-- the letters `ω (-n), …, ω (-m - 1)` -/
def Wd (ω : ℤ → (𝕋).P) (m n : ℕ) : List (𝕋).P := (𝕋).pre (wl ω n) (n - m)

lemma Wd_snoc (h : m ≤ n) : Wd ω m n ++ [ω (-(m : ℤ))] = (𝕋).pre (wl ω n) (n - m + 1) := by
  have e : wl ω n (n - m) = ω (-(m : ℤ)) := by rw [wl]; congr 1; push_cast [h]; ring
  rw [Wd, Fbr.pre_succ, e]

lemma Wd_succ (h : m + 1 ≤ n) : Wd ω m n = Wd ω (m + 1) n ++ [ω (-((m + 1 : ℕ) : ℤ))] := by
  rw [Wd_snoc h, Wd]; congr 1; omega

lemma fut_bk (ω : ℤ → (𝕋).P) (m : ℕ) : (𝕋).Itin (fut (bk ω m)) fun j => ω (j + 1 - m) := fut_itin (bk ω m)

lemma tau_fut (ω : ℤ → (𝕋).P) (m : ℕ) : (𝕋).τ (ω (-(m : ℤ))) (fut (bk ω m)) = fut (bk ω (m + 1)) := by
  have h1 := Ar.itin_spl (fut_bk ω m) 1 fun _ => ω (-(m : ℤ))
  have h2 : Ar.spl 1 (fun _ => ω (-(m : ℤ))) (fun j : ℕ => ω (j + 1 - m)) = fun j : ℕ => ω (j + 1 - (m + 1 : ℕ)) := funext fun j => by
    rw [Ar.spl]; split_ifs with h
    · obtain rfl : j = 0 := by omega
      congr 1; push_cast; ring
    · congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ j)]; ring
  rw [h2] at h1
  exact Ar.itin_eq (fut_bk ω (m + 1)) h1

lemma pt_par (h : m ≤ n) : HC.pt 𝕋 (Wd ω m n) (ω (-(m : ℤ))) (fut (bk ω m)) = (par ω n : ℂ) := by
  rw [HC.pt, Wd_snoc h]
  congr 1
  have h1 := Ar.itin_spl (fut_bk ω m) (n - m + 1) (wl ω n)
  have h2 : Ar.spl (n - m + 1) (wl ω n) (fun j : ℕ => ω (j + 1 - m)) = wl ω n := funext fun j => by
    rw [Ar.spl]; split_ifs with h'
    · rfl
    · rw [wl]; congr 1; push_cast [Nat.cast_sub (by omega : n - m + 1 ≤ j), h]; ring
  rw [h2] at h1
  exact Ar.itin_eq (par_itin ω n) h1

lemma per_wd (h : m ≤ n) : per 𝕋 (Wd ω m n) (ω (-(m : ℤ))) = (𝕋).lvlPeriod (wl ω n) (n - m + 1) := by
  rw [per, Wd_snoc h, Lit.lvl_eq]

/-- the diameter of the copy with the letters `ω (-n), …, ω (-m)` -/
def dg (ω : ℤ → (𝕋).P) (m n : ℕ) : ℝ := dm (Wd ω m n) (ω (-(m : ℤ)))
lemma dg_pos (ω : ℤ → (𝕋).P) (m n : ℕ) : 0 < dg ω m n := dm_pos _ _

lemma dg_le (h : m + 1 ≤ n) : dg ω m n ≤ dg ω (m + 1) n := by rw [dg, Wd_succ h]; exact dm_snoc _ _ _

lemma dg_geo {C r : ℝ} (hg : ∀ w v : List (𝕋).P, (∀ i ∈ v, ¬ (𝕋).satellite i) → diam ((𝕋).copy (w ++ v)) ≤ C * r ^ v.length * diam ((𝕋).copy w)) (H : Prw ω) {k : ℕ} (h : m + k ≤ n) : dg ω m n ≤ C * r ^ k * dg ω (m + k) n := by
  have h1 := hg ((𝕋).pre (wl ω n) (n - (m + k) + 1)) ((𝕋).pre (fun j => wl ω n (n - (m + k) + 1 + j)) k) fun i hi => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi; exact H _
  rw [← (𝕋).pre_add, ← Wd_snoc h, show n - (m + k) + 1 + k = n - m + 1 by omega, ← Wd_snoc (by omega : m ≤ n)] at h1
  have h2 : ((𝕋).pre (fun j => wl ω n (n - (m + k) + 1 + j)) k).length = k := by simp [TuningData.pre]
  rw [h2] at h1
  exact h1

lemma nrm_ret {p : ℕ} (hp : 1 ≤ p) {c : ℂ} (hA : A p c ≠ 0) : Nrm (Ret p c) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine Ar.Nrm.congr (fn_nrm isOpen_ball h0 (hR p (ball 0 1) c)) ?_
  filter_upwards [isOpen_ball.mem_nhds h0] with z hz using fn_hR hp isBounded_ball hA (subset_closure hz)

lemma cf_iter {p : ℕ} (hp : 1 ≤ p) {c : ℂ} (hA : A p c ≠ 0) : cf (f c)^[p] = A p c := by
  have h1 : AnalyticAt ℂ (Ret p c) 0 := by
    have e : Ret p c = fun z => A p c * (f c)^[p] (z / A p c) := funext fun z => Ret_apply p c z
    rw [e]
    exact (((Pseudo.f_iter_diff c p).comp (differentiable_id.div_const _)).const_mul _).analyticAt 0
  have h2 := Ar.cf_one h1 (nrm_ret hp hA)
  rw [Ret, Ar.cf_sc (inv_ne_zero hA)] at h2
  field_simp at h2; exact h2

lemma nm_iter {p : ℕ} (hp : 1 ≤ p) {c : ℂ} (hA : A p c ≠ 0) : nm (f c)^[p] = Ret p c := funext fun z => by rw [nm, cf_iter hp hA, Ret_apply]

/-! ## 2. The limits along one backward orbit -/

/-- the limits at all levels of the backward orbit of `ω` -/
structure Arm (L κ δ : ℝ) (X : ∀ j, HC.Chart (Y j) b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) (ω : ℤ → (𝕋).P) (j : ℕ → J) (φ : ℕ → ℕ) (Φ : ∀ m, ℂ → Tan (X (j m)).U) (t : ℕ → ℝ) : Prop where
  prw : Prw ω
  top : Tendsto φ atTop atTop
  lm : ∀ m, Lm L κ δ X (j m) (fun n => Wd ω m (φ n)) (fun _ => ω (-(m : ℤ))) (fun _ => fut (bk ω m)) (fut (bk ω m)) (Φ m)
  ratio : ∀ m, Tendsto (fun n => dg ω m (φ n) / dg ω (m + 1) (φ n)) atTop (𝓝 (t m))

theorem exists_arm (At : Atlas J b D θ L κ δ Y X) (H : Prw ω) : ∃ j φ Φ t, Arm L κ δ X ω j φ Φ t := by
  obtain ⟨-, -, -, -, hκ, hδ⟩ := At.pos
  obtain ⟨φ₁, j, h1, h2⟩ := chart_fam At (ι := ℕ) (w := fun m n => Wd ω m n) (i := fun m _ => ω (-(m : ℤ))) (y := fun m _ => fut (bk ω m)) (fun m n => H _) fun m n => fut_front _
  obtain ⟨φ₂, Φ, h3, h4⟩ := lm_fam (X := X) (L := L) (δ := δ) hκ (ι := ℕ) (j := j) (w := fun m n => Wd ω m (φ₁ n)) (i := fun m _ => ω (-(m : ℤ))) (y := fun m _ => fut (bk ω m)) (y₀ := fun m => fut (bk ω m)) (fun m n => H _) h2 fun m => tendsto_const_nhds
  have ht := h1.tendsto_atTop.comp h3.tendsto_atTop
  obtain ⟨φ₃, t, h5, h6⟩ := diag_cpt (X := fun _ : ℕ => ℝ) (K := fun _ => Icc 0 1) (fun _ => isCompact_Icc) (f := fun n m => dg ω m (φ₁ (φ₂ n)) / dg ω (m + 1) (φ₁ (φ₂ n))) fun m => by
    filter_upwards [ht.eventually_ge_atTop (m + 1)] with n hn
    exact ⟨(div_pos (dg_pos _ _ _) (dg_pos _ _ _)).le, (div_le_one (dg_pos _ _ _)).2 (dg_le hn)⟩
  refine ⟨j, fun n => φ₁ (φ₂ (φ₃ n)), Φ, t, H, ht.comp h5.tendsto_atTop, fun m => ⟨fun _ => H _, h5.tendsto_atTop.eventually (h4 m).fit, tendsto_const_nhds, fun s hs => ((h4 m).cv s hs).comp h5.tendsto_atTop⟩, fun m => (h6 m).2⟩

namespace Arm
variable {j : ℕ → J} {φ : ℕ → ℕ} {Φ : ∀ m, ℂ → Tan (X (j m)).U} {t : ℕ → ℝ} (R : Arm L κ δ X ω j φ Φ t)
include R

lemma t_mem (m : ℕ) : t m ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto (R.ratio m) (by
  filter_upwards [R.top.eventually_ge_atTop (m + 1)] with n hn
  exact ⟨(div_pos (dg_pos _ _ _) (dg_pos _ _ _)).le, (div_le_one (dg_pos _ _ _)).2 (dg_le hn)⟩)

lemma prod_lim (m k : ℕ) : Tendsto (fun n => dg ω m (φ n) / dg ω (m + k) (φ n)) atTop (𝓝 (∏ i ∈ Finset.range k, t (m + i))) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, add_zero]
    exact tendsto_const_nhds.congr fun n => (div_self (dg_pos _ _ _).ne').symm
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine (ih.mul (R.ratio (m + k))).congr fun n => ?_
    rw [div_mul_div_cancel₀ (dg_pos _ _ _).ne', add_assoc]

lemma prod_le {C r : ℝ} (hg : ∀ w v : List (𝕋).P, (∀ i ∈ v, ¬ (𝕋).satellite i) → diam ((𝕋).copy (w ++ v)) ≤ C * r ^ v.length * diam ((𝕋).copy w)) (m k : ℕ) : ∏ i ∈ Finset.range k, t (m + i) ≤ C * r ^ k :=
  le_of_tendsto (R.prod_lim m k) (by
    filter_upwards [R.top.eventually_ge_atTop (m + k)] with n hn
    rw [div_le_iff₀ (dg_pos _ _ _)]; exact dg_geo hg R.prw hn)

lemma t_ball {s : ℂ} {κ' : ℝ} (m : ℕ) (hs : s ∈ ball (0 : ℂ) κ') : (t m : ℂ) * s ∈ ball (0 : ℂ) κ' := by
  have h := R.t_mem m
  rw [mem_ball_zero_iff] at hs ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans_lt hs

/-- **the renormalization relation** -/
theorem ren_rel {κ₂ ρ₂ m₀ : ℝ} (hκ₂ : κ₂ ≤ κ) (hρ₂ : 0 < ρ₂) (hm₀ : 0 < m₀)
    (hst : ∀ (w : List (𝕋).P) (i' i : (𝕋).P) (y : M) (j j' : J), Fit L κ δ X j (w ++ [i']) i y → Fit L κ δ X j' w i' ((𝕋).τ i y) → ∀ s ∈ ball (0 : ℂ) κ₂,
      m₀ ≤ ‖ar ((𝕋).period i) (Ret (per 𝕋 w i') (cp (w ++ [i']) i y s))‖ ∧ ∀ z ∈ ball (0 : ℂ) ρ₂, ∀ k ≤ (𝕋).period i,
        (Ret (per 𝕋 w i') (cp (w ++ [i']) i y s))^[k] (z / ar ((𝕋).period i) (Ret (per 𝕋 w i') (cp (w ++ [i']) i y s))) ∈
          cs (fn (hR (per 𝕋 w i') (X j').U (cp (w ++ [i']) i y s))) (X j').U (X j').Q)
    (m : ℕ) {s : ℂ} (hs : s ∈ ball (0 : ℂ) κ₂) :
    m₀ ≤ ‖ar ((𝕋).period (ω (-(m : ℤ)))) (fn (Φ (m + 1) (t m * s)))‖ ∧ ∀ z ∈ ball (0 : ℂ) ρ₂,
      (∀ k < (𝕋).period (ω (-(m : ℤ))), (fn (Φ (m + 1) (t m * s)))^[k] (z / ar ((𝕋).period (ω (-(m : ℤ)))) (fn (Φ (m + 1) (t m * s)))) ∈ cs (fn (Φ (m + 1) (t m * s))) (X (j (m + 1))).U (X (j (m + 1))).Q) ∧
      (z ∈ (X (j m)).U → fn (Φ m s) z = ren ((𝕋).period (ω (-(m : ℤ)))) (fn (Φ (m + 1) (t m * s))) z) := by
  set q := (𝕋).period (ω (-(m : ℤ))) with hq
  have hq2 : 2 ≤ q := (𝕋).two_le_period _
  set j' := j (m + 1) with hj'
  set w' : ℕ → List (𝕋).P := fun n => Wd ω (m + 1) (φ n) with hw'
  set i' : (𝕋).P := ω (-((m + 1 : ℕ) : ℤ)) with hi'
  set p' : ℕ → ℕ := fun n => per 𝕋 (w' n) i' with hp'
  have hs' : s ∈ ball (0 : ℂ) κ := ball_subset_ball hκ₂ hs
  have hts : (t m : ℂ) * s ∈ ball (0 : ℂ) κ := R.t_ball m hs'
  set c : ℕ → ℂ := fun n => cp (Wd ω m (φ n)) (ω (-(m : ℤ))) (fut (bk ω m)) s with hc
  set sn : ℕ → ℂ := fun n => ((dg ω m (φ n) / dg ω (m + 1) (φ n) : ℝ) : ℂ) * s with hsn
  have hsl : Tendsto sn atTop (𝓝 (t m * s)) := ((Complex.continuous_ofReal.tendsto _).comp (R.ratio m)).mul_const s
  have h1 := R.lm (m + 1)
  have h0 := R.lm m
  have hN := R.top.eventually_ge_atTop (m + 1)
  -- the two coordinates
  have ec : ∀ᶠ n in atTop, c n = cp (w' n) i' (fut (bk ω (m + 1))) (sn n) := by
    filter_upwards [hN] with n hn
    simp only [hc, hsn, hw', hi']
    rw [cp, cp, pt_par (by omega : m ≤ φ n), pt_par hn, add_right_inj]
    have e1 : dm (Wd ω m (φ n)) (ω (-(m : ℤ))) = dg ω m (φ n) := rfl
    have e2 : dm (Wd ω (m + 1) (φ n)) (ω (-((m + 1 : ℕ) : ℤ))) = dg ω (m + 1) (φ n) := rfl
    have e3 : (dg ω (m + 1) (φ n) : ℂ) ≠ 0 := by exact_mod_cast (dg_pos _ _ _).ne'
    rw [e1, e2]; push_cast; field_simp
  set G' := Φ (m + 1) (t m * s) with hG'
  have hl' : Tendsto (fun n => hR (p' n) (X j').U (c n)) atTop (𝓝 G') := (h1.at_ hts hsl).congr' (by filter_upwards [ec] with n hn; rw [hn]; rfl)
  -- the statement `stay` at the levels
  have hsnb : ∀ᶠ n in atTop, sn n ∈ ball (0 : ℂ) κ := hsl.eventually (isOpen_ball.mem_nhds hts)
  have hA' : ∀ᶠ n in atTop, A (p' n) (c n) ≠ 0 ∧ hR (p' n) (X j').U (c n) ∈ (X j').W := by
    filter_upwards [h1.fit, ec, hsnb] with n n1 n2 n3
    rw [n2]; exact ⟨(n1.oo n3).1, n1.memW n3⟩
  set α : ℕ → ℂ := fun n => ar q (Ret (p' n) (c n)) with hα
  have hstay : ∀ᶠ n in atTop, m₀ ≤ ‖α n‖ ∧ ∀ z ∈ ball (0 : ℂ) ρ₂, ∀ k ≤ q, (Ret (p' n) (c n))^[k] (z / α n) ∈ cs (fn (hR (p' n) (X j').U (c n))) (X j').U (X j').Q := by
    filter_upwards [h0.fit, h1.fit, hN] with n n1 n2 n3
    rw [Wd_succ n3] at n1
    rw [← tau_fut] at n2
    have := hst (w' n) i' (ω (-(m : ℤ))) (fut (bk ω m)) (j m) j' n1 n2 s hs
    rw [← Wd_succ n3] at this
    exact this
  have hUo := (X j').E.openU
  have hTU : (X j').T ⊆ (X j').U := (X j').E.subT.trans (X j').E.QU'
  have C : Ar.Cv (fun n => Ret (p' n) (c n)) (fn G') (X j').U := Ar.tan_cv hUo hl' (hA'.mono fun n hn w hw => (fn_hR (per_pos _ _) (X j').E.bdd hn.1 (subset_closure hw)).symm)
  have hG'W : G' ∈ (X j').W := h1.memW hts
  -- limits of orbits
  have orb : ∀ {v : ℕ → ℂ} {v₀ : ℂ}, Tendsto v atTop (𝓝 v₀) → (∀ᶠ n in atTop, ∀ k ≤ q, (Ret (p' n) (c n))^[k] (v n) ∈ cs (fn (hR (p' n) (X j').U (c n))) (X j').U (X j').Q) → ∀ k ≤ q, (fn G')^[k] v₀ ∈ (X j').T := fun {v v₀} hv hvo k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      refine (X j').E.compT.isClosed.mem_of_tendsto (C.orb hv k fun i hi => hTU (ih i hi (by omega))) ?_
      filter_upwards [hvo, hA'] with n n1 n2 using interior_subset ((X j').E.trap _ n2.2 (subset_closure (n1 k hk)))
  have o0 := orb (v := fun _ => 0) (v₀ := 0) tendsto_const_nhds (hstay.mono fun n hn k hk => by have := hn.2 0 (mem_ball_self hρ₂) k hk; rwa [zero_div] at this)
  have hαl : Tendsto α atTop (𝓝 (ar q (fn G'))) := C.ar (fun k hk => hTU (o0 k hk.le)) (by omega)
  have hαm : m₀ ≤ ‖ar q (fn G')‖ := ge_of_tendsto hαl.norm (hstay.mono fun n hn => hn.1)
  have hα0 : ar q (fn G') ≠ 0 := norm_pos_iff.1 (hm₀.trans_le hαm)
  have oz : ∀ z ∈ ball (0 : ℂ) ρ₂, ∀ k ≤ q, (fn G')^[k] (z / ar q (fn G')) ∈ (X j').T := fun z hz =>
    orb (v := fun n => z / α n) (tendsto_const_nhds.div hαl hα0) (hstay.mono fun n hn => hn.2 z hz)
  refine ⟨hαm, fun z hz => ⟨fun k hk => ?_, fun hzU => ?_⟩⟩
  · refine (X j').E.full_lim (X j').zeroU (hA'.mono fun n hn => hn.2) hG'W hl' (C.orb (v := fun n => z / α n) (tendsto_const_nhds.div hαl hα0) k fun i hi => hTU (oz z hz i (by omega))) (hTU (oz z hz k hk.le)) (hstay.mono fun n hn => hn.2 z hz k hk.le) ?_
    rw [← iterate_succ_apply' (fn G')]; exact (X j').E.subT (oz z hz (k + 1) hk)
  · have C' := C.ren (by omega : 0 < q) (fun k hk => hTU (o0 k hk.le)) hα0 isOpen_ball fun z hz k hk => hTU (oz z hz k hk.le)
    refine tendsto_nhds_unique (Lg.eval_lim (X (j m)).E.openU (h0.cv s hs') hzU tendsto_const_nhds) ((C'.at (tendsto_const_nhds (x := z)) hz).congr' ?_)
    filter_upwards [hA', hstay, h0.fit, hN] with n n1 n2 n3 n4
    have e1 := n3.fn_eq hs' (subset_closure hzU)
    refine Eq.trans ?_ e1.symm
    have e2 : per 𝕋 (Wd ω m (φ n)) (ω (-(m : ℤ))) = p' n * q := by rw [Wd_succ n4, per_snoc]
    rw [e2, ← Ret_mul (per_pos _ _) (by omega) n1.1 (norm_pos_iff.1 (hm₀.trans_le n2.1))]

end Arm

/-! ## 3. The speed of the curves -/

/-- bounds for the speed of a bounded holomorphic curve near a point with a lower bound for the derivative -/
lemma bilip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {κ C a : ℝ} (hκ : 0 < κ) (hC : 0 < C) (ha : 0 < a) {Φ : ℂ → E} (h : DifferentiableOn ℂ Φ (ball 0 κ)) (hb : ∀ s ∈ ball (0 : ℂ) κ, ‖Φ s‖ ≤ C) (hd : a ≤ ‖deriv Φ 0‖) :
    ∀ s ∈ ball (0 : ℂ) (min (κ / 2) (a * κ ^ 2 / (16 * C))), ∀ s' ∈ ball (0 : ℂ) (min (κ / 2) (a * κ ^ 2 / (16 * C))), a / 2 * ‖s - s'‖ ≤ ‖Φ s - Φ s'‖ ∧ ‖Φ s - Φ s'‖ ≤ 2 * C / κ * ‖s - s'‖ := by
  have h2 : ball (0 : ℂ) (κ / 2) ⊆ ball 0 κ := ball_subset_ball (by linarith)
  have hdi : ∀ s ∈ ball (0 : ℂ) (κ / 2), DifferentiableAt ℂ Φ s := fun s hs => h.differentiableAt (isOpen_ball.mem_nhds (h2 hs))
  have h3 : ∀ s ∈ ball (0 : ℂ) (κ / 2), ‖deriv Φ s‖ ≤ 2 * C / κ := fun s hs => by
    have hsub : closedBall s (κ / 2) ⊆ ball 0 κ := fun v hv => by
      rw [mem_closedBall] at hv; rw [mem_ball] at hs ⊢; linarith [dist_triangle v s 0]
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hκ) ((h.mono hsub).diffContOnCl_ball subset_rfl) fun v hv => hb v (hsub (sphere_subset_closedBall hv))
    refine this.trans (le_of_eq ?_); field_simp
  have hdd : DifferentiableOn ℂ (deriv Φ) (ball 0 (κ / 2)) := (h.deriv isOpen_ball).mono h2
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) (κ / 2) := mem_ball_self (half_pos hκ)
  have h4 : ∀ s ∈ ball (0 : ℂ) (κ / 2), ‖deriv Φ s - deriv Φ 0‖ ≤ 8 * C / κ ^ 2 * ‖s‖ := fun s hs => by
    have h5 : MapsTo (deriv Φ) (ball 0 (κ / 2)) (closedBall (deriv Φ 0) (4 * C / κ)) := fun u hu => by
      rw [mem_closedBall, dist_eq_norm]
      refine (norm_sub_le _ _).trans ((add_le_add (h3 u hu) (h3 0 h00)).trans (le_of_eq ?_)); ring
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdd h5 hs
    rw [dist_eq_norm, dist_zero_right] at this
    refine this.trans (le_of_eq ?_); field_simp; ring
  intro s hs s' hs'
  have hs1 := ball_subset_ball (min_le_left _ _) hs
  have hs1' := ball_subset_ball (min_le_left _ _) hs'
  refine ⟨?_, (convex_ball (0 : ℂ) (κ / 2)).norm_image_sub_le_of_norm_deriv_le hdi h3 hs1' hs1⟩
  have h6 : ‖(Φ s - s • deriv Φ 0) - (Φ s' - s' • deriv Φ 0)‖ ≤ a / 2 * ‖s - s'‖ := by
    refine (convex_ball (0 : ℂ) (min (κ / 2) (a * κ ^ 2 / (16 * C)))).norm_image_sub_le_of_norm_deriv_le (f := fun s => Φ s - s • deriv Φ 0) (fun u hu => (hdi u (ball_subset_ball (min_le_left _ _) hu)).sub (differentiableAt_id.smul_const _)) (fun u hu => ?_) hs' hs
    have hu1 := ball_subset_ball (min_le_left _ _) hu
    have e : deriv (fun s => Φ s - s • deriv Φ 0) u = deriv Φ u - deriv Φ 0 := by
      have := ((hdi u hu1).hasDerivAt.sub ((hasDerivAt_id u).smul_const (deriv Φ 0))).deriv
      rw [one_smul] at this; exact this
    rw [e]
    refine (h4 u hu1).trans ?_
    calc 8 * C / κ ^ 2 * ‖u‖ ≤ 8 * C / κ ^ 2 * (a * κ ^ 2 / (16 * C)) := by gcongr; exact ((mem_ball_zero_iff.1 hu).trans_le (min_le_right _ _)).le
      _ = a / 2 := by field_simp; norm_num
  have e : (s - s') • deriv Φ 0 = (Φ s - Φ s') - ((Φ s - s • deriv Φ 0) - (Φ s' - s' • deriv Φ 0)) := by rw [sub_smul]; abel
  have h7 : ‖s - s'‖ * a ≤ ‖Φ s - Φ s'‖ + a / 2 * ‖s - s'‖ := by
    calc ‖s - s'‖ * a ≤ ‖(s - s') • deriv Φ 0‖ := by rw [norm_smul]; gcongr
      _ ≤ _ := by rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  linarith

/-! ## 4. The curves -/

/-- **Unstable curves along the backward orbit of `ω`**: `Φ m` is a holomorphic curve of quadratic-like maps through the map `F (bk ω m)` of the horseshoe, whose class has the letters `ω (1 - m), ω (2 - m), …`, and `Φ m s` is the renormalization of `Φ (m + 1) (t m * s)`, of
the type `ω (-m)`. The restrictions are `Φ m s : S m s → Q m`, in the domain `V m`. -/
structure PFan (F : (ℤ → (𝕋).P) → ℂ → ℂ) (κ κ' ρ a A L δ C r : ℝ) (ω : ℤ → (𝕋).P) (V Q : ℕ → Set ℂ) (S : ℕ → ℂ → Set ℂ) (Φ : ℕ → ℂ → ℂ → ℂ) (t : ℕ → ℝ) : Prop where
  op : ∀ m : ℕ, IsOpen (V m) ∧ IsPreconnected (V m) ∧ closedBall 0 ρ ⊆ V m
  /-- the maps are holomorphic, bounded, and normalized: `Φ m s z = Φ m s 0 + z² + O(z³)` -/
  nrm : ∀ m : ℕ, ∀ s ∈ ball (0 : ℂ) κ, DifferentiableOn ℂ (Φ m s) (V m) ∧ Nrm (Φ m s) ∧ ∀ z ∈ V m, ‖Φ m s z‖ ≤ L
  hol : ∀ m : ℕ, ∀ z ∈ V m, DifferentiableOn ℂ (fun s => Φ m s z) (ball 0 κ)
  /-- the curve goes through the horseshoe -/
  zero : ∀ m : ℕ, ∀ z, ‖z‖ ≤ ρ → Φ m 0 z = F (bk ω m) z
  ql : ∀ m : ℕ, ∀ s ∈ ball (0 : ℂ) κ, QL (Φ m s) (S m s) (Q m) ∧ S m s ⊆ V m
  /-- the class of the map of the horseshoe occurs only at that map -/
  cls : ∀ m : ℕ, ∀ x : M, (𝕋).Itin x (fun j => ω (j + 1 - m)) → ∀ s ∈ ball (0 : ℂ) κ, (Cls x (Φ m s) (S m s) ↔ s = 0)
  /-- each class in `∂M` occurs at most once -/
  one : ∀ m : ℕ, ∀ x : M, (x : ℂ) ∈ frontier M → ∀ s ∈ ball (0 : ℂ) κ, ∀ s' ∈ ball (0 : ℂ) κ, Cls x (Φ m s) (S m s) → Cls x (Φ m s') (S m s') → s = s'
  /-- all classes in a neighborhood of definite size occur -/
  near : ∀ m : ℕ, ∀ x : M, (𝕋).Itin x (fun j => ω (j + 1 - m)) → ∀ x' : M, dist x' x < δ → ∃ s, ‖s‖ ≤ κ / 2 ∧ Cls x' (Φ m s) (S m s)
  /-- the speed of the curves is bounded above and below -/
  up : ∀ m : ℕ, ∀ s ∈ ball (0 : ℂ) κ', ∀ s' ∈ ball (0 : ℂ) κ', ∀ z ∈ V m, ‖Φ m s z - Φ m s' z‖ ≤ A * ‖s - s'‖
  low : ∀ m : ℕ, ∀ s ∈ ball (0 : ℂ) κ', ∀ s' ∈ ball (0 : ℂ) κ', ∀ c, (∀ z ∈ V m, ‖Φ m s z - Φ m s' z‖ ≤ c) → a * ‖s - s'‖ ≤ c
  rat : ∀ m : ℕ, 0 < t m ∧ t m ≤ 1
  /-- **backward orbits converge exponentially** -/
  exp : ∀ m k : ℕ, ∏ i ∈ Finset.range k, t (m + i) ≤ C * r ^ k
  /-- **the renormalization** -/
  ren : ∀ m : ℕ, ∀ s ∈ ball (0 : ℂ) κ', ar ((𝕋).period (ω (-(m : ℤ)))) (Φ (m + 1) (t m * s)) ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) ρ,
    (∀ k < (𝕋).period (ω (-(m : ℤ))), (Φ (m + 1) (t m * s))^[k] (z / ar ((𝕋).period (ω (-(m : ℤ)))) (Φ (m + 1) (t m * s))) ∈ S (m + 1) (t m * s)) ∧
    Φ m s z = Ar.ren ((𝕋).period (ω (-(m : ℤ)))) (Φ (m + 1) (t m * s)) z

/-- **The unstable curves of the horseshoe of the primitive types, with no bound on the periods, and with absolute constants.** -/
theorem exists_pfan : ∃ F U ν ρ₀, PShoe F U ν ρ₀ ∧ ∃ κ κ' ρ a A L δ C r : ℝ, (0 < κ' ∧ κ' ≤ κ ∧ 0 < ρ ∧ 0 < a ∧ 0 < A ∧ 0 < L ∧ 0 < δ ∧ 0 < C ∧ 0 < r ∧ r < 1) ∧ ∀ ω, Prw ω → ∃ V Q S Φ t, PFan F κ κ' ρ a A L δ C r ω V Q S Φ t := by
  obtain ⟨F, U, ν, ρ₀, Sh⟩ := exists_pshoe
  obtain ⟨J, b, D, θ, L, κ, δ, Y, X, At⟩ := atlas
  obtain ⟨-, -, -, hL, hκ, hδ⟩ := At.pos
  have := At.fin
  obtain ⟨a, ha, hsp⟩ := speed At
  obtain ⟨κ₂, k0, k1, ρ₂, hρ₂, m₀, hm₀, hst⟩ := stay At
  obtain ⟨C, r, hC, hr0, hr1, hg⟩ := prim_geo
  obtain ⟨r₀, hr₀, η, -, hcst⟩ := At.cst
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ j, ‖(X j).h₀‖ + (X j).r ≤ B := by
    have h1 : ∀ᶠ e : ℝ in atTop, ∀ j, ‖(X j).h₀‖ + (X j).r ≤ e := eventually_all.2 fun j => eventually_ge_atTop _
    obtain ⟨e, h2, h3⟩ := (h1.and (eventually_gt_atTop 0)).exists
    exact ⟨e, h3, h2⟩
  set κ₃ := min (κ / 2) (a * κ ^ 2 / (16 * B)) with hκ₃
  have hκ₃0 : 0 < κ₃ := by positivity
  set ρ := min (ρ₂ / 2) (min r₀ ρ₀) with hρ
  have hρ0 : 0 < ρ := by have := Sh.hρ; positivity
  have ρ1 : ρ < ρ₂ := (min_le_left _ _).trans_lt (half_lt_self hρ₂)
  have ρ2 : ρ ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have ρ3 : ρ ≤ ρ₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨F, U, ν, ρ₀, Sh, κ, min κ₂ κ₃, ρ, a / 2, 2 * B / κ, L / 2, δ, C, r, ⟨lt_min k0 hκ₃0, (min_le_left _ _).trans k1, hρ0, half_pos ha, by positivity, half_pos hL, hδ, hC, hr0, hr1⟩, fun ω H => ?_⟩
  obtain ⟨j, φ, Φ, t, R⟩ := exists_arm At H
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) κ := mem_ball_self hκ
  have hsub : ∀ m, closedBall (0 : ℂ) ρ ⊆ (X (j m)).U := fun m => (closedBall_subset_closedBall ρ2).trans (hcst (j m)).2.1
  have hfr : ∀ m : ℕ, (fut (bk ω m) : ℂ) ∈ frontier M := fun m => fut_front _
  have hx : ∀ m : ℕ, ∀ x : M, (𝕋).Itin x (fun j => ω (j + 1 - m)) → x = fut (bk ω m) := fun m x h => Ar.itin_eq (fut_bk ω m) h
  have hder : ∀ m, a ≤ ‖deriv (Φ m) 0‖ := fun m => ge_of_tendsto ((R.lm m).deriv_lim hκ).norm ((R.lm m).fit.mono fun n hn => hsp _ _ _ (H _) _ (hfr m) hn)
  have hbl := fun m => by
    have : CompleteSpace (Tan (X (j m)).U) := Lg.complete (X (j m)).E.openU (X (j m)).zeroU
    exact bilip hκ hB0 ha (R.lm m).tlu.2 (fun s hs => by
      have h1 := mem_closedBall_iff_norm.1 ((R.lm m).mem hs)
      have h2 := norm_le_norm_add_norm_sub' (Φ m s) (X (j m)).h₀
      linarith [hB (j m)]) (hder m)
  have hcl : ∀ m : ℕ, ∀ s ∈ ball (0 : ℂ) κ, ∀ x : M, (𝕋).Itin x (fun j => ω (j + 1 - m)) → (Cls x (fn (Φ m s)) (cs (fn (Φ m s)) (X (j m)).U (X (j m)).Q) ↔ s = 0) := fun m s hs x h => by
    rw [hx m x h]
    exact ⟨fun hc => (R.lm m).inj hκ hδ At (hfr m) (hfr m) hs h00 hc ((R.lm m).cls0 hκ hδ), fun e => by rw [e]; exact (R.lm m).cls0 hκ hδ⟩
  have hren := fun m s (hs : s ∈ ball (0 : ℂ) κ₂) => R.ren_rel k1 hρ₂ hm₀ hst m hs
  have hdist : ∀ m, ∀ h h' : Tan (X (j m)).U, ∀ c, (∀ z ∈ (X (j m)).U, ‖fn h z - fn h' z‖ ≤ c) → ‖h - h'‖ ≤ c := fun m h h' c hc => by
    have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 (X (j m)).zeroU)
    refine tan_dist_le hc0 fun z hz => ?_
    have h1 : ContinuousOn (fun z => ‖fn h z - fn h' z‖) (closure (X (j m)).U) := ((fn_diff h).2.sub (fn_diff h').2).norm
    exact (isClosed_Iic (a := c)).closure_subset_iff.2 (image_subset_iff.2 hc) (h1.image_closure ⟨z, hz, rfl⟩)
  have htp : ∀ m, 0 < t m := fun m => by
    refine lt_of_le_of_ne (R.t_mem m).1 fun h0 => ?_
    -- otherwise the curve is constant
    set s : ℂ := ((min κ₂ κ₃ / 2 : ℝ) : ℂ) with hs
    have hmin : 0 < min κ₂ κ₃ := lt_min k0 hκ₃0
    have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (half_pos hmin).ne'
    have hsb : s ∈ ball (0 : ℂ) (min κ₂ κ₃) := by rw [mem_ball_zero_iff, hs, Complex.norm_real, Real.norm_of_nonneg (half_pos hmin).le]; exact half_lt_self hmin
    have hsb2 := ball_subset_ball (min_le_left _ _) hsb
    have e1 : ∀ z ∈ ball (0 : ℂ) ρ, fn (Φ m s) z = fn (Φ m 0) z := fun z hz => by
      have hz' : z ∈ ball (0 : ℂ) ρ₂ := ball_subset_ball ρ1.le hz
      have hzU := hsub m (ball_subset_closedBall hz)
      rw [((hren m s hsb2).2 z hz').2 hzU, ((hren m 0 (mem_ball_self k0)).2 z hz').2 hzU, ← h0]; simp
    have e2 : EqOn (fn (Φ m s)) (fn (Φ m 0)) (X (j m)).U := ((fn_diff _).1.analyticOnNhd (X (j m)).E.openU).eqOn_of_preconnected_of_eventuallyEq ((fn_diff _).1.analyticOnNhd (X (j m)).E.openU) (X (j m)).E.conn (X (j m)).zeroU
      (by filter_upwards [ball_mem_nhds (0 : ℂ) hρ0] with z hz using e1 z hz)
    have e3 := hdist m (Φ m s) (Φ m 0) 0 fun z hz => by rw [e2 hz, sub_self, norm_zero]
    have e4 := (hbl m s (ball_subset_ball (min_le_right _ _) hsb) 0 (mem_ball_self hκ₃0)).1
    rw [sub_zero] at e4
    have : 0 < a / 2 * ‖s‖ := by have := norm_pos_iff.2 hs0; positivity
    linarith
  refine ⟨fun m => (X (j m)).U, fun m => (X (j m)).Q, fun m s => cs (fn (Φ m s)) (X (j m)).U (X (j m)).Q, fun m s => fn (Φ m s), t, ?_⟩
  refine ⟨fun m => ⟨(X (j m)).E.openU, (X (j m)).E.conn, hsub m⟩, fun m s hs => ⟨(fn_diff _).1, fn_nrm (X (j m)).E.openU (X (j m)).zeroU _, fun z hz => ?_⟩, fun m z hz => Ar.fn_curve (R.lm m).tlu.2 (subset_closure hz), fun m z hz => ?_,
    fun m s hs => ⟨(R.lm m).ql hs, fun z hz => (cs_subset _ _ _ hz).1⟩, fun m x h s hs => hcl m s hs x h, fun m x h s hs s' hs' h1 h2 => (R.lm m).inj hκ hδ At (hfr m) h hs hs' h1 h2, fun m x h x' hd => ?_, fun m s hs s' hs' z hz => ?_, fun m s hs s' hs' c hc => ?_,
    fun m => ⟨htp m, (R.t_mem m).2⟩, R.prod_le hg, fun m s hs => ?_⟩
  · refine le_of_tendsto (Lg.eval_lim (X (j m)).E.openU ((R.lm m).cv s hs) hz tendsto_const_nhds).norm ((R.lm m).fit.mono fun n hn => ?_)
    rw [hn.fn_eq hs (subset_closure hz)]
    exact ((hn.oo hs).2.2.2.1 z ((X (j m)).UUp' hz)).le
  · -- the map of the horseshoe
    obtain ⟨r', r1, r2, hrate⟩ := Sh.rate
    obtain ⟨μ₀, hμ₀, hq⟩ := quad_mod
    obtain ⟨C', hC', n₁, hrt⟩ := hrate μ₀ hμ₀
    have hzU := hsub m (mem_closedBall_zero_iff.2 hz)
    refine tendsto_nhds_unique (Lg.eval_lim (X (j m)).E.openU ((R.lm m).cv 0 h00) hzU tendsto_const_nhds) ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have htop : Tendsto (fun n => φ n - m) atTop atTop := (tendsto_sub_atTop_nat m).comp R.top
    have hz0 : Tendsto (fun n => C' * r' ^ (φ n - m)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r1.le r2).comp htop).const_mul C'
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz0
    filter_upwards [(R.lm m).fit, R.top.eventually_ge_atTop m, htop.eventually_ge_atTop n₁] with n n1 n2 n3
    obtain ⟨A₁, A₂, a1, a2, a3⟩ := hq (par ω (φ n))
    have h1 := (hrt (f (par ω (φ n))) A₁ A₂ a1 a2 (par ω (φ n)) (wl ω (φ n)) a3 (par_itin ω (φ n)) (φ n - m) n3 (bk ω m) (H.bk m) fun k => by rw [bk, wl]; congr 1; push_cast [n2]; ring).2 z (hz.trans ρ3)
    have hoo := n1.oo h00
    rw [cp_zero, pt_par n2] at hoo
    rw [n1.fn_eq h00 (subset_closure hzU), cp_zero, pt_par n2, ← nm_iter (per_pos _ _) hoo.1, per_wd n2]
    exact h1.2
  · rw [hx m x h] at hd
    obtain ⟨s, h1, h2⟩ := (R.lm m).cover hκ hd
    exact ⟨s, mem_closedBall_zero_iff.1 h1, h2⟩
  · exact (fn_sub_le _ _ (subset_closure hz)).trans (hbl m s (ball_subset_ball (min_le_right _ _) hs) s' (ball_subset_ball (min_le_right _ _) hs')).2
  · exact (hbl m s (ball_subset_ball (min_le_right _ _) hs) s' (ball_subset_ball (min_le_right _ _) hs')).1.trans (hdist m _ _ c hc)
  · obtain ⟨h1, h2⟩ := hren m s (ball_subset_ball (min_le_left _ _) hs)
    exact ⟨norm_pos_iff.1 (hm₀.trans_le h1), fun z hz => ⟨(h2 z (ball_subset_ball ρ1.le hz)).1, (h2 z (ball_subset_ball ρ1.le hz)).2 (hsub m (ball_subset_closedBall hz))⟩⟩

end MLC.Ub
