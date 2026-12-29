module

public import MLC.UcE
public import MLC.QbE
public import MLC.JcG
public import MLC.QbH

@[expose] public section

/-! # Towers of limit maps for words of primitive letters

* `ff_rel`: two successive renormalizations of one polynomial, as maps in the box;
* `Twr`: a tower: the limit maps of the words `ω, bk ω 1, bk ω 2, …`, each the renormalization of the next, near the whole filled Julia set;
* `tw_ex`: towers exist;
* `Twr.esc`: the scales of the levels tend to infinity. The filled set of the next level is never in a neighborhood of definite size of the filled set of a level, so it contains a point at a definite distance; infinitely many such points are not in a bounded set;
* `Twr.ch`: a tower is a chain in the sense of `Ar.Ch`, so its lowest germ determines everything. -/

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ub
open MLC.HC MLC.Tun
open MLC.LitRen (SameOrb)
open MLC.Ar (cf nm Wn cf_sc nm_sc box_cv ar ren Cv Rt Ch Qc)
open MLC.Mx (ModGe lvl_add)

local notation "𝕋" => Tn.TT Tn.dht

variable {ω ω' : ℤ → (𝕋).P} {n m : ℕ} {ν l ρ B δ θ : ℝ}

/-! ## 1. Two successive levels -/

lemma kn_lvl {x : M} {a : ℕ → (𝕋).P} (h : (𝕋).Itin x a) {s s' : ℕ} (hs : s < s') : Kn x ((𝕋).lvlPeriod a (s' + 1)) ⊆ Kn x ((𝕋).lvlPeriod a (s + 1)) := by
  have key : ∀ s, ∃ t t' r, Po ((𝕋).lvlPeriod a (s + 1)) t t' r ∧ (x : ℂ) ∈ Co ((𝕋).lvlPeriod a (s + 1)) t t' r ∧ (x : ℂ) ≠ r := fun s => by
    obtain ⟨d, t, t', r, τ, P, T, h1, h2, -⟩ := Mx.lvl_tuned h s
    refine ⟨t, t', r, P, by rw [← T.img]; exact ⟨x, ⟨d, h1⟩, rfl⟩, fun e => h2 (T.inj (Subtype.ext ?_))⟩
    rw [h1, T.root]; exact e
  obtain ⟨t, t', r, P, h1, h2⟩ := key s
  obtain ⟨u, u', v, P', h1', h2'⟩ := key s'
  exact Jc.kn_anti x.2 P h1 h2 P' h1' h2' (Wr.lvl_mono a (by omega))

lemma ar_cf (hδ : 0 < δ) (hθ : θ < 1) {s : Co} (hs : s ∈ Box B δ θ) (h0 : 0 ∈ Kf (G s) (src s)) {q : ℕ} (hq : 1 ≤ q) (hA : ar q (G s) ≠ 0) : ar q (G s) = cf (G s)^[q] := by
  have e2 : cf (ren q (G s)) = 1 := by
    refine Ar.cf_one ?_ (Ar.nrm_ren hδ hθ hs h0 hq hA)
    have h2 : AnalyticAt ℂ (G s)^[q] ((ar q (G s))⁻¹ * 0) := by rw [mul_zero]; exact Ar.an_iter (isOpen_unif (unif_src hs)) (G_diff hs) q fun i _ => h0 i
    exact analyticAt_const.mul (h2.comp (f := fun z => (ar q (G s))⁻¹ * z) (analyticAt_const.mul analyticAt_id))
  rw [ren, cf_sc (inv_ne_zero hA), inv_mul_eq_one₀ hA] at e2
  exact e2

/-- the word with its last `m` letters moved to the future -/
def bk (ω : ℤ → (𝕋).P) (m : ℕ) : ℤ → (𝕋).P := fun j => ω (j - m)

lemma bk_wl (h : m ≤ n) : wl (bk ω m) (n - m) = wl ω n := funext fun j => by rw [wl, wl, bk]; congr 1; push_cast [h]; ring

lemma par_eq (h : wl ω n = wl ω' m) : par ω n = par ω' m := by unfold par; congr! 3

/-- a map in the box that is the place `n` of the word `ω` -/
structure Plc (B δ θ : ℝ) (ω : ℤ → (𝕋).P) (n : ℕ) (s : Co) : Prop where
  mem : s ∈ Box B δ θ
  ne : cf (f (par ω n))^[Np ω n] ≠ 0
  eq : EqOn (G s) (FF ω n) (src s)
  cls : Cls (fut ω) (G s) (src s)
  kf : ∀ z, z ∈ Kf (G s) (src s) ↔ z / cf (f (par ω n))^[Np ω n] ∈ Kn (par ω n) (Np ω n)

lemma Np_pos (ω : ℤ → (𝕋).P) (n : ℕ) : 0 < Np ω n := Ar.lp_pos _ _

/-- the places of a word -/
theorem plc_ex (K : Bcst ν l ρ B δ θ) : ∃ P₀ : ℕ, ∀ ω : ℤ → (𝕋).P, ¬ (𝕋).satellite (ω 0) → ∀ n ≥ P₀, ∃ s, Plc B δ θ ω n s := by
  obtain ⟨μ₀, hμ₀, hq⟩ := quad_mod
  obtain ⟨P₀, hP⟩ := K.ren μ₀ hμ₀
  refine ⟨P₀, fun ω h0 n hn => ?_⟩
  obtain ⟨A, A', a1, a2, a3⟩ := hq (par ω n)
  obtain ⟨X, Y, c1, c2, c3, -⟩ := hP _ A A' a1 a2 _ _ a3 (par_itin ω n) n hn (by rw [wl, sub_self]; exact h0) (fut ω) (by
    convert fut_itin ω using 2 with j; rw [wl]; congr 1; push_cast; ring)
  obtain ⟨h1, s, hs, h2, h3, h4⟩ := K.box _ X Y c1 c2 c3.1
  refine ⟨s, hs, h1, h2, (c3.sc (inv_ne_zero h1)).transfer (by rw [h3, Kf_sc (inv_ne_zero h1)]) (isOpen_unif (unif_src hs)) (by rw [Kf_sc (inv_ne_zero h1), ← h3]; exact Kf_subset) fun z hz => ?_, fun z => ?_⟩
  · rw [← nm_eq_sc]; exact (h2 hz).symm
  · have : Kn (par ω n) (Np ω n) = Kf (f (par ω n))^[Np ω n] X := Tn.kn_of (Np_pos ω n) c1 c3.1 c3.2.1
    rw [this, h3, div_eq_inv_mul]; rfl

/-- the relation of a level `s'` to the next level `s`: `G s'` is the normalized `p`-th iterate of `G s`, near its whole filled set -/
structure Lk (p : ℕ) (s s' : Co) : Prop where
  ne : ar p (G s) ≠ 0
  nest : ∀ w ∈ Kf (G s') (src s'), w / ar p (G s) ∈ Kf (G s) (src s)
  ren : ∀ w ∈ Kf (G s') (src s'), G s' =ᶠ[𝓝 w] ren p (G s)

lemma ren_apply (p : ℕ) (g : ℂ → ℂ) (z : ℂ) : ren p g z = ar p g * g^[p] (z / ar p g) := by rw [ren, sc, inv_inv, div_eq_inv_mul]

lemma fut_front (ω : ℤ → (𝕋).P) : (fut ω : ℂ) ∈ frontier M := Ar.itin_frontier (fut_itin ω)

/-- **two successive places** -/
theorem ff_rel (hδ : 0 < δ) (hθ : θ < 1) {s s' : Co} (hs' : Plc B δ θ ω (n + 1) s') (hs : Plc B δ θ (bk ω 1) n s) : Lk ((𝕋).period (ω 0)) s s' := by
  set p := (𝕋).period (ω 0) with hp
  have hp1 : 1 ≤ p := by have := (𝕋).two_le_period (ω 0); omega
  have ew : wl (bk ω 1) n = wl ω (n + 1) := bk_wl (ω := ω) (Nat.le_add_left 1 n)
  have ex : par (bk ω 1) n = par ω (n + 1) := par_eq ew
  have eN : Np ω (n + 1) = Np (bk ω 1) n * p := by
    rw [Np, (𝕋).lvlPeriod_succ, Np, ew]
    congr 2; rw [wl, sub_self]
  set c : ℂ := (par ω (n + 1) : ℂ)
  set N := Np (bk ω 1) n
  have hne : ar p (G s) ≠ 0 := Ar.ar_ne (ql_G hθ hs.mem) hs.cls (fut_front _) p
  have hcn := hs.ne; have hcn' := hs'.ne
  rw [ex] at hcn
  rw [eN, iterate_mul] at hcn'
  have hso := isOpen_unif (unif_src hs.mem)
  have eg : EqOn (sc (cf (f c)^[N])⁻¹ (f c)^[N]) (G s) (src s) := fun z hz => by
    rw [hs.eq hz, FF, ex, nm_eq_sc]
  -- the scales
  have hA : cf ((f c)^[N])^[p] = cf (f c)^[N] * ar p (G s) := by
    have h1 : cf (G s)^[p] = cf (sc (cf (f c)^[N])⁻¹ ((f c)^[N])^[p]) := by
      refine Ar.cf_congr ?_
      filter_upwards [(Ar.wn_open hso (G_diff hs.mem) p).mem_nhds fun i _ => hs.cls.1 i] with w hw
      rw [← Ar.iter_eqOn eg.symm p fun j hj => hw j hj, sc_iterate (inv_ne_zero hcn)]; rfl
    rw [ar_cf hδ hθ hs.mem hs.cls.1 hp1 hne, h1, cf_sc (inv_ne_zero hcn), mul_inv_cancel_left₀ hcn]
  have hnest : ∀ w ∈ Kf (G s') (src s'), w / ar p (G s) ∈ Kf (G s) (src s) := fun w hw => by
    have h1 := (hs'.kf w).1 hw
    rw [eN, iterate_mul, hA] at h1
    rw [hs.kf, ex, div_div, mul_comm]
    have h2 := kn_lvl (par_itin ω (n + 1)) (Nat.lt_succ_self n)
    have h3 : (𝕋).lvlPeriod (wl ω (n + 1)) (n + 1) = N := by simp only [N, Np, ew]
    have h4 : (𝕋).lvlPeriod (wl ω (n + 1)) (n.succ + 1) = N * p := eN
    rw [h3, h4] at h2
    exact h2 h1
  refine ⟨hne, hnest, fun w hw => ?_⟩
  have hc : ContinuousAt (fun z => z / ar p (G s)) w := by fun_prop
  filter_upwards [(isOpen_unif (unif_src hs'.mem)).mem_nhds (Kf_subset hw), hc.eventually_mem ((Ar.wn_open hso (G_diff hs.mem) p).mem_nhds fun i _ => hnest w hw i)] with z hz hz2
  have h5 : (G s)^[p] (z / ar p (G s)) = cf (f c)^[N] * ((f c)^[N])^[p] (z / cf ((f c)^[N])^[p]) := by
    rw [← Ar.iter_eqOn eg.symm p fun j hj => hz2 j hj, sc_iterate (inv_ne_zero hcn), inv_inv, hA, inv_mul_eq_div, div_div, mul_comm (ar p (G s))]
  rw [hs'.eq hz, FF, eN, iterate_mul, nm, ren_apply, h5, hA]
  ring

/-! ## 2. The limit of the relation -/

/-- **no interior** for a class with an itinerary -/
theorem kf_int {g : ℂ → ℂ} {U : Set ℂ} {y : M} {a : ℕ → (𝕋).P} (hl : (𝕋).Itin y a) (h : Cls y g U) : interior (Kf g U) = ∅ := by
  obtain ⟨-, -, O, H, L, a1, a2, a3, a4, -, -, -, a8, -⟩ := h
  have h1 : interior {z | Bornology.IsBounded (range fun n : ℕ => (f (y : ℂ))^[n] z)} = ∅ := Pc.no_interior (Ar.itin_frontier hl) (Pc.deep_of_itin (Tn.sys Tn.dht) Tn.dht hl)
  have h2 : IsOpen (H '' interior (Kf g U)) := Ar.img_op a3 a4 (interior_subset.trans a2) isOpen_interior
  have h3 := interior_maximal ((image_mono interior_subset).trans a8.subset) h2
  rw [h1, subset_empty_iff, image_eq_empty] at h3
  exact h3

lemma qc_of (hθ : θ < 1) {s : Co} (hs : s ∈ Box B δ θ) {y : M} {a : ℕ → (𝕋).P} (hl : (𝕋).Itin y a) (h : Cls y (G s) (src s)) : Qc (G s) (src s) y := ⟨⟨_, ql_G hθ hs⟩, h, Bd.renPeriods_infinite₀ Ck.out hl⟩

lemma g0_ne {g : ℂ → ℂ} {U : Set ℂ} {y : M} (Q : Qc g U y) : g 0 ≠ 0 := fun h => absurd (Q.aper (m := 1) (n := 0) (by rw [iterate_one, iterate_zero, id, h])) one_ne_zero

/-- **the relation of successive levels passes to the limit** -/
theorem lk_lim (hδ : 0 < δ) (hθ : θ < 1) {S S' : ℕ → Co} {s s' : Co} (hS : ∀ k, S k ∈ Box B δ θ) (hS' : ∀ k, S' k ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hs' : s' ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (hl' : Tendsto S' atTop (𝓝 s'))
    {y y' : M} {a a' : ℕ → (𝕋).P} (hy : (𝕋).Itin y a) (hy' : (𝕋).Itin y' a') (hc : ∀ k, Cls y (G (S k)) (src (S k))) (hc' : ∀ k, Cls y' (G (S' k)) (src (S' k))) (h₀ : Cls y (G s) (src s)) (h₀' : Cls y' (G s') (src s')) {p : ℕ} (hp : 0 < p) (h : ∀ᶠ k in atTop, Lk p (S k) (S' k)) : Lk p s s' := by
  have hne : ar p (G s) ≠ 0 := Ar.ar_ne (ql_G hθ hs) h₀ (Ar.itin_frontier hy) p
  have C := box_cv hδ hS hs hl
  have C' := box_cv hδ hS' hs' hl'
  have hA := C.ar (fun j _ => h₀.1 j) hp
  have Q' := qc_of hθ hs' hy' h₀'
  -- points of the filled set are limits of points of the filled sets
  have key : ∀ w ∈ Kf (G s') (src s'), w / ar p (G s) ∈ Kf (G s) (src s) ∧ G s' w = ren p (G s) w := fun w hw => by
    have hf : w ∈ frontier (Kf (G s') (src s')) := by rw [Q'.cpt.isClosed.frontier_eq, kf_int hy' h₀', sdiff_empty]; exact hw
    obtain ⟨φ, v, h1, h2, h3⟩ := Ar.box_ql_lsc hδ hθ hS' hs' hl' tendsto_const_nhds hc' hf
    have t := h1.tendsto_atTop
    have h4 : Tendsto (fun m => v m / ar p (G (S (φ m)))) atTop (𝓝 (w / ar p (G s))) := h2.div (hA.comp t) hne
    have h5 : w / ar p (G s) ∈ Kf (G s) (src s) := Ar.kf_lim hδ hθ (S := fun m => S (φ m)) (fun m => hS _) hs (hl.comp t) h4 (by
      filter_upwards [t.eventually h] with m hm using hm.nest _ (h3 m))
    refine ⟨h5, ?_⟩
    have h6 : Tendsto (fun m => G (S' (φ m)) (v m)) atTop (𝓝 (G s' w)) := (C'.sub t).at h2 (Kf_subset hw)
    have h7 : Tendsto (fun m => ren p (G (S (φ m))) (v m)) atTop (𝓝 (ren p (G s) w)) := by
      simp only [ren_apply]
      exact (hA.comp t).mul ((C.sub t).orb h4 p fun j _ => h5 j)
    exact tendsto_nhds_unique h6 (h7.congr' (by filter_upwards [t.eventually h] with m hm using ((hm.ren _ (h3 m)).self_of_nhds).symm))
  refine ⟨hne, fun w hw => (key w hw).1, fun w hw => ?_⟩
  -- equality on a perfect set
  have a1 : AnalyticAt ℂ (G s') w := by simpa using Q'.an hw 1
  have a2 : AnalyticAt ℂ (ren p (G s)) w := by
    have h2 : AnalyticAt ℂ (G s)^[p] ((ar p (G s))⁻¹ * w) := by rw [← div_eq_inv_mul]; exact Ar.an_iter (isOpen_unif (unif_src hs)) (G_diff hs) p fun i _ => (key w hw).1 i
    exact analyticAt_const.mul (h2.comp (f := fun z => (ar p (G s))⁻¹ * z) (analyticAt_const.mul analyticAt_id))
  have hnt : (Kf (G s') (src s')).Nontrivial := ⟨0, h₀'.1, _, Ar.kf_iter h₀'.1 1, by rw [iterate_one]; exact (g0_ne Q').symm⟩
  have hacc : AccPt w (𝓟 (Kf (G s') (src s'))) := IsPreconnected.preperfect_of_nontrivial hnt h₀'.2.1.isPreconnected w hw
  refine (a1.frequently_eq_iff_eventually_eq a2).1 ((accPt_iff_frequently_nhdsNE.1 hacc).mono fun z hz => (key z hz).2)

/-! ## 3. Towers -/

/-- words of primitive letters only -/
def Prw (ω : ℤ → (𝕋).P) : Prop := ∀ j, ¬ (𝕋).satellite (ω j)

lemma Prw.adw (H : Prw ω) : Adw ω := ⟨H 0, fun k => ⟨k, le_rfl, H _⟩⟩
lemma Prw.bk (H : Prw ω) (m : ℕ) : Prw (bk ω m) := fun _ => H _

/-- **a tower**: `s 0` is the limit along the word `ω`, `s m` is the limit along the word without its last `m` letters, and `G (s m)` is the renormalization of `G (s (m + 1))` -/
structure Twr (B δ θ : ℝ) (ω : ℤ → (𝕋).P) (s : ℕ → Co) : Prop where
  mem : ∀ m, s m ∈ Box B δ θ
  cls : ∀ m, Cls (fut (bk ω m)) (G (s m)) (src (s m))
  lk : ∀ m : ℕ, Lk ((𝕋).period (ω (-m))) (s (m + 1)) (s m)
  lmt : ∀ m, ∃ u T, Lmt B δ θ (bk ω m) (s m) u T

lemma bk_zero : bk ω 0 = ω := funext fun j => by simp [bk]
lemma bk_succ : bk (bk ω m) 1 = bk ω (m + 1) := funext fun j => by rw [bk, bk, bk]; congr 1; push_cast; ring

lemma Plc.cls_bk {s : Co} (h : Plc B δ θ (bk ω m) n s) : Cls (fut (bk ω m)) (G s) (src s) := h.cls

/-- **towers exist** -/
theorem tw_ex (K : Bcst ν l ρ B δ θ) (H : Prw ω) : ∃ s, Twr B δ θ ω s := by
  have hδ := K.hδ
  have hθ := K.hθ
  obtain ⟨P₀, hP⟩ := plc_ex K
  choose T hT using fun k m : ℕ => hP (bk ω m) (H.bk m 0) (k - m + P₀) (Nat.le_add_left _ _)
  obtain ⟨s, hs, φ, hφ, hl⟩ := (isCompact_univ_pi fun _ : ℕ => (show IsCompact (Box B δ θ) from box_compact hδ hθ)).tendsto_subseq (x := T) fun k m _ => (hT k m).mem
  have ht := hφ.tendsto_atTop
  have hl' : ∀ m, Tendsto (fun k => T (φ k) m) atTop (𝓝 (s m)) := fun m => tendsto_pi_nhds.1 hl m
  have hs' : ∀ m, s m ∈ Box B δ θ := fun m => hs m (mem_univ m)
  have hc : ∀ m, Cls (fut (bk ω m)) (G (s m)) (src (s m)) := fun m => limclass TnE.lyu413 hδ hθ (fun k => (hT (φ k) m).mem) (hs' m) (hl' m) tendsto_const_nhds fun k => (hT _ _).cls
  refine ⟨s, hs', hc, fun m => ?_, fun m => ⟨fun k => φ k - m + P₀, fun k => T (φ k) m, hs' m, hc m, ?_, fun k => H _, fun k => (hT _ _).mem, fun k => (hT _ _).eq, fun k => (hT _ _).cls, hl' m⟩⟩
  · refine lk_lim hδ hθ (fun k => (hT (φ k) (m + 1)).mem) (fun k => (hT (φ k) m).mem) (hs' _) (hs' _) (hl' _) (hl' _) (fut_itin _) (fut_itin _) (fun k => (hT _ _).cls) (fun k => (hT _ _).cls) (hc _) (hc _) (two_pos.trans_le ((𝕋).two_le_period _)) ?_
    filter_upwards [ht.eventually_ge_atTop (m + 1)] with k hk
    have h1 := hT (φ k) m
    have h2 := hT (φ k) (m + 1)
    rw [show φ k - m + P₀ = (φ k - (m + 1) + P₀) + 1 by omega] at h1
    rw [← bk_succ] at h2
    have := ff_rel hδ hθ h1 h2
    rwa [show bk ω m 0 = ω (-m) by rw [bk, zero_sub]] at this
  · exact tendsto_atTop_mono (fun k => Nat.le_add_right _ _) ((tendsto_sub_atTop_nat m).comp ht)

/-! ## 4. The scales tend to infinity -/

/-- **the filled set of the next level leaves every neighborhood of the filled set of a level that is in the source** -/
theorem Lk.leave (hθ : θ < 1) {s s' : Co} (hs : s ∈ Box B δ θ) (hs' : s' ∈ Box B δ θ) {y y' : M} {a a' : ℕ → (𝕋).P} (hy : (𝕋).Itin y a) (hy' : (𝕋).Itin y' a') (h₀ : Cls y (G s) (src s)) (h₀' : Cls y' (G s') (src s'))
    {p : ℕ} (hp : 2 ≤ p) (L : Lk p s s') : ∃ v ∈ Kf (G s) (src s), ar p (G s) * v ∉ src s' := by
  by_contra! hcon
  have Q := qc_of hθ hs hy h₀
  have Q' := qc_of hθ hs' hy' h₀'
  have hne := L.ne
  set A := ar p (G s)
  set K' : Set ℂ := (fun v => A * v) '' Kf (G s) (src s) with hK'
  have hdiv : ∀ v, A * v / A = v := fun v => by rw [mul_div_cancel_left₀ _ hne]
  have hcon' : IsPreconnected K' := h₀.2.1.isPreconnected.image _ (by fun_prop)
  have hsub : K' ⊆ src s' := by rintro _ ⟨v, hv, rfl⟩; exact hcon v hv
  have h0 : (0 : ℂ) ∈ K' := ⟨0, h₀.1, mul_zero _⟩
  have hso := isOpen_unif (unif_src hs)
  have an : ∀ z ∈ K', AnalyticAt ℂ (Ar.ren p (G s)) z := by
    rintro _ ⟨v, hv, rfl⟩
    have h2 : AnalyticAt ℂ (G s)^[p] (A⁻¹ * (A * v)) := by rw [inv_mul_cancel_left₀ hne]; exact Ar.an_iter hso (G_diff hs) p fun i _ => hv i
    exact analyticAt_const.mul (h2.comp (f := fun z => A⁻¹ * z) (analyticAt_const.mul analyticAt_id))
  have he := Ar.germ_conn hcon' (fun z hz => (G_diff hs').analyticAt ((isOpen_unif (unif_src hs')).mem_nhds (hsub hz))) an h0 (L.ren 0 h₀'.1)
  -- a critical point that is not `0`
  obtain ⟨u, hu, hu0⟩ := Ar.ql_surj (ql_G hθ hs) h₀.1
  have u0 : u ≠ 0 := fun h => g0_ne Q (by rw [← h, hu0, h])
  have hd : deriv (G s)^[p] u = 0 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 + 1 := ⟨p - 2, by omega⟩
    have h1 : (G s)^[q + 1 + 1] = (G s)^[q + 1] ∘ G s := iterate_succ _ _
    have h2 : HasDerivAt (G s) (deriv (G s) u) u := ((G_diff hs).differentiableAt (hso.mem_nhds (Kf_subset hu))).hasDerivAt
    have h3 : HasDerivAt (G s) (deriv (G s) 0) 0 := ((G_diff hs).differentiableAt (hso.mem_nhds (Kf_subset h₀.1))).hasDerivAt
    have h4 : HasDerivAt (G s)^[q] (deriv (G s)^[q] (G s 0)) (G s 0) := (Ar.an_iter hso (G_diff hs) q fun i _ => Ar.kf_iter h₀.1 1 i).differentiableAt.hasDerivAt
    have h5 : HasDerivAt (G s)^[q + 1] (deriv (G s)^[q] (G s 0) * deriv (G s) 0) (G s u) := by rw [hu0, iterate_succ]; exact h4.comp 0 h3
    rw [h1, (h5.comp u h2).deriv, TnE.deriv_ql (ql_G hθ hs), mul_zero, zero_mul]
  have hd' : deriv (G s') (A * u) = 0 := by
    rw [(he _ ⟨u, hu, rfl⟩).deriv_eq]
    have h1 : Ar.ren p (G s) = fun z => A * (G s)^[p] (A⁻¹ * z) := funext fun z => by rw [ren_apply, div_eq_inv_mul]
    rw [h1, deriv_const_mul_field, deriv_comp_mul_left, inv_mul_cancel_left₀ hne, hd, smul_zero, mul_zero]
  exact mul_ne_zero hne u0 (Ar.ql_crit (ql_G hθ hs') (hcon u hu) hd')

/-- the scale of the level `m` of a tower -/
def Ax (ω : ℤ → (𝕋).P) (s : ℕ → Co) (m : ℕ) : ℂ := ∏ i ∈ Finset.range m, ar ((𝕋).period (ω (-(i : ℤ)))) (G (s (i + 1)))

lemma Ax_succ (ω : ℤ → (𝕋).P) (s : ℕ → Co) (m : ℕ) : Ax ω s (m + 1) = Ax ω s m * ar ((𝕋).period (ω (-(m : ℤ)))) (G (s (m + 1))) := Finset.prod_range_succ _ _

namespace Twr
variable {s : ℕ → Co} (T : Twr B δ θ ω s)
include T

lemma ne (m : ℕ) : Ax ω s m ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (T.lk i).ne

/-- the filled sets of the levels in the plane of the level `0` increase -/
lemma up {m n : ℕ} (h : m ≤ n) {z : ℂ} (hz : z / Ax ω s m ∈ Kf (G (s m)) (src (s m))) : z / Ax ω s n ∈ Kf (G (s n)) (src (s n)) := by
  induction n, h using Nat.le_induction with
  | base => exact hz
  | succ n _ ih => rw [Ax_succ, ← div_div]; exact (T.lk n).nest _ ih

/-- **the scales tend to infinity** -/
theorem esc (K : Bcst ν l ρ B δ θ) (R : ℝ) : ∃ m, ∀ n ≥ m, R ≤ ‖Ax ω s n‖ := by
  have hδ := K.hδ
  have hθ := K.hθ
  obtain ⟨ρ₀, hρ₀, hth⟩ := Ar.kf_thick (B := B) hδ hθ 0
  have hsrc : ∀ m, cthickening ρ₀ (Kf (G (s m)) (src (s m))) ⊆ src (s m) := fun m z hz => hth _ (T.mem m) _ (T.cls m) hz 0 le_rfl
  set b : ℝ := max B 1
  have b0 : 0 < b := lt_max_of_lt_right one_pos
  have hb : ∀ m, ∀ z ∈ Kf (G (s m)) (src (s m)), ‖z‖ ≤ b := fun m z hz => (Ar.src_bdd hθ (T.mem m) (Kf_subset hz)).trans (le_max_left _ _)
  have hbL : ∀ m z, z / Ax ω s m ∈ Kf (G (s m)) (src (s m)) → ‖z‖ ≤ b * ‖Ax ω s m‖ := fun m z hz => by
    have := hb m _ hz
    rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 (T.ne m))] at this
  -- a lower bound
  have v0 : G (s 0) 0 ≠ 0 := g0_ne (qc_of hθ (T.mem 0) (fut_itin _) (T.cls 0))
  have hv0 : ∀ m, ‖G (s 0) 0‖ / b ≤ ‖Ax ω s m‖ := fun m => by
    rw [div_le_iff₀ b0, mul_comm]
    exact hbL m _ (T.up (Nat.zero_le m) (by rw [Ax, Finset.range_zero, Finset.prod_empty, div_one]; exact Ar.kf_iter (T.cls 0).1 1))
  set α := ‖G (s 0) 0‖ / b
  have α0 : 0 < α := div_pos (norm_pos_iff.2 v0) b0
  by_contra! hcon
  have hbd : ∀ m z, z / Ax ω s m ∈ Kf (G (s m)) (src (s m)) → z ∈ closedBall (0 : ℂ) (b * R) := fun m z hz => by
    obtain ⟨n, hn, h1⟩ := hcon m
    exact mem_closedBall_zero_iff.2 ((hbL n z (T.up hn hz)).trans (mul_le_mul_of_nonneg_left h1.le b0.le))
  -- separated points
  choose v h1 h2 using fun m : ℕ => (T.lk m).leave hθ (T.mem (m + 1)) (T.mem m) (fut_itin _) (fut_itin _) (T.cls (m + 1)) (T.cls m) ((𝕋).two_le_period _)
  set q : ℕ → ℂ := fun m => Ax ω s (m + 1) * v m with hq
  have hqL : ∀ m, q m / Ax ω s (m + 1) ∈ Kf (G (s (m + 1))) (src (s (m + 1))) := fun m => by rw [hq]; dsimp only; rw [mul_div_cancel_left₀ _ (T.ne _)]; exact h1 m
  have hsep : ∀ j m, j < m → α * ρ₀ ≤ dist (q m) (q j) := fun j m hj => by
    have h3 := T.up (Nat.succ_le_of_lt hj) (hqL j)
    have h4 : ρ₀ < dist (ar ((𝕋).period (ω (-(m : ℤ)))) (G (s (m + 1))) * v m) (q j / Ax ω s m) := by
      by_contra! h
      exact h2 m (hsrc m (mem_cthickening_of_dist_le _ _ _ _ h3 h))
    have h5 : q m - q j = Ax ω s m * (ar ((𝕋).period (ω (-(m : ℤ)))) (G (s (m + 1))) * v m - q j / Ax ω s m) := by
      rw [mul_sub, mul_div_cancel₀ _ (T.ne m), ← mul_assoc, ← Ax_succ]
    rw [dist_eq_norm, h5, norm_mul]
    rw [dist_eq_norm] at h4
    exact mul_le_mul (hv0 m) h4.le hρ₀.le (norm_nonneg _)
  obtain ⟨p, -, φ, hφ, hl⟩ := (isCompact_closedBall (0 : ℂ) (b * R)).tendsto_subseq fun m => hbd (m + 1) _ (hqL m)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hl.cauchySeq (α * ρ₀) (mul_pos α0 hρ₀)
  exact absurd (hN (N + 1) (Nat.le_succ N) N le_rfl) (not_lt.2 (hsep _ _ (hφ (Nat.lt_succ_self N))))

/-- **a tower is a chain** -/
theorem ch (K : Bcst ν l ρ B δ θ) : ∃ g U V, Ch ω g U V (fun m => fut (bk ω m)) ∧ g 0 = G (s 0) ∧ U 0 = src (s 0) := by
  have hθ := K.hθ
  have hA' : ∀ m, (Ax ω s m)⁻¹ ≠ 0 := fun m => inv_ne_zero (T.ne m)
  have e0 : Ax ω s 0 = 1 := by simp [Ax]
  refine ⟨fun m => sc (Ax ω s m)⁻¹ (G (s m)), fun m => pre (Ax ω s m)⁻¹ (src (s m)), fun m => pre (Ax ω s m)⁻¹ (tgt (s m)), ⟨fun m => (ql_G hθ (T.mem m)).sc (hA' m), fun m => (T.cls m).sc (hA' m), fun m => ?_, fun m => ⟨fun w hw => ?_, fun w hw => ?_⟩, fun R => ?_⟩, ?_, ?_⟩
  · convert fut_itin (bk ω m) using 2 with j
    rw [bk]; congr 1; push_cast; ring
  · rw [Kf_sc (hA' _)] at hw ⊢
    change (Ax ω s m)⁻¹ * w ∈ Kf (G (s m)) (src (s m)) at hw
    change (Ax ω s (m + 1))⁻¹ * w ∈ Kf (G (s (m + 1))) (src (s (m + 1)))
    rw [← div_eq_inv_mul] at hw ⊢
    exact T.up (Nat.le_succ m) hw
  · rw [Kf_sc (hA' _)] at hw
    change (Ax ω s m)⁻¹ * w ∈ Kf (G (s m)) (src (s m)) at hw
    have hc : ContinuousAt (fun z => (Ax ω s m)⁻¹ * z) w := by fun_prop
    filter_upwards [hc.eventually ((T.lk m).ren _ hw)] with z hz
    rw [sc_iterate (hA' _), inv_inv, sc, inv_inv, hz, ren_apply, ← mul_assoc, ← Ax_succ]
    congr 2
    rw [Ax_succ, mul_inv, div_eq_mul_inv]; ring
  · obtain ⟨m, hm⟩ := T.esc K (|R| / ρ)
    refine ⟨m, fun n hn z hz => (ql_G hθ (T.mem n)).subset (K.ball _ (T.mem n) (mem_closedBall_zero_iff.2 ?_))⟩
    have h1 := hm n hn
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (T.ne n))]
    rw [div_le_iff₀ K.hρ] at h1
    exact ((mem_ball_zero_iff.1 hz).le.trans (le_abs_self R)).trans h1
  · funext z; simp [e0, sc]
  · ext z; simp [e0, pre]

end Twr

end MLC.Ub
