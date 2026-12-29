module

public import MLC.ArR

@[expose] public section

/-! # The levels of a parameter, with one nesting depth

* `Lv`: the levels `R 0, R 1, …` of an infinitely renormalizable parameter, as normalized maps in one box, with classes, letters and nesting;
* `exists_lv`: they exist, with one box for all parameters of type `≤ b`;
* `deep`: **there is `n₀` such that the points that stay `n₀` steps in the source of level `L + 1` stay `b` steps in that of level `L`**. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

/-- the levels of a parameter of type `≤ b` -/
structure Lv (b : ℕ) (B δ θ : ℝ) (R : ℕ → ℂ → ℂ) (S : ℕ → Co) (d : ℕ → M) (i : ℕ → (𝕋).P) : Prop where
  box : ∀ L, S L ∈ Box B δ θ
  eq : ∀ L, EqOn (G (S L)) (R L) (src (S L))
  cls : ∀ L, Cls (d L) (G (S L)) (src (S L))
  diff : ∀ L, Differentiable ℂ (R L)
  per : ∀ L, (𝕋).period (i L) ≤ b
  ne : ∀ L, ar ((𝕋).period (i L)) (R L) ≠ 0
  link : ∀ L, R (L + 1) = ren ((𝕋).period (i L)) (R L)
  nest : ∀ L, ∀ z ∈ Kf (G (S (L + 1))) (src (S (L + 1))), z / ar ((𝕋).period (i L)) (R L) ∈ Kf (G (S L)) (src (S L))
  dyn : ∀ L, d L = (𝕋).τ (i L) (d (L + 1))
  itin : ∀ L, (𝕋).Itin (d L) fun k => i (L + k)
  neg : ∀ L, -(G (S L) 0) ∈ Kf (G (S L)) (src (S L)) ∧ G (S L) (-(G (S L) 0)) = G (S L) (G (S L) 0)

lemma Ret_diff (p : ℕ) (c : ℂ) : Differentiable ℂ (Ret p c) := by
  have h : Ret p c = fun z => A p c * (f c)^[p] (z / A p c) := funext fun z => Ret_apply p c z
  rw [h]
  exact ((Pseudo.f_iter_diff c p).comp (differentiable_id.div_const _)).const_mul _

lemma kn_sub {b : ℕ} {c : ℂ} {L₀ : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (H : Wd.Lvm b c L₀ n t t' ρ y) (j : ℕ) : Tun.Kn c (n (j + 1)) ⊆ Tun.Kn c (n j) := by
  obtain ⟨d, n', s, s', σ, v, H', h1, h2⟩ := Fl.lvs_shift H j
  obtain ⟨N, ψ, C⟩ := Fl.lvs_conj H j h2 H'
  have := C.lvl_sub 1
  rwa [h1] at this

/-- the filled set of a level is a little set of the polynomial -/
lemma kn_box {B δ θ : ℝ} (hθ : θ < 1) {s : Co} (hs : s ∈ Box B δ θ) {n : ℕ} (hn : 1 ≤ n) {x : M} {y : M} (ha : A n x ≠ 0) (he : EqOn (G s) (Ret n x) (src s)) (hc : Cls y (G s) (src s)) (z : ℂ) :
    z ∈ Kf (G s) (src s) ↔ z / A n x ∈ Tun.Kn (x : ℂ) n := by
  set a := A n x
  have h1 : QL (sc a (G s)) (pre a (src s)) (pre a (tgt s)) := (ql_G hθ hs).sc ha
  have h2 : Cls y (sc a (G s)) (pre a (src s)) := hc.sc ha
  have h3 : EqOn (sc a (G s)) (f (x : ℂ))^[n] (pre a (src s)) := fun z hz => by
    rw [sc, he hz, Ret_apply, mul_div_cancel_left₀ _ ha, inv_mul_cancel_left₀ ha]
  have h4 := h1.congr h3
  have h5 := Kf_congr h3
  rw [Tn.kn_of hn h4 (by rw [← h5]; exact h2.1) (by rw [← h5]; exact h2.2.1), ← h5, Kf_sc ha]
  show z ∈ Kf (G s) (src s) ↔ a * (z / a) ∈ Kf (G s) (src s)
  rw [mul_div_cancel₀ _ ha]

/-- the levels of the parameter `x` of type `≤ b` with letters `l`, in the plane of `f_x` -/
structure Tw (b : ℕ) (B δ θ : ℝ) (x : M) (l : ℕ → (𝕋).P) (S : ℕ → Co) (d : ℕ → M) : Prop where
  it : (𝕋).Itin x l
  bd : ∀ k, (𝕋).period (l k) ≤ b
  lv : Lv b B δ θ (fun L => Ret ((𝕋).lvlPeriod l (L + 1)) x) S d (fun L => l (L + 1))
  ne : ∀ L, A ((𝕋).lvlPeriod l (L + 1)) x ≠ 0
  mul : ∀ L, A ((𝕋).lvlPeriod l (L + 1 + 1)) x = A ((𝕋).lvlPeriod l (L + 1)) x * ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x)
  kn : ∀ L z, z ∈ Kf (G (S L)) (src (S L)) ↔ z / A ((𝕋).lvlPeriod l (L + 1)) x ∈ Tun.Kn (x : ℂ) ((𝕋).lvlPeriod l (L + 1))
  comp : ∀ L, (𝕋).comp ((𝕋).pre l (L + 1)) (d L) = x

theorem exists_lv (b : ℕ) : ∃ B δ θ : ℝ, 0 < δ ∧ θ < 1 ∧ ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∃ (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d := by
  obtain ⟨B, δ, θ, hδ, hθ, H⟩ := levels b
  refine ⟨B, δ, θ, hδ, hθ, fun x l hl hb => ?_⟩
  obtain ⟨S, d, h, hd⟩ := H x l hl hb
  obtain ⟨t, t', ρ, y, HL, -⟩ := Mx.lvm_run hl hb
  have pos : ∀ L, 1 ≤ (𝕋).lvlPeriod l L := fun L => HL.pos L
  have hq : ∀ L, 1 ≤ (𝕋).period (l L) := fun L => (one_le_two).trans ((𝕋).two_le_period _)
  have hA : ∀ L, A ((𝕋).lvlPeriod l (L + 1)) x ≠ 0 := fun L => (h L).2.2.2.1
  have hmul : ∀ L, A ((𝕋).lvlPeriod l (L + 1 + 1)) x = A ((𝕋).lvlPeriod l (L + 1)) x * ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x) := fun L => by
    rw [(𝕋).lvlPeriod_succ l (L + 1), A_mul (pos _) (hq _) (hA L)]
  have har : ∀ L, ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x) ≠ 0 := fun L h0 => hA (L + 1) (by rw [hmul, h0, mul_zero])
  -- the filled sets
  have hK : ∀ L z, z ∈ Kf (G (S L)) (src (S L)) ↔ z / A ((𝕋).lvlPeriod l (L + 1)) x ∈ Tun.Kn (x : ℂ) ((𝕋).lvlPeriod l (L + 1)) := fun L z => by
    exact kn_box hθ (h L).1 (pos _) (hA L) (h L).2.1 (h L).2.2.1 z
  refine ⟨S, d, hl, hb, ⟨fun L => (h L).1, fun L => (h L).2.1, fun L => (h L).2.2.1, fun L => Ret_diff _ _, fun L => hb _, har, fun L => ?_, fun L z hz => ?_, hd, fun L k => ?_, fun L => ?_⟩, hA, hmul, hK, fun L => (h L).2.2.2.2.1⟩
  · show Ret ((𝕋).lvlPeriod l (L + 1 + 1)) x = _
    rw [(𝕋).lvlPeriod_succ l (L + 1), Ret_mul (pos _) (hq _) (hA L) (har L)]
  · rw [hK, div_div, mul_comm, ← hmul]
    exact kn_sub HL (L + 1) ((hK (L + 1) z).1 hz)
  · have := (h L).2.2.2.2.2 k
    simpa only [Nat.add_right_comm] using this
  · -- symmetry
    have hKn : ∀ w ∈ Tun.Kn (x : ℂ) ((𝕋).lvlPeriod l (L + 1)), -w ∈ Tun.Kn (x : ℂ) ((𝕋).lvlPeriod l (L + 1)) := by
      rintro w ⟨U, V, a1, a2, a3, a4⟩
      exact ⟨U, V, a1, a2, a3, Kf_neg (pos _) (Lit.topQL a1) a4⟩
    have h0 : G (S L) 0 ∈ Kf (G (S L)) (src (S L)) := Kf_maps (h L).2.2.1.1
    have h1 : -(G (S L) 0) ∈ Kf (G (S L)) (src (S L)) := by
      rw [hK, neg_div]; exact hKn _ ((hK L _).1 h0)
    refine ⟨h1, ?_⟩
    have e1 : -(G (S L) 0) ∈ src (S L) := h1 0
    have e2 : G (S L) 0 ∈ src (S L) := h0 0
    rw [(h L).2.1 e1, (h L).2.1 e2, Ret_apply, Ret_apply, neg_div]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (pos (L + 1))
    rw [hj, iterate_succ_apply, iterate_succ_apply]
    congr 2
    change (-_) ^ 2 + (x : ℂ) = _ ^ 2 + (x : ℂ)
    rw [neg_sq]

/-! ## 2. The scaling factor in a limit -/

variable {B δ θ : ℝ} {S : ℕ → Co} {s : Co}

/-- iterates of near points converge -/
lemma orb_fwd (hδ : 0 < δ) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (hw : w ∈ Kf (G s) (src s)) (k : ℕ) :
    Tendsto (fun n => (G (S n))^[k] (v n)) atTop (𝓝 ((G s)^[k] w)) := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    have h2 : Tendsto (fun n => G (S n) ((G (S n))^[k] (v n))) atTop (𝓝 (G s ((G s)^[k] w))) := g_lim hδ hs (box_nw hS hl) ih (hw k)
    rw [iterate_succ_apply']
    exact h2.congr fun n => (iterate_succ_apply' _ _ _).symm

lemma iter_eqOn {g R : ℂ → ℂ} {U : Set ℂ} (h : EqOn g R U) {z : ℂ} : ∀ k : ℕ, (∀ j < k, g^[j] z ∈ U) → R^[k] z = g^[k] z
  | 0, _ => rfl
  | k + 1, hk => by rw [iterate_succ_apply', iterate_succ_apply', iter_eqOn h k fun j hj => hk j (hj.trans k.lt_succ_self), h (hk k k.lt_succ_self)]

/-- the scaling factor as a product along the critical orbit -/
lemma ar_eq (hs : s ∈ Box B δ θ) (h0 : 0 ∈ Kf (G s) (src s)) {R : ℂ → ℂ} (hR : EqOn (G s) R (src s)) (q : ℕ) :
    ar q R = ∏ k ∈ Finset.range (q - 1), deriv (G s) ((G s)^[k + 1] 0) := by
  have ho : IsOpen (src s) := isOpen_unif (unif_src hs)
  have h1 : G s 0 = R 0 := hR (h0 0)
  have horb : ∀ k, (G s)^[k] (G s 0) ∈ src s := fun k => by rw [← iterate_succ_apply]; exact h0 (k + 1)
  have hRk : ∀ k, R^[k] (G s 0) = (G s)^[k] (G s 0) := fun k => iter_eqOn hR k fun j _ => horb j
  have hd : ∀ k, HasDerivAt R (deriv (G s) ((G s)^[k] (G s 0))) ((G s)^[k] (G s 0)) := fun k =>
    ((G_diff hs).differentiableAt (ho.mem_nhds (horb k))).hasDerivAt.congr_of_eventuallyEq (by filter_upwards [ho.mem_nhds (horb k)] with z hz using (hR hz).symm)
  have key : ∀ m, HasDerivAt R^[m] (∏ k ∈ Finset.range m, deriv (G s) ((G s)^[k] (G s 0))) (G s 0) := fun m => by
    induction m with
    | zero => simpa using hasDerivAt_id (G s 0)
    | succ m ih =>
      rw [iterate_succ', Finset.prod_range_succ, mul_comm]
      exact HasDerivAt.comp (h₂ := R) (h₂' := deriv (G s) ((G s)^[m] (G s 0))) _ (by rw [hRk]; exact hd m) ih
  rw [ar, ← h1, (key _).deriv]
  rfl

/-- the only critical point is `0` -/
lemma G_crit (hs : s ∈ Box B δ θ) {w : ℂ} (hw : w ∈ src s) (h0 : w ≠ 0) : deriv (G s) w ≠ 0 := by
  obtain ⟨t, ht, rfl⟩ := hw
  have ht0 : t ≠ 0 := fun h => h0 (by rw [h, (unif_src hs).zero])
  have hψ := unif_src hs; have hφ := unif_tgt hs
  have ht2 : t ^ 2 ∈ ball (0 : ℂ) 1 := sq_mem_ball ht
  have d1 := (hψ.diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  have d2 := (hφ.diff.differentiableAt (isOpen_ball.mem_nhds ht2)).hasDerivAt
  have d3 : HasDerivAt (fun u : ℂ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have d4 : HasDerivAt (ev s.2 ∘ fun u : ℂ => u ^ 2) (deriv (ev s.2) (t ^ 2) * (2 * t)) t := HasDerivAt.comp (h := fun u : ℂ => u ^ 2) t d2 d3
  have d5 := (((G_diff hs).differentiableAt ((isOpen_unif hψ).mem_nhds (mem_image_of_mem _ ht))).hasDerivAt).comp t d1
  have e : (G s ∘ ev s.1) =ᶠ[𝓝 t] (ev s.2 ∘ fun u => u ^ 2) := by filter_upwards [isOpen_ball.mem_nhds ht] with u hu using G_ev hs hu
  have h1 := (d5.congr_of_eventuallyEq e.symm).unique d4
  intro h2
  rw [h2, zero_mul] at h1
  exact mul_ne_zero (Koebe.deriv_ne_zero_of_injOn isOpen_ball hφ.diff hφ.inj ht2) (mul_ne_zero two_ne_zero ht0) h1.symm

/-- a point of a copy, not the root, is renormalizable -/
lemma ren_pt (i : (𝕋).P) {x : M} (hx : x ≠ Tun.q4) : Renorm (((𝕋).τ i x : M) : ℂ) ((𝕋).period i) := by
  obtain ⟨t, t', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht [] i
  have h1 := T.img.subset (mem_image_of_mem Subtype.val (mem_range_self x))
  have h2 := (Ck.dhRen_of_copy P h1 fun h => hx (T.inj (Subtype.ext (h.trans T.root.symm)))).renorm
  have e1 : (𝕋).wordPeriod ([] ++ [i]) = (𝕋).period i := by simp [TuningData.wordPeriod]
  rw [e1] at h2; exact h2

lemma kf_iter {g : ℂ → ℂ} {U : Set ℂ} {z : ℂ} (h : z ∈ Kf g U) (j : ℕ) : g^[j] z ∈ Kf g U := fun n => by rw [← iterate_add_apply]; exact h _

/-- the critical orbit of a map of the class of a renormalizable parameter does not come back early -/
lemma crit_ne (hθ : θ < 1) (hs : s ∈ Box B δ θ) {y : M} (hy : Cls y (G s) (src s)) {q : ℕ} (hq : Renorm (y : ℂ) q) {k : ℕ} (hk : k + 1 < q) : (G s)^[k + 1] 0 ≠ 0 := by
  obtain ⟨σ, O, D, H, H₀, -, -, o2, -, c0, -⟩ := conj_lim (g := fun _ => G s) (z := fun _ => y) (fun _ => ql_G hθ hs) (fun _ => hy) (ql_G hθ hs) hy.1 tendsto_const_nhds
    fun C h1 _ => ⟨.of_forall fun _ => h1, fun u hu => .of_forall fun _ z _ => refl_mem_uniformity hu⟩
  have h1 := push_iter c0.dyn (z := 0) (k + 1) fun j _ => o2 (show (G s)^[j] 0 ∈ _ from kf_iter hy.1 j)
  intro h2
  rw [h2, c0.zero] at h1
  exact Fbr.ren_orbit hq k.succ_pos hk (Nat.zero_le _) h1.symm

lemma arG_ne (hθ : θ < 1) (hs : s ∈ Box B δ θ) {y : M} (hy : Cls y (G s) (src s)) {q : ℕ} (hq : Renorm (y : ℂ) q) : ∏ k ∈ Finset.range (q - 1), deriv (G s) ((G s)^[k + 1] 0) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k hk => G_crit hs (hy.1 (k + 1)) (crit_ne hθ hs hy hq (by have := Finset.mem_range.1 hk; omega))

/-! ## 3. One depth -/

/-- the filled set of a level lies in that of the level above it, in the limit too -/
theorem nest_lim {q : ℕ} (hδ : 0 < δ) (hθ : θ < 1) {S S' : ℕ → Co} {s s' : Co} (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (hS' : ∀ n, S' n ∈ Box B δ θ) (hs' : s' ∈ Box B δ θ) (hl' : Tendsto S' atTop (𝓝 s'))
    {y y' : ℕ → M} {y₀ y₀' : M} (hy : Tendsto y atTop (𝓝 y₀)) (hc : ∀ n, Cls (y n) (G (S n)) (src (S n))) (hy' : Tendsto y' atTop (𝓝 y₀')) (hc' : ∀ n, Cls (y' n) (G (S' n)) (src (S' n)))
    (hq : Renorm (y₀' : ℂ) q) {a : ℕ → ℂ} (ha : ∀ n, a n = ∏ k ∈ Finset.range (q - 1), deriv (G (S' n)) ((G (S' n))^[k + 1] 0)) (hn : ∀ n, ∀ z ∈ Kf (G (S n)) (src (S n)), z / a n ∈ Kf (G (S' n)) (src (S' n))) :
    ∃ a₀ : ℂ, a₀ ≠ 0 ∧ a₀ = ∏ k ∈ Finset.range (q - 1), deriv (G s') ((G s')^[k + 1] 0) ∧ Tendsto a atTop (𝓝 a₀) ∧ ∀ z ∈ Kf (G s) (src s), z / a₀ ∈ Kf (G s') (src s') := by
  have C := limclass TnE.lyu413 hδ hθ hS hs hl hy hc
  have C' := limclass TnE.lyu413 hδ hθ hS' hs' hl' hy' hc'
  set a₀ := ∏ k ∈ Finset.range (q - 1), deriv (G s') ((G s')^[k + 1] 0) with ha₀
  have h0 : a₀ ≠ 0 := arG_ne hθ hs' C' hq
  have h1 : Tendsto a atTop (𝓝 a₀) := by
    rw [funext ha]
    exact tendsto_finsetProd _ fun k _ => box_deriv hδ hS' hs' hl' (orb_fwd hδ hS' hs' hl' tendsto_const_nhds C'.1 (k + 1)) (C'.1 (k + 1))
  refine ⟨a₀, h0, ha₀, h1, fun z hz => ?_⟩
  have hK' : TauCeti.filledHull (Kf (G s') (src s')) ⊆ Kf (G s') (src s') := ql_full (ql_G hθ hs') C'.1 (G_diff hs')
  have hKc : IsCompact (Kf (G s) (src s)) := (ql_G hθ hs).isCompact_Kf
  have e : pre a₀ (Kf (G s) (src s)) = Homeomorph.mulLeft₀ a₀ h0 ⁻¹' Kf (G s) (src s) := pre_eq h0 _
  refine hK' (TauCeti.subset_filledHull_of_frontier_subset (S := pre a₀ (Kf (G s) (src s))) ?_ ?_ (show a₀ * (z / a₀) ∈ _ by rwa [mul_div_cancel₀ _ h0]))
  · rw [e, ← Homeomorph.image_symm]; exact (hKc.image (Homeomorph.continuous _)).isBounded
  · rw [e, ← Homeomorph.preimage_frontier]
    intro w hw
    obtain ⟨φ, v, hφ, hv, hvK⟩ := box_ql_lsc hδ hθ hS hs hl hy hc (w := a₀ * w) hw
    have h2 : Tendsto (fun m => v m / a (φ m)) atTop (𝓝 w) := by
      have := hv.div (h1.comp hφ.tendsto_atTop) h0
      rwa [mul_div_cancel_left₀ _ h0] at this
    exact kf_lim (S := fun m => S' (φ m)) hδ hθ (fun m => hS' _) hs' (hl'.comp hφ.tendsto_atTop) h2 (.of_forall fun m => hn _ _ (hvK m))

/-- **one depth for all levels** -/
theorem deep (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ n₀ : ℕ, ∀ (R : ℕ → ℂ → ℂ) (S : ℕ → Co) (d : ℕ → M) (i : ℕ → (𝕋).P), Lv b B δ θ R S d i →
    ∀ L z, (∀ k < n₀, (G (S (L + 1)))^[k] z ∈ src (S (L + 1))) → ∀ j ≤ b, (G (S L))^[j] (z / ar ((𝕋).period (i L)) (R L)) ∈ src (S L) := by
  by_contra! hcon
  choose R S d i H L z hz j hj hne using hcon
  have hf : Finite {i : (𝕋).P // (𝕋).period i ≤ b} := (fin_letters b).to_subtype
  let _ : TopologicalSpace {i : (𝕋).P // (𝕋).period i ≤ b} := ⊥
  have : DiscreteTopology {i : (𝕋).P // (𝕋).period i ≤ b} := ⟨rfl⟩
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hbd : ∀ n, 1 ≤ n → z n ∈ closedBall (0 : ℂ) B := fun n hn => by
    obtain ⟨t, ht, e⟩ := src_subset ((H n).box _) (hz n 0 (by omega))
    rw [mem_closedBall_zero_iff, ← (show ev _ t = z n from e)]
    exact ((H n).box (L n + 1)).2.2.2.2.2.2.2 t (closedBall_subset_ball hθ ht)
  have hK : IsCompact (((Box B δ θ ×ˢ Box B δ θ) ×ˢ (univ : Set (M × M))) ×ˢ (closedBall (0 : ℂ) B ×ˢ (univ : Set (({i : (𝕋).P // (𝕋).period i ≤ b} × {i : (𝕋).P // (𝕋).period i ≤ b}) × Fin (b + 1))))) :=
    (((box_compact hδ hθ).prod (box_compact hδ hθ)).prod isCompact_univ).prod ((isCompact_closedBall _ _).prod isCompact_univ)
  obtain ⟨p, hp, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun n => (((S (n + 1) (L (n + 1) + 1), S (n + 1) (L (n + 1))), (d (n + 1) (L (n + 1) + 1), d (n + 1) (L (n + 1) + 1 + 1))),
    (z (n + 1), ((⟨i (n + 1) (L (n + 1)), (H _).per _⟩, ⟨i (n + 1) (L (n + 1) + 1), (H _).per _⟩), ⟨j (n + 1), by have := hj (n + 1); omega⟩))))
    fun n => ⟨⟨⟨(H _).box _, (H _).box _⟩, mem_univ _⟩, hbd _ (by omega), mem_univ _⟩
  obtain ⟨⟨⟨s, s'⟩, ⟨x₀, x₁⟩⟩, w, ⟨i₀, i₁⟩, j₀⟩ := p
  have l1 := (continuous_fst.comp (continuous_fst.comp continuous_fst)).tendsto _ |>.comp hl
  have l2 := (continuous_snd.comp (continuous_fst.comp continuous_fst)).tendsto _ |>.comp hl
  have l3 := (continuous_fst.comp (continuous_snd.comp continuous_fst)).tendsto _ |>.comp hl
  have l4 := (continuous_snd.comp (continuous_snd.comp continuous_fst)).tendsto _ |>.comp hl
  have l5 := (continuous_fst.comp continuous_snd).tendsto _ |>.comp hl
  have l6 := (continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).tendsto _ |>.comp hl
  have l7 := (continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).tendsto _ |>.comp hl
  have l8 := (continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _ |>.comp hl
  rw [nhds_discrete, tendsto_pure] at l6 l7 l8
  obtain ⟨N, hN⟩ := eventually_atTop.1 (l6.and (l7.and l8))
  have ha := tendsto_add_atTop_nat N
  -- the sequence
  set ν : ℕ → ℕ := fun k => φ (k + N) + 1 with hν
  have hνt : Tendsto ν atTop atTop := (tendsto_add_atTop_nat 1).comp (hφ.tendsto_atTop.comp ha)
  have e1 : ∀ k, i (ν k) (L (ν k)) = i₀ := fun k => congrArg Subtype.val (hN (k + N) (Nat.le_add_left _ _)).1
  have e2 : ∀ k, i (ν k) (L (ν k) + 1) = i₁ := fun k => congrArg Subtype.val (hN (k + N) (Nat.le_add_left _ _)).2.1
  have e3 : ∀ k, j (ν k) = j₀ := fun k => congrArg Fin.val (hN (k + N) (Nat.le_add_left _ _)).2.2
  have m1 : Tendsto (fun k => S (ν k) (L (ν k) + 1)) atTop (𝓝 s) := l1.comp ha
  have m2 : Tendsto (fun k => S (ν k) (L (ν k))) atTop (𝓝 s') := l2.comp ha
  have m3 : Tendsto (fun k => d (ν k) (L (ν k) + 1)) atTop (𝓝 x₀) := l3.comp ha
  have m4 : Tendsto (fun k => d (ν k) (L (ν k) + 1 + 1)) atTop (𝓝 x₁) := l4.comp ha
  have m5 : Tendsto (fun k => z (ν k)) atTop (𝓝 w) := l5.comp ha
  have hτ : ∀ i, Continuous ((𝕋).τ i) := fun i => by
    obtain ⟨t, t', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht [] i
    exact T.cont
  have hx₀ : x₀ = (𝕋).τ i₁ x₁ := tendsto_nhds_unique m3 ((((hτ i₁).tendsto _).comp m4).congr fun k => by rw [comp_apply, (H (ν k)).dyn (L (ν k) + 1), e2])
  have hx4 : x₀ ≠ Tun.q4 := fun h => (Tn.sys Tn.dht).ne_quarter i₁ x₁ (congrArg Subtype.val (hx₀.symm.trans h))
  have m6 : Tendsto (fun k => d (ν k) (L (ν k))) atTop (𝓝 ((𝕋).τ i₀ x₀)) := (((hτ i₀).tendsto _).comp m3).congr fun k => by rw [comp_apply, (H (ν k)).dyn (L (ν k)), e1]
  have hsB : s ∈ Box B δ θ := hp.1.1.1
  have hsB' : s' ∈ Box B δ θ := hp.1.1.2
  obtain ⟨a₀, a0, -, a1, a2⟩ := nest_lim hδ hθ (fun k => (H (ν k)).box _) hsB m1 (fun k => (H (ν k)).box _) hsB' m2 m3 (fun k => (H (ν k)).cls _) m6 (fun k => (H (ν k)).cls _) (ren_pt i₀ hx4)
    (a := fun k => ar ((𝕋).period (i (ν k) (L (ν k)))) (R (ν k) (L (ν k)))) (fun k => by rw [ar_eq ((H (ν k)).box _) ((H (ν k)).cls _).1 ((H (ν k)).eq _), e1]) fun k => (H (ν k)).nest _
  have hwK : w ∈ Kf (G s) (src s) := (orb_lim hδ hθ (fun k => (H (ν k)).box _) hsB m1 m5 fun k => by
    filter_upwards [hνt.eventually_gt_atTop k] with n hn using hz _ _ hn).1
  have h1 := orb_fwd hδ (fun k => (H (ν k)).box _) hsB' m2 (m5.div a1 a0) (a2 w hwK) j₀
  obtain ⟨k, hk⟩ := (src_ev hδ (fun k => (H (ν k)).box _) hsB' m2 h1 (a2 w hwK j₀)).exists
  exact hne (ν k) (by rw [e3]; exact hk)

end MLC.Ar
