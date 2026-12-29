module

public import MLC.ArZM

@[expose] public section

/-! # Converging maps, and pairs of consecutive levels

* `Cv F g W`: `F k → g` on the open set `W`, jointly in `k` and the point; orbits, derivatives and the factors `ar` converge;
* `Pr`: two consecutive levels and what is closed under limits; `pr_lim`: the pairs are a compact family;
* `pr_deep`: one depth for all pairs; `Pr.up`;
* **`pr_near`: for maps `R` near the coarser level of a pair, points that stay `n` steps at the finer level stay `n` steps at the coarser one, for the first `b` iterates of `R`.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ}

/-! ## 1. Converging maps -/

/-- `F k → g` on `W`, jointly in `k` and the point -/
structure Cv (F : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (W : Set ℂ) : Prop where
  op : IsOpen W
  hol : DifferentiableOn ℂ g W
  ev : ∀ w ∈ W, ∃ r > 0, ball w r ⊆ W ∧ ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball w r)
  lim : ∀ w ∈ W, Ly.Jt F g w

section
variable {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {W : Set ℂ}

lemma Cv.at (C : Cv F g W) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (hw : w ∈ W) : Tendsto (fun k => F k (v k)) atTop (𝓝 (g w)) := (C.lim w hw).at tendsto_id hv

lemma Cv.sub (C : Cv F g W) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Cv (fun k => F (φ k)) g W :=
  ⟨C.op, C.hol, fun w hw => by obtain ⟨r, h1, h2, h3⟩ := C.ev w hw; exact ⟨r, h1, h2, hφ.eventually h3⟩, fun w hw => (C.lim w hw).at (hφ.comp tendsto_fst) tendsto_snd⟩

lemma Cv.mono (C : Cv F g W) {W' : Set ℂ} (h : W' ⊆ W) (ho : IsOpen W') : Cv F g W' :=
  ⟨ho, C.hol.mono h, fun w hw => by
    obtain ⟨r, h1, h2, h3⟩ := C.ev w (h hw)
    obtain ⟨r', h4, h5⟩ := Metric.isOpen_iff.1 ho w hw
    exact ⟨min r r', lt_min h1 h4, (ball_subset_ball (min_le_right _ _)).trans h5, h3.mono fun k hk => hk.mono (ball_subset_ball (min_le_left _ _))⟩, fun w hw => C.lim w (h hw)⟩

lemma Cv.orb (C : Cv F g W) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) : ∀ n, (∀ j < n, g^[j] w ∈ W) → Tendsto (fun k => (F k)^[n] (v k)) atTop (𝓝 (g^[n] w)) := fun n => by
  induction n with
  | zero => exact fun _ => hv
  | succ n ih =>
    intro h
    simp only [iterate_succ_apply']
    exact C.at (ih fun j hj => h j (by omega)) (h n (by omega))

lemma Cv.dfe (C : Cv F g W) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (hw : w ∈ W) : ∀ᶠ k in atTop, DifferentiableAt ℂ (F k) (v k) := by
  obtain ⟨r, h1, -, h3⟩ := C.ev w hw
  filter_upwards [h3, hv.eventually (ball_mem_nhds w h1)] with k k1 k2 using k1.differentiableAt (isOpen_ball.mem_nhds k2)

lemma Cv.dv (C : Cv F g W) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (hw : w ∈ W) : Tendsto (fun k => deriv (F k) (v k)) atTop (𝓝 (deriv g w)) := by
  obtain ⟨r, h1, h2, h3⟩ := C.ev w hw
  have h4' : TendstoLocallyUniformlyOn F g atTop (ball w r) := Ly.jt_loc (C.hol.continuousOn.mono h2) fun z hz => C.lim z (h2 hz)
  have h4 : TendstoLocallyUniformlyOn (fun k => deriv (F k)) (deriv g) atTop (ball w r) := h4'.deriv h3 isOpen_ball
  have h5 : ContinuousOn (deriv g) (ball w r) := ((C.hol.mono h2).deriv isOpen_ball).continuousOn
  have h6 : Tendsto v atTop (𝓝[ball w r] w) := tendsto_nhdsWithin_iff.2 ⟨hv, hv.eventually (ball_mem_nhds w h1)⟩
  exact h4.tendsto_comp (h5 w (mem_ball_self h1)) (mem_ball_self h1) h6

lemma Cv.dit (C : Cv F g W) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) : ∀ n, (∀ j < n, g^[j] w ∈ W) →
    DifferentiableAt ℂ g^[n] w ∧ (∀ᶠ k in atTop, DifferentiableAt ℂ (F k)^[n] (v k)) ∧ Tendsto (fun k => deriv (F k)^[n] (v k)) atTop (𝓝 (deriv g^[n] w)) := fun n => by
  induction n with
  | zero => exact fun _ => ⟨differentiableAt_id, .of_forall fun _ => differentiableAt_id, by simp only [iterate_zero, deriv_id]; exact tendsto_const_nhds⟩
  | succ n ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := ih fun j hj => h j (by omega)
    have hw := h n (by omega)
    have ho := C.orb hv n fun j hj => h j (by omega)
    have h4 := C.hol.differentiableAt (C.op.mem_nhds hw)
    have h5 := C.dfe ho hw
    refine ⟨by rw [iterate_succ']; exact h4.comp w h1, ?_, ?_⟩
    · filter_upwards [h2, h5] with k k1 k2
      rw [iterate_succ']; exact k2.comp _ k1
    · rw [iterate_succ', deriv_comp w h4 h1]
      refine ((C.dv ho hw).mul h3).congr' ?_
      filter_upwards [h2, h5] with k k1 k2
      rw [iterate_succ', deriv_comp _ k2 k1]

/-- the factors `ar` converge -/
lemma Cv.ar (C : Cv F g W) {q : ℕ} (h : ∀ j < q, g^[j] 0 ∈ W) (hq : 0 < q) : Tendsto (fun k => ar q (F k)) atTop (𝓝 (ar q g)) :=
  (C.dit (C.at tendsto_const_nhds (h 0 hq)) (q - 1) fun j hj => by rw [← iterate_succ_apply]; exact h (j + 1) (by omega)).2.2

lemma Cv.unif (C : Cv F g W) {E : Set ℂ} (hE : IsCompact E) (hEW : E ⊆ W) : TendstoUniformlyOn F g atTop E := by
  have h1 : TendstoLocallyUniformlyOn F g atTop W := Ly.jt_loc C.hol.continuousOn C.lim
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hE).1 (h1.mono hEW)

end

section
variable {S : ℕ → Co} {s : Co}

lemma box_cv (hδ : 0 < δ) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) : Cv (fun k => G (S k)) (G s) (src s) := by
  have ho : IsOpen (src s) := isOpen_unif (unif_src hs)
  refine ⟨ho, G_diff hs, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨r, h1, h2⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hw)
    exact ⟨r, h1, ball_subset_closedBall.trans h2, (box_cpt hδ hS hs hl _ h2 (isCompact_closedBall _ _)).1.mono fun k hk => (G_diff (hS k)).mono (ball_subset_closedBall.trans hk)⟩
  · have h1 : Tendsto (fun u : ℕ × ℂ => (S u.1, u.2)) (atTop ×ˢ 𝓝 w) (𝓝[Box B δ θ] s ×ˢ 𝓝 w) := ((box_nw hS hl).comp tendsto_fst).prodMk tendsto_snd
    have h2 := (tendsto_G hδ hs hw).comp h1
    exact h2

/-- near maps with errors tending to `0` converge -/
lemma nr_cv (hδ : 0 < δ) (hθ : θ < 1) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (h0 : 0 ∈ Kf (G s) (src s)) {R : ℕ → ℂ → ℂ} {ε : ℕ → ℝ} {r : ℕ} (hR : ∀ k, Nr r (ε k) (S k) (R k))
    (hε : Tendsto ε atTop (𝓝 0)) : Cv R (G s) (Stay (G s) (src s) r) := by
  have ho := (stay_dom (ql_G hθ hs) h0 r).1
  refine ⟨ho, (G_diff hs).mono fun z hz => hz 0 (Nat.zero_le _), fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨P, hP, Q, hQ, h2⟩ := eventually_prod_iff.1 (stay_joint hδ hS hs hl r hw)
    obtain ⟨ρ, h3, h4⟩ := Metric.mem_nhds_iff.1 (inter_mem (show {x | Q x} ∈ 𝓝 w from hQ) (ho.mem_nhds hw))
    exact ⟨ρ, h3, fun z hz => (h4 hz).2, hP.mono fun k hk => (hR k).diff.mono fun z hz => h2 hk (h4 hz).1⟩
  · have h1 := (box_cv hδ hS hs hl).lim w (hw 0 (Nat.zero_le _))
    have h2 : Tendsto (fun u : ℕ × ℂ => R u.1 u.2 - G (S u.1) u.2) (atTop ×ˢ 𝓝 w) (𝓝 0) :=
      squeeze_zero_norm' ((stay_joint hδ hS hs hl r hw).mono fun u hu => (hR u.1).near _ hu) (hε.comp tendsto_fst)
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3.congr fun u => by ring

end

/-! ## 2. Pairs of consecutive levels -/

/-- the levels `s₀`, `s₁`: `G s₁` is the renormalization of `G s₀`, letter `i`, scale `a` -/
structure Pr (b : ℕ) (B δ θ : ℝ) (i : (𝕋).P) (s₀ s₁ : Co) (y₀ y₁ : M) (a : ℂ) : Prop where
  b₀ : s₀ ∈ Box B δ θ
  b₁ : s₁ ∈ Box B δ θ
  c₀ : Cls y₀ (G s₀) (src s₀)
  c₁ : Cls y₁ (G s₁) (src s₁)
  per : (𝕋).period i ≤ b
  bty : Bty b y₁
  dyn : y₀ = (𝕋).τ i y₁
  ar : a = ar ((𝕋).period i) (G s₀)
  nest : ∀ z ∈ Kf (G s₁) (src s₁), z / a ∈ Kf (G s₀) (src s₀)
  link : ∀ z ∈ src s₁, (∀ j < (𝕋).period i, (G s₀)^[j] (z / a) ∈ src s₀) → G s₁ z = a * (G s₀)^[(𝕋).period i] (z / a)

section
variable {i : (𝕋).P} {s₀ s₁ : Co} {y₀ y₁ : M} {a : ℂ}

lemma Pr.q4 (H : Pr b B δ θ i s₀ s₁ y₀ y₁ a) : y₁ ≠ Tun.q4 := by obtain ⟨l, h, -⟩ := H.bty; exact Wd.itin_ne h

lemma Pr.ren (H : Pr b B δ θ i s₀ s₁ y₀ y₁ a) : Renorm (y₀ : ℂ) ((𝕋).period i) := by rw [H.dyn]; exact ren_pt i H.q4

lemma Pr.pos (_ : Pr b B δ θ i s₀ s₁ y₀ y₁ a) : 0 < (𝕋).period i := two_pos.trans_le ((𝕋).two_le_period i)

lemma Pr.ne (H : Pr b B δ θ i s₀ s₁ y₀ y₁ a) (hθ : θ < 1) : a ≠ 0 := by
  rw [H.ar, ar_eq H.b₀ H.c₀.1 fun _ _ => rfl]; exact arG_ne hθ H.b₀ H.c₀ H.ren

/-- two consecutive levels of a parameter are a pair -/
lemma Tw.pr {x : M} {l : ℕ → (𝕋).P} {S : ℕ → Co} {d : ℕ → M} (T : Tw b B δ θ x l S d) (L : ℕ) :
    Pr b B δ θ (l (L + 1)) (S L) (S (L + 1)) (d L) (d (L + 1)) (Ar.ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x)) where
  b₀ := T.lv.box L
  b₁ := T.lv.box _
  c₀ := T.lv.cls L
  c₁ := T.lv.cls _
  per := T.lv.per L
  bty := ⟨_, T.lv.itin (L + 1), fun k => T.lv.per _⟩
  dyn := T.lv.dyn L
  ar := by rw [ar_eq (T.lv.box L) (T.lv.cls L).1 (T.lv.eq L), ar_eq (T.lv.box L) (T.lv.cls L).1 fun _ _ => rfl]
  nest := T.lv.nest L
  link := fun z hz hj => by
    rw [T.lv.eq (L + 1) hz, T.lv.link L, Ar.ren, sc, inv_inv, ← div_eq_inv_mul, iter_eqOn (T.lv.eq L) _ hj]

/-- **the pairs are a compact family** -/
theorem pr_lim (hδ : 0 < δ) (hθ : θ < 1) {i : ℕ → (𝕋).P} {s₀ s₁ : ℕ → Co} {y₀ y₁ : ℕ → M} {a : ℕ → ℂ} (H : ∀ k, Pr b B δ θ (i k) (s₀ k) (s₁ k) (y₀ k) (y₁ k) (a k)) :
    ∃ (φ : ℕ → ℕ) (i' : (𝕋).P) (s₀' s₁' : Co) (y₀' y₁' : M) (a' : ℂ), StrictMono φ ∧ Pr b B δ θ i' s₀' s₁' y₀' y₁' a' ∧ (∀ k, i (φ k) = i') ∧ Tendsto (fun k => s₀ (φ k)) atTop (𝓝 s₀') ∧ Tendsto (fun k => s₁ (φ k)) atTop (𝓝 s₁') ∧
      Tendsto (fun k => y₀ (φ k)) atTop (𝓝 y₀') ∧ Tendsto (fun k => y₁ (φ k)) atTop (𝓝 y₁') ∧ Tendsto (fun k => a (φ k)) atTop (𝓝 a') := by
  have hf : Finite {i : (𝕋).P // (𝕋).period i ≤ b} := (fin_letters b).to_subtype
  let _ : TopologicalSpace {i : (𝕋).P // (𝕋).period i ≤ b} := ⊥
  have : DiscreteTopology {i : (𝕋).P // (𝕋).period i ≤ b} := ⟨rfl⟩
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hBc : IsCompact (Box B δ θ) := box_compact hδ hθ
  obtain ⟨⟨⟨σ₀, σ₁⟩, x₁, i'⟩, hp, φ, hφ, hl⟩ := ((hBc.prod hBc).prod (isCompact_univ (X := M × {i : (𝕋).P // (𝕋).period i ≤ b}))).tendsto_subseq (x := fun k => ((s₀ k, s₁ k), (y₁ k, ⟨i k, (H k).per⟩)))
    fun k => ⟨⟨(H k).b₀, (H k).b₁⟩, mem_univ _⟩
  have l1 := (continuous_fst.comp continuous_fst).tendsto _ |>.comp hl
  have l2 := (continuous_snd.comp continuous_fst).tendsto _ |>.comp hl
  have l3 := (continuous_fst.comp continuous_snd).tendsto _ |>.comp hl
  have l4 := (continuous_snd.comp continuous_snd).tendsto _ |>.comp hl
  rw [nhds_discrete, tendsto_pure] at l4
  obtain ⟨N, hN⟩ := eventually_atTop.1 l4
  have ha := tendsto_add_atTop_nat N
  set ν : ℕ → ℕ := fun k => φ (k + N) with hν
  have hνm : StrictMono ν := fun x y h => hφ (Nat.add_lt_add_right h N)
  have e1 : ∀ k, i (ν k) = i' := fun k => congrArg Subtype.val (hN (k + N) (Nat.le_add_left _ _))
  have m1 : Tendsto (fun k => s₀ (ν k)) atTop (𝓝 σ₀) := l1.comp ha
  have m2 : Tendsto (fun k => s₁ (ν k)) atTop (𝓝 σ₁) := l2.comp ha
  have m3 : Tendsto (fun k => y₁ (ν k)) atTop (𝓝 x₁) := l3.comp ha
  have hB : Bty b x₁ := bty_lim (fun k => (H _).bty) m3
  have hx4 : x₁ ≠ Tun.q4 := by obtain ⟨l, h, -⟩ := hB; exact Wd.itin_ne h
  have m4 : Tendsto (fun k => y₀ (ν k)) atTop (𝓝 ((𝕋).τ i' x₁)) := by
    obtain ⟨t, t', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht [] i'
    exact ((T.cont.tendsto _).comp m3).congr fun k => by rw [(H (ν k)).dyn, e1]; rfl
  obtain ⟨a₀, a0, a1, a2, a3⟩ := nest_lim hδ hθ (fun k => (H (ν k)).b₁) hp.1.2 m2 (fun k => (H (ν k)).b₀) hp.1.1 m1 m3 (fun k => (H (ν k)).c₁) m4 (fun k => (H (ν k)).c₀) (ren_pt i' hx4)
    (a := fun k => a (ν k)) (fun k => by rw [(H (ν k)).ar, ar_eq (H (ν k)).b₀ (H (ν k)).c₀.1 fun _ _ => rfl, e1]) fun k => (H (ν k)).nest
  have hc₀ := limclass TnE.lyu413 hδ hθ (fun k => (H (ν k)).b₀) hp.1.1 m1 m4 fun k => (H (ν k)).c₀
  refine ⟨ν, i', σ₀, σ₁, _, x₁, a₀, hνm, ⟨hp.1.1, hp.1.2, hc₀, limclass TnE.lyu413 hδ hθ (fun k => (H (ν k)).b₁) hp.1.2 m2 m3 fun k => (H (ν k)).c₁, i'.2, hB, rfl,
    by rw [a1, ar_eq hp.1.1 hc₀.1 fun _ _ => rfl], a3, fun z hz hj => ?_⟩, e1, m1, m2, m4, m3, a2⟩
  -- the relation
  have C₀ := box_cv hδ (fun k => (H (ν k)).b₀) hp.1.1 m1
  have C₁ := box_cv hδ (fun k => (H (ν k)).b₁) hp.1.2 m2
  have hdv : Tendsto (fun k => z / a (ν k)) atTop (𝓝 (z / a₀)) := tendsto_const_nhds.div a2 a0
  have c1 := C₁.at tendsto_const_nhds hz
  have c2 := C₀.orb hdv ((𝕋).period (i' : (𝕋).P)) hj
  refine tendsto_nhds_unique c1 ((a2.mul c2).congr' ?_)
  have h1 : ∀ᶠ k in atTop, ∀ j ∈ Finset.range ((𝕋).period (i' : (𝕋).P)), (G (s₀ (ν k)))^[j] (z / a (ν k)) ∈ src (s₀ (ν k)) := (Finset.eventually_all _).2 fun j hj' => by
    have := Finset.mem_range.1 hj'
    exact src_ev hδ (fun k => (H (ν k)).b₀) hp.1.1 m1 (C₀.orb hdv j fun m hm => hj m (by omega)) (hj j this)
  filter_upwards [h1, src_ev hδ (fun k => (H (ν k)).b₁) hp.1.2 m2 tendsto_const_nhds hz] with k k1 k2
  have := (H (ν k)).link z k2 (by rw [e1]; exact fun j hj => k1 j (Finset.mem_range.2 hj))
  rw [this, e1]

/-- **one depth for all pairs** -/
theorem pr_deep (b : ℕ) (B : ℝ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ N : ℕ, ∀ (i : (𝕋).P) (s₀ s₁ : Co) (y₀ y₁ : M) (a : ℂ), Pr b B δ θ i s₀ s₁ y₀ y₁ a → ∀ z ∈ Stay (G s₁) (src s₁) N, ∀ j ≤ b, (G s₀)^[j] (z / a) ∈ src s₀ := by
  by_contra! hcon
  choose i s₀ s₁ y₀ y₁ a H z hz j hj hne using hcon
  obtain ⟨φ, i', σ₀, σ₁, x₀, x₁, α, hφ, P, -, l1, l2, -, -, l3⟩ := pr_lim hδ hθ H
  have hzB : ∀ k, z k ∈ closedBall (0 : ℂ) B := fun k => mem_closedBall_zero_iff.2 (src_bdd hθ (H k).b₁ (hz k 0 (Nat.zero_le _)))
  obtain ⟨⟨w, j'⟩, -, ψ, hψ, hw⟩ := ((isCompact_closedBall (0 : ℂ) B).prod (isCompact_univ (X := Fin (b + 1)))).tendsto_subseq (x := fun k => (z (φ k), (⟨j (φ k), by have := hj (φ k); omega⟩ : Fin (b + 1)))) fun k => ⟨hzB _, mem_univ _⟩
  have w1 : Tendsto (fun k => z (φ (ψ k))) atTop (𝓝 w) := (continuous_fst.tendsto _).comp hw
  have w2 := (continuous_snd.tendsto _).comp hw
  rw [nhds_discrete, tendsto_pure] at w2
  have hφψ := (hφ.comp hψ).tendsto_atTop
  have hwK : w ∈ Kf (G σ₁) (src σ₁) := fun n => orb_bwd hδ hθ (fun k => (H (φ (ψ k))).b₁) P.b₁ (l2.comp hψ.tendsto_atTop) w1 n
    ((hφψ.eventually_ge_atTop (n + 1)).mono fun k hk j hj => hz _ j (hj.trans hk)) n le_rfl
  have C₀ := box_cv hδ (fun k => (H (φ (ψ k))).b₀) P.b₀ (l1.comp hψ.tendsto_atTop)
  have h1 := C₀.orb (w1.div (l3.comp hψ.tendsto_atTop) (P.ne hθ)) j' fun m _ => P.nest w hwK m
  obtain ⟨k, k1, k2⟩ := ((src_ev hδ (fun k => (H (φ (ψ k))).b₀) P.b₀ (l1.comp hψ.tendsto_atTop) h1 (P.nest w hwK j')).and w2).exists
  have e : j (φ (ψ k)) = j' := congrArg Fin.val k2
  exact hne (φ (ψ k)) (by rw [e]; exact k1)

/-- points that stay long at the finer level stay longer at the coarser one -/
lemma Pr.up (H : Pr b B δ θ i s₀ s₁ y₀ y₁ a) (hθ : θ < 1) {N : ℕ} (hN : ∀ z ∈ Stay (G s₁) (src s₁) N, ∀ j ≤ b, (G s₀)^[j] (z / a) ∈ src s₀) {n : ℕ} (hn : N ≤ n) {z : ℂ} (hz : z ∈ Stay (G s₁) (src s₁) n) :
    z / a ∈ Stay (G s₀) (src s₀) ((𝕋).period i * (n - N)) := by
  have hq := H.pos
  have ha : ∀ i ≤ n - N, (G s₁)^[i] z ∈ Stay (G s₁) (src s₁) N := fun i hi k hk => by rw [← iterate_add_apply]; exact hz _ (by omega)
  have key : ∀ m ≤ n - N, (G s₀)^[(𝕋).period i * m] (z / a) = (G s₁)^[m] z / a := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      have h1 := ha m (by omega)
      have h2 : G s₁ ((G s₁)^[m] z) = a * (G s₀)^[(𝕋).period i] ((G s₁)^[m] z / a) := H.link _ (h1 0 (Nat.zero_le _)) fun j hj => hN _ h1 j (hj.le.trans H.per)
      rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih (by omega), iterate_succ_apply', h2]
      rw [mul_div_cancel_left₀ _ (H.ne hθ)]
  intro k hk
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < (𝕋).period i ∧ k = (𝕋).period i * m + r := ⟨k / (𝕋).period i, k % (𝕋).period i, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  rcases Nat.lt_or_ge (n - N) m with h1 | h1
  · have : (𝕋).period i * (n - N) < (𝕋).period i * m := Nat.mul_lt_mul_of_pos_left h1 hq
    omega
  · rw [Nat.add_comm, iterate_add_apply, key m h1]
    exact hN _ (ha m h1) r (hr.le.trans H.per)

end

/-- **maps near the coarser level of a pair**: with `a' = ar q R`, points that stay `n` steps at the finer level stay `n` steps at the coarser one after division by `a'`, for the first `b` iterates of `R` -/
theorem pr_near (b : ℕ) (B : ℝ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ r ≤ n, ∀ η > 0, ∃ ε > 0, ∀ (i : (𝕋).P) (s₀ s₁ : Co) (y₀ y₁ : M) (a : ℂ), Pr b B δ θ i s₀ s₁ y₀ y₁ a → ∀ R, Nr r ε s₀ R →
    Ar.ar ((𝕋).period i) R ≠ 0 ∧ ‖Ar.ar ((𝕋).period i) R - a‖ < η ∧ ∀ z ∈ Stay (G s₁) (src s₁) n, ∀ j ≤ b, R^[j] (z / Ar.ar ((𝕋).period i) R) ∈ Stay (G s₀) (src s₀) n := by
  obtain ⟨N, hN⟩ := pr_deep b B hδ hθ
  refine ⟨2 * N + b + 2, fun n hn r hr η hη => ?_⟩
  by_contra! hcon
  choose i s₀ s₁ y₀ y₁ a H R hR hne using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨φ, i', σ₀, σ₁, x₀, x₁, α, hφ, P, e, l1, l2, -, -, l3⟩ := pr_lim hδ hθ H
  have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have C := nr_cv hδ hθ (fun k => (H (φ k)).b₀) P.b₀ l1 P.c₀.1 (fun k => hR (φ k)) hε
  have hα := P.ne hθ
  -- the factors
  have h1 : Tendsto (fun k => Ar.ar ((𝕋).period i') (R (φ k))) atTop (𝓝 α) := by
    rw [P.ar]; exact C.ar (fun j _ => kf_stay _ (kf_iter P.c₀.1 j)) P.pos
  have h2 : ∀ᶠ k in atTop, ∃ z ∈ Stay (G (s₁ (φ k))) (src (s₁ (φ k))) n, ∃ j ≤ b, (R (φ k))^[j] (z / Ar.ar ((𝕋).period i') (R (φ k))) ∉ Stay (G (s₀ (φ k))) (src (s₀ (φ k))) n := by
    have h3 : Tendsto (fun k => ‖Ar.ar ((𝕋).period i') (R (φ k)) - a (φ k)‖) atTop (𝓝 0) := by simpa using (h1.sub l3).norm
    filter_upwards [h1.eventually_ne hα, h3.eventually (gt_mem_nhds hη)] with k k1 k2
    have := hne (φ k)
    rw [e k] at this
    exact this k1 k2
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 h2
  choose z hz j hj hzj using fun k => hk₀ (k + k₀) (Nat.le_add_left _ _)
  have hzB : ∀ k, z k ∈ closedBall (0 : ℂ) B := fun k => mem_closedBall_zero_iff.2 (src_bdd hθ (H _).b₁ (hz k 0 (Nat.zero_le _)))
  obtain ⟨⟨w, j'⟩, -, ψ, hψ, hw⟩ := ((isCompact_closedBall (0 : ℂ) B).prod (isCompact_univ (X := Fin (b + 1)))).tendsto_subseq (x := fun k => (z k, (⟨j k, by have := hj k; omega⟩ : Fin (b + 1)))) fun k => ⟨hzB _, mem_univ _⟩
  have w1 : Tendsto (fun k => z (ψ k)) atTop (𝓝 w) := (continuous_fst.tendsto _).comp hw
  have w2 := (continuous_snd.tendsto _).comp hw
  rw [nhds_discrete, tendsto_pure] at w2
  have hν : Tendsto (fun k => ψ k + k₀) atTop atTop := (tendsto_add_atTop_nat k₀).comp hψ.tendsto_atTop
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hwS : w ∈ Stay (G σ₁) (src σ₁) n' := orb_bwd hδ hθ (fun k => (H (φ (ψ k + k₀))).b₁) P.b₁ (l2.comp hν) w1 n' (.of_forall fun k => hz (ψ k))
  have hup := P.up hθ (hN _ _ _ _ _ _ P) (by omega) hwS
  have hq := (𝕋).two_le_period i'
  have h4 : 2 * (n' - N) ≤ (𝕋).period i' * (n' - N) := Nat.mul_le_mul_right _ hq
  have hst : ∀ m ≤ b, (G σ₀)^[m] (w / α) ∈ Stay (G σ₀) (src σ₀) (n' + 1) := fun m hm k hk => by
    rw [← iterate_add_apply]; exact hup _ (by omega)
  have h5 := (C.sub hν).orb (w1.div (h1.comp hν) hα) j' fun m hm => stay_mono hr (hst m (by have := j'.2; omega))
  have h6 := stay_joint hδ (fun k => (H (φ (ψ k + k₀))).b₀) P.b₀ (l1.comp hν) (n' + 1) (hst j' (by have := j'.2; omega))
  obtain ⟨k, k1, k2⟩ := (((tendsto_id.prodMk h5).eventually h6).and w2).exists
  have e2 : j (ψ k) = j' := congrArg Fin.val k2
  exact hzj (ψ k) (by rw [e2]; exact k1)

end MLC.Ar
