module

public import MLC.ArE
public import MLC.LgD
public import MLC.LyC3
public import MLC.HypA

@[expose] public section

/-! # Area of the boundary of `M`, VI: null germs

A curve of maps `γ` in a slice, through a map `g` of class `y₀ ∈ ∂M`, that meets every class at most once; a set `E` of parameters. The parameters of the points of the curve with class in `E` form a set `Hit`. The curve is *null* for `E` if `Hit` is null near `0`.
* `near_cls`: near a map of class `y₀` all classes are near `y₀`;
* `Curve.heights`: a curve is null if and only if the heights `Λ x h` of the classes `x ∈ E` near `y₀` over its base point form a null set (`curve_null`);
* `Curve.near`: so two curves in one slice, with near base points, are null at the same time;
* `Inv`: properties of curves with this invariance (`inv_null`: to be null is one);
* `Curve.res`, `Curve.indep`: they do not depend on the curve, only on the germ of `g` near its filled Julia set: `Has Φ y₀ g V'`. -/

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Ly MLC.Lg

/-- a set of parameters that is null near `0` -/
def Null0 (A : Set ℂ) : Prop := ∃ V ∈ 𝓝 (0 : ℂ), volume (A ∩ V) = 0

lemma Null0.congr {A B : Set ℂ} (h : Null0 A) (e : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ B → t ∈ A) : Null0 B := by
  obtain ⟨V, hV, h0⟩ := h
  refine ⟨V ∩ {t | t ∈ B → t ∈ A}, inter_mem hV e, measure_mono_null ?_ h0⟩
  rintro t ⟨h1, h2, h3⟩; exact ⟨h3 h1, h2⟩

/-- the parameters of the points of a curve with class in `E ∩ ∂M` -/
def Hit (E : Set M) {U : Set ℂ} (Q : Set ℂ) (γ : ℂ → Tan U) : Set ℂ := {t | ∃ x ∈ E, (x : ℂ) ∈ frontier M ∧ Cls x (fn (γ t)) (cs (fn (γ t)) U Q)}

/-- a curve of maps through the germ of `g` at its filled Julia set, of class `y₀`, that meets the class of every boundary point and of every center at most once near `0` -/
structure Curve (y₀ : M) (g : ℂ → ℂ) (V' : Set ℂ) {U : Set ℂ} (Q : Set ℂ) (γ : ℂ → Tan U) : Prop where
  uo : IsOpen U
  sub : Q ⊆ U
  diff : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ γ t
  good : ∃ T, IsCompact T ∧ T ⊆ Q ∧ ∀ᶠ h in 𝓝 (γ 0), Good U Q T h
  eq : ∀ z ∈ closure U, fn (γ 0) z = g z
  kf : Kf g V' = Kf (fn (γ 0)) (cs (fn (γ 0)) U Q)
  cls : Cls y₀ (fn (γ 0)) (cs (fn (γ 0)) U Q)
  inj : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), ∀ x ∈ Idx, Cls x (fn (γ p.1)) (cs (fn (γ p.1)) U Q) → Cls x (fn (γ p.2)) (cs (fn (γ p.2)) U Q) → p.1 = p.2

variable {y₀ : M} {g : ℂ → ℂ} {U Q T V' : Set ℂ} {γ : ℂ → Tan U}

lemma Curve.cont (C : Curve y₀ g V' Q γ) : ContinuousAt γ 0 := C.diff.self_of_nhds.continuousAt

/-- **near a map of class `y₀` all classes are near `y₀`** -/
theorem near_cls (hU : IsOpen U) (hQU : Q ⊆ U) (hT : IsCompact T) (hTQ : T ⊆ Q) {h₀ : Tan U} (hG : ∀ᶠ h in 𝓝 h₀, Good U Q T h) (hc : Cls y₀ (fn h₀) (cs (fn h₀) U Q)) {V : Set M} (hV : V ∈ 𝓝 y₀) :
    ∀ᶠ h in 𝓝 h₀, ∀ x : M, Cls x (fn h) (cs (fn h) U Q) → x ∈ V := by
  by_contra hcon
  obtain ⟨h, hl, hs⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hcon).and_eventually hG)
  have h3 : ∀ n, ∃ x : M, Cls x (fn (h n)) (cs (fn (h n)) U Q) ∧ x ∉ V := fun n => by
    have := (hs n).1; push Not at this; exact this
  choose x hx using h3
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨x₀, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq fun n => mem_univ (x n)
  have h1 := Good.cls_lim hU hQU hT hTQ hG.self_of_nhds (fun n => (hs (φ n)).2) (hl.comp hφ.tendsto_atTop) hlim fun n => (hx (φ n)).1
  have h2 : x₀ = y₀ := cls_inj hG.self_of_nhds.ql h1 hc
  obtain ⟨n, hn⟩ := (hlim.eventually_mem (h2 ▸ hV)).exists
  exact (hx (φ n)).2 hn

/-- there are classes near a boundary point, different from it, that are graphs -/
lemma exists_idx (hy : (y₀ : ℂ) ∈ frontier M) : ∃ x : ℕ → M, Tendsto x atTop (𝓝[Idx] y₀) ∧ ∀ n, x n ≠ y₀ := by
  obtain ⟨x, n, h1, h2⟩ := centers hy
  refine ⟨x, tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun j => .inr ⟨n j, (h2 j).1, (h2 j).2.1⟩⟩, fun j e => ?_⟩
  have hc : (f y₀)^[n j] 0 = 0 := e ▸ (h2 j).2.1
  refine hy.2 (Hyp.att_int ⟨n j, (h2 j).1, 0, hc, ?_⟩)
  obtain ⟨k, hk⟩ : ∃ k, n j = k + 1 := ⟨n j - 1, by have := (h2 j).1; omega⟩
  have h3 : HasDerivAt (f y₀)^[k + 1] (deriv (f y₀)^[k] (f y₀ 0) * (2 * 0)) 0 := by
    rw [Function.iterate_succ]
    exact (((FinOrb.differentiable_f (y₀ : ℂ)).iterate k) _).hasDerivAt.comp 0 (FinOrb.hasDerivAt_f _ _)
  rw [hk, h3.deriv, mul_zero, mul_zero, norm_zero]; exact one_pos

/-- the classes of the maps of a curve -/
def mrk {U : Set ℂ} (Q : Set ℂ) (γ : ℂ → Tan U) (t : ℂ) (x : M) : Prop := Cls x (fn (γ t)) (cs (fn (γ t)) U Q)

/-- **from the heights over the base point to the parameters of a curve**: a holomorphic motion -/
theorem Curve.fam {h₀ e : Tan U} {ρ r : ℝ} {Λ : M → Tan U → ℂ} (hy : (y₀ : ℂ) ∈ frontier M) (G : Graph y₀ Q T h₀ e ρ r Λ) (C : Curve y₀ g V' Q γ) (h0 : γ 0 ∈ ball h₀ ρ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ V ∈ 𝓝[Idx] y₀, V ⊆ Idx ∧ ∃ ε > 0, ε ≤ δ₀ ∧ ∃ (a : ℂ) (W : M → ℂ → ℂ), (a = deriv (fun s => Λ y₀ (γ s)) 0 ∧ a ≠ 0) ∧ (∀ x ∈ V, DifferentiableOn ℂ (W x) (ball 0 3)) ∧ (∀ u ∈ ball (0 : ℂ) 3, InjOn (fun x => W x u) V) ∧ (∀ x ∈ V, Λ x (γ 0) = -a * W x 0) ∧
      ∀ x ∈ V, W x 1 ∈ ball (0 : ℂ) ε ∧ ∀ s ∈ ball (0 : ℂ) ε, mrk Q γ s x ↔ s = W x 1 := by
  -- a disk of parameters
  obtain ⟨δ, hδ, hD⟩ := Metric.eventually_nhds_iff_ball.1 (C.diff.and (C.cont.eventually_mem (isOpen_ball.mem_nhds h0)))
  obtain ⟨δ₁, hδ₁, hD₁⟩ := Metric.eventually_nhds_iff_ball.1 C.inj
  have hinj : ∀ s ∈ ball (0 : ℂ) δ₁, ∀ s' ∈ ball (0 : ℂ) δ₁, ∀ x ∈ Idx, Cls x (fn (γ s)) (cs (fn (γ s)) U Q) → Cls x (fn (γ s')) (cs (fn (γ s')) U Q) → s = s' := fun s hs s' hs' =>
    hD₁ (s, s') (by rw [← ball_prod_same]; exact ⟨hs, hs'⟩)
  have hzero : ∀ {x : M} {Λx : Tan U → ℂ}, (∀ h ∈ ball h₀ ρ, ‖Λx h‖ < r ∧ ∀ l : ℂ, ‖l‖ ≤ r → (Cls x (fn (h + l • e)) (cs (fn (h + l • e)) U Q) ↔ l = Λx h)) → ∀ h ∈ ball h₀ ρ, (Λx h = 0 ↔ Cls x (fn h) (cs (fn h) U Q)) := fun {x Λx} H h hh => by
    have := (H h hh).2 0 (by simpa using G.hr.le)
    rw [zero_smul, add_zero] at this; rw [this, eq_comm]
  set S : Set M := {x | x ∈ Idx ∧ AnalyticOnNhd ℂ (Λ x) (ball h₀ ρ) ∧ ∀ h ∈ ball h₀ ρ, ‖Λ x h‖ < r ∧ ∀ l : ℂ, ‖l‖ ≤ r → (Cls x (fn (h + l • e)) (cs (fn (h + l • e)) U Q) ↔ l = Λ x h)} with hSdef
  have hS : S ∈ 𝓝[Idx] y₀ := by filter_upwards [self_mem_nhdsWithin, G.graph] with x h1 h2 using ⟨h1, h2⟩
  have hy₀S : y₀ ∈ S := ⟨.inl hy, G.graph.self_of_nhdsWithin (.inl hy)⟩
  have hiS : ∀ h ∈ ball h₀ ρ, InjOn (fun x => Λ x h) S := fun h hh x hx x' hx' e' => by
    have a1 := ((hx.2.2 h hh).2 _ (hx.2.2 h hh).1.le).2 rfl
    have a2 := ((hx'.2.2 h hh).2 (Λ x h) (hx.2.2 h hh).1.le).2 e'
    exact cls_inj (G.good h hh _ (hx.2.2 h hh).1.le).ql a1 a2
  obtain ⟨δ', hδ', hle0, hle⟩ : ∃ δ' > 0, δ' ≤ δ₀ ∧ δ' ≤ min δ δ₁ := ⟨min δ₀ (min δ δ₁), lt_min hδ₀ (lt_min hδ hδ₁), min_le_left _ _, min_le_right _ _⟩
  have hs1 : ball (0 : ℂ) δ' ⊆ ball 0 δ := ball_subset_ball (hle.trans (min_le_left _ _))
  have hs2 : ball (0 : ℂ) δ' ⊆ ball 0 δ₁ := ball_subset_ball (hle.trans (min_le_right _ _))
  have hdf : ∀ x ∈ S, DifferentiableOn ℂ (fun s => Λ x (γ s)) (ball 0 δ') := fun x hx s hs => by
    have h1 := hD s (hs1 hs)
    exact ((hx.2.1 _ h1.2).differentiableAt.comp s h1.1).differentiableWithinAt
  have hbd : ∀ x ∈ S, ∀ s ∈ ball (0 : ℂ) δ', ‖Λ x (γ s)‖ ≤ r := fun x hx s hs => (hx.2.2 _ (hD s (hs1 hs)).2).1.le
  have hlim : ∀ s ∈ ball (0 : ℂ) δ', Tendsto (fun x => Λ x (γ s)) (𝓝[Idx] y₀) (𝓝 (Λ y₀ (γ s))) := fun s hs => G.lim _ (hD s (hs1 hs)).2
  have hz : ∀ x ∈ S, ∀ s ∈ ball (0 : ℂ) δ', ∀ s' ∈ ball (0 : ℂ) δ', Λ x (γ s) = 0 → Λ x (γ s') = 0 → s = s' := fun x hx s hs s' hs' a b =>
    hinj s (hs2 hs) s' (hs2 hs') x hx.1 ((hzero hx.2.2 _ (hD s (hs1 hs)).2).1 a) ((hzero hx.2.2 _ (hD s' (hs1 hs')).2).1 b)
  have hz0 : Λ y₀ (γ 0) = 0 := (hzero hy₀S.2.2 _ h0).2 C.cls
  have hm : ∀ᶠ x in 𝓝[Idx] y₀, DifferentiableOn ℂ (fun s => Λ x (γ s)) (ball 0 δ') ∧ ∀ s ∈ ball (0 : ℂ) δ', ‖Λ x (γ s)‖ ≤ r := by
    filter_upwards [hS] with x hx using ⟨hdf x hx, hbd x hx⟩
  -- transversality
  have hne : deriv (fun s => Λ y₀ (γ s)) 0 ≠ 0 := by
    obtain ⟨x, x1, x2⟩ := exists_idx hy
    obtain ⟨N, hN⟩ := eventually_atTop.1 (x1.eventually hS)
    have x3 : Tendsto (fun n => x (n + N)) atTop (𝓝[Idx] y₀) := x1.comp (tendsto_add_atTop_nat N)
    have hxS : ∀ n, x (n + N) ∈ S := fun n => hN _ (Nat.le_add_left _ _)
    refine simple_of_disj hδ' (m := fun n s => Λ (x (n + N)) (γ s)) (fun n => hdf _ (hxS n)) (hdf _ hy₀S) (fun u hu z hzz => ?_) hz0 (fun s hs h => hz y₀ hy₀S s hs 0 (mem_ball_self hδ') h hz0) (fun n => hz _ (hxS n))
      fun n s hs h => x2 (n + N) (hiS _ (hD s (hs1 hs)).2 (hxS n) hy₀S h)
    obtain ⟨t, t1, t2⟩ := unif_of_pt hm (hdf _ hy₀S) hlim u hu z hzz
    exact ⟨t, t1, x3.eventually t2⟩
  obtain ⟨V, k1, k2, ε, k3, k4, W, w1, w2, w3, w4⟩ := curve_fam hδ' hm (hdf _ hy₀S) hlim hz0 hne hS fun s hs => hiS _ (hD s (hs1 hs)).2
  have hz' : ∀ x ∈ V, ∀ s ∈ ball (0 : ℂ) ε, Λ x (γ s) = 0 ↔ mrk Q γ s x := fun x hx s hs => hzero (k2 hx).2.2 _ (hD s (hs1 (ball_subset_ball k4 hs))).2
  refine ⟨V, k1, fun x hx => (k2 hx).1, ε, k3, k4.trans hle0, _, W, ⟨rfl, hne⟩, w1, w2, w3, fun x hx => ⟨(w4 x hx).1, fun s hs => ⟨fun h => (w4 x hx).2.2 s hs ((hz' x hx s hs).2 h), fun h => ?_⟩⟩⟩
  rw [h]; exact (hz' x hx _ (w4 x hx).1).1 (w4 x hx).2.1

/-- **a curve is null if and only if the heights over its base point are null** -/
theorem Curve.heights {h₀ e : Tan U} {ρ r : ℝ} {Λ : M → Tan U → ℂ} (hy : (y₀ : ℂ) ∈ frontier M) (G : Graph y₀ Q T h₀ e ρ r Λ) (C : Curve y₀ g V' Q γ) (h0 : γ 0 ∈ ball h₀ ρ) (E : Set M) :
    Null0 (Hit E Q γ) ↔ ∃ V ∈ 𝓝 y₀, volume ((fun x => Λ x (γ 0)) '' {x ∈ E ∩ V | (x : ℂ) ∈ frontier M}) = 0 := by
  have hfr : ∀ {V : Set M}, V ∈ 𝓝[Idx] y₀ → ∃ V' ∈ 𝓝 y₀, ∀ x ∈ V', (x : ℂ) ∈ frontier M → x ∈ V := fun {V} hV => by
    obtain ⟨V', h1, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
    exact ⟨V', h1, fun x hx hxM => h2 ⟨hx, .inl hxM⟩⟩
  constructor
  · rintro ⟨W₀, hW, hW0⟩
    obtain ⟨δ₂, hδ₂, hW₂⟩ := Metric.mem_nhds_iff.1 hW
    obtain ⟨V, k1, k2, ε, k3, k4, a, W, ⟨-, ha⟩, w1, w2, w3, w4⟩ := C.fam hy G h0 hδ₂
    obtain ⟨V', v1, v2⟩ := hfr k1
    refine ⟨V', v1, (fam_null (t := fun x => Λ x (γ 0)) ha w1 w2 w3 (E := {x ∈ E ∩ V' | (x : ℂ) ∈ frontier M}) fun x hx => v2 x hx.1.2 hx.2).2 (measure_mono_null ?_ hW0)⟩
    rintro _ ⟨x, ⟨⟨x1, x2⟩, x3⟩, rfl⟩
    have h1 := w4 x (v2 x x2 x3)
    exact ⟨⟨x, x1, x3, (h1.2 _ h1.1).2 rfl⟩, hW₂ (ball_subset_ball k4 h1.1)⟩
  · rintro ⟨V₀, hV₀, h1⟩
    obtain ⟨V, k1, k2, ε, k3, k4, a, W, ⟨-, ha⟩, w1, w2, w3, w4⟩ := C.fam hy G h0 one_pos
    obtain ⟨V', v1, v2⟩ := hfr k1
    obtain ⟨T', t1, t2, t3⟩ := C.good
    have h2 := C.cont.eventually (near_cls C.uo C.sub t1 t2 t3 C.cls (inter_mem hV₀ v1))
    have hE₁ : {x ∈ E ∩ (V₀ ∩ V') | (x : ℂ) ∈ frontier M} ⊆ {x ∈ E ∩ V₀ | (x : ℂ) ∈ frontier M} := by rintro x ⟨⟨a1, a2, -⟩, a4⟩; exact ⟨⟨a1, a2⟩, a4⟩
    have h3 := (fam_null (t := fun x => Λ x (γ 0)) ha w1 w2 w3 (E := {x ∈ E ∩ (V₀ ∩ V') | (x : ℂ) ∈ frontier M}) fun x hx => v2 x hx.1.2.2 hx.2).1 (measure_mono_null (image_mono hE₁) h1)
    refine ⟨_, inter_mem h2 (ball_mem_nhds 0 k3), measure_mono_null ?_ h3⟩
    rintro s ⟨⟨x, x1, x2, x3⟩, s1, s2⟩
    have hxV := s1 x x3
    exact ⟨x, ⟨⟨x1, hxV⟩, x2⟩, (((w4 x (v2 x hxV.2 x2)).2 s s2).1 x3).symm⟩

/-- **two curves in one slice**, with base points near the center of the ball of the graphs -/
theorem Curve.near {h₀ e : Tan U} {ρ r : ℝ} {Λ : M → Tan U → ℂ} (hy : (y₀ : ℂ) ∈ frontier M) (G : Graph y₀ Q T h₀ e ρ r Λ) {g' : ℂ → ℂ} {W' : Set ℂ} {γ' : ℂ → Tan U} (C : Curve y₀ g V' Q γ) (C' : Curve y₀ g' W' Q γ')
    (h0 : γ 0 ∈ ball h₀ (ρ / 5)) (h0' : γ' 0 ∈ ball h₀ (ρ / 5)) (E : Set M) : Null0 (Hit E Q γ) ↔ Null0 (Hit E Q γ') := by
  have main : ∀ {g g' : ℂ → ℂ} {V' W' : Set ℂ} {γ γ' : ℂ → Tan U}, Curve y₀ g V' Q γ → Curve y₀ g' W' Q γ' → γ 0 ∈ ball h₀ (ρ / 5) → γ' 0 ∈ ball h₀ (ρ / 5) → Null0 (Hit E Q γ) → Null0 (Hit E Q γ') := fun {g g' V' W' γ γ'} C C' h0 h0' h => by
    have hρ := G.hρ
    have hs : ball h₀ (ρ / 5) ⊆ ball h₀ ρ := ball_subset_ball (by linarith)
    obtain ⟨V, hV, h1⟩ := (C.heights hy G (hs h0) E).1 h
    obtain ⟨V', v1, v2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 G.graph
    refine (C'.heights hy G (hs h0') E).2 ⟨V ∩ V', inter_mem hV v1, ?_⟩
    have hE₁ : {x ∈ E ∩ (V ∩ V') | (x : ℂ) ∈ frontier M} ⊆ {x ∈ E ∩ V | (x : ℂ) ∈ frontier M} := by rintro x ⟨⟨a1, a2, -⟩, a4⟩; exact ⟨⟨a1, a2⟩, a4⟩
    have hx : ∀ x ∈ {x ∈ E ∩ (V ∩ V') | (x : ℂ) ∈ frontier M}, AnalyticOnNhd ℂ (Λ x) (ball h₀ ρ) ∧ ∀ h ∈ ball h₀ ρ, ‖Λ x h‖ < r ∧ ∀ l : ℂ, ‖l‖ ≤ r → (Cls x (fn (h + l • e)) (cs (fn (h + l • e)) U Q) ↔ l = Λ x h) := fun x hx => v2 ⟨hx.1.2.2, .inl hx.2⟩
    have hin : ∀ u ∈ ball (0 : ℂ) 2, γ 0 + u • (γ' 0 - γ 0) ∈ ball h₀ ρ := fun u hu => by
      rw [mem_ball_iff_norm] at h0 h0' ⊢
      have a1 := mem_ball_zero_iff.1 hu
      have a2 : ‖γ' 0 - γ 0‖ ≤ 2 * (ρ / 5) := by
        rw [show γ' 0 - γ 0 = (γ' 0 - h₀) - (γ 0 - h₀) by abel]
        exact (norm_sub_le _ _).trans (by linarith)
      have a3 : ‖u‖ * ‖γ' 0 - γ 0‖ ≤ 2 * (2 * (ρ / 5)) := mul_le_mul a1.le a2 (norm_nonneg _) (by norm_num)
      calc ‖γ 0 + u • (γ' 0 - γ 0) - h₀‖ = ‖(γ 0 - h₀) + u • (γ' 0 - γ 0)‖ := by congr 1; abel
        _ ≤ ‖γ 0 - h₀‖ + ‖u‖ * ‖γ' 0 - γ 0‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul])
        _ < ρ := by linarith
    have h2 := motion_null (S := {x ∈ E ∩ (V ∩ V') | (x : ℂ) ∈ frontier M}) (ψ := fun x u => Λ x (γ 0 + u • (γ' 0 - γ 0))) (a := 0) (b := 1) (R := 2) two_pos (by norm_num)
      (fun x hx' u hu => (((hx x hx').1 _ (hin u hu)).differentiableAt.comp u (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => γ 0 + u • (γ' 0 - γ 0)) u)).differentiableWithinAt)
      (fun u hu x x1 x' x2 e' => by
        have b1 := (hx x x1).2 _ (hin u hu)
        have b2 := (hx x' x2).2 _ (hin u hu)
        exact cls_inj (G.good _ (hin u hu) _ b1.1.le).ql ((b1.2 _ b1.1.le).2 rfl) ((b2.2 (Λ x _) b1.1.le).2 e'))
      (by
        simp only [zero_smul, add_zero]
        exact measure_mono_null (image_mono hE₁) h1)
    simpa using h2
  exact ⟨main C C' h0 h0', main C' C h0' h0⟩

/-! ## Independence of the curve -/

/-- the classes in a smaller slice -/
theorem cls_res {U' Q' T' : Set ℂ} (hUU : U' ⊆ U) (hQQ : Q' ⊆ Q) {r : Tan U →L[ℂ] Tan U'} (hr : ∀ h, ∀ z ∈ closure U', fn (r h) z = fn h z) {h₀ : Tan U}
    (hG : ∀ᶠ h in 𝓝 h₀, Good U Q T h) (hG' : ∀ᶠ h in 𝓝 (r h₀), Good U' Q' T' h) : ∀ᶠ h in 𝓝 h₀, ∀ x : M, Cls x (fn h) (cs (fn h) U Q) ↔ Cls x (fn (r h)) (cs (fn (r h)) U' Q') := by
  filter_upwards [hG, r.continuous.continuousAt.eventually hG'] with h h1 h2 x
  have hsub : cs (fn (r h)) U' Q' ⊆ U' := fun z hz => (cs_subset _ _ _ hz).1
  have he : EqOn (fn (r h)) (fn h) (cs (fn (r h)) U' Q') := fun z hz => hr h z (subset_closure (hsub hz))
  have hle : cs (fn (r h)) U' Q' ⊆ cs (fn h) U Q := connectedComponentIn_mono 0 fun z hz => ⟨hUU hz.1, by rw [← hr h z (subset_closure hz.1)]; exact hQQ hz.2⟩
  have hq := h2.ql.congr he
  rw [cls_sub h1.ql hq hle]
  exact ⟨fun c => c.transfer (Kf_congr he) hq.isOpen Kf_subset fun z hz => (he hz).symm, fun c => c.transfer (Kf_congr he).symm hq.isOpen Kf_subset he⟩

/-- two maps of a slice that are equal on it are equal -/
lemma tan_ext {h k : Tan U} (e : ∀ z ∈ closure U, fn h z = fn k z) : h = k :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (tan_dist_le le_rfl fun z hz => by rw [e z hz, sub_self, norm_zero]))

/-- **a curve in a smaller slice** -/
theorem Curve.res (C : Curve y₀ g V' Q γ) {V : Set ℂ} (hg : QL g V' V) {U' Q' : Set ℂ} {h' : Tan U'} (S : Slice y₀ U' Q' h') (hUU : U' ⊆ U) (hUV : U' ⊆ V') (hQQ : Q' ⊆ Q) (he : ∀ z ∈ closure U', fn h' z = g z) :
    ∃ γ' : ℂ → Tan U', (∃ r : Tan U →L[ℂ] Tan U', (∀ h, ∀ z ∈ closure U', fn (r h) z = fn h z) ∧ ∀ t, γ' t = r (γ t)) ∧ γ' 0 = h' ∧ Curve y₀ g V' Q' γ' ∧ ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x, mrk Q γ t x ↔ mrk Q' γ' t x := by
  obtain ⟨r, hr⟩ := PrimCopy.exists_res hUU
  obtain ⟨T, t1, t2, t3⟩ := C.good
  obtain ⟨T', t1', t2', t3'⟩ := good_near S
  have h0 : r (γ 0) = h' := tan_ext fun z hz => by rw [hr _ z hz, he z hz, C.eq z (closure_mono hUU hz)]
  have hcl := cls_res hUU hQQ hr t3 (h0 ▸ t3')
  have hcl0 := C.cont.eventually hcl
  have hUo : IsOpen U' := by obtain ⟨V, hV⟩ := S.src; exact hV.isOpen
  have hsub : cs (fn h') U' Q' ⊆ U' := fun z hz => (cs_subset _ _ _ hz).1
  have hee : EqOn (fn h') g (cs (fn h') U' Q') := fun z hz => he z (subset_closure (hsub hz))
  refine ⟨fun t => r (γ t), ⟨r, hr, fun _ => rfl⟩, h0, ⟨hUo, subset_closure.trans S.subQ, C.diff.mono fun t ht => r.differentiableAt.comp t ht, ⟨T', t1', t2', h0 ▸ t3'⟩, fun z hz => by rw [hr _ z hz, C.eq z (closure_mono hUU hz)], ?_, ?_, ?_⟩, hcl0⟩
  · rw [h0, Kf_congr hee]
    exact (McM.mcm511 _ _ _ _ _ hg (S.ql.congr hee) (hsub.trans hUV)).symm
  · exact (hcl.self_of_nhds y₀).1 C.cls
  · have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), (∀ x : M, _) ∧ ∀ x : M, _ := ((continuous_fst.tendsto ((0 : ℂ), (0 : ℂ))).eventually hcl0).and ((continuous_snd.tendsto ((0 : ℂ), (0 : ℂ))).eventually hcl0)
    filter_upwards [C.inj, h1] with p p1 p2 x hx a b using p1 x hx ((p2.1 x).2 a) ((p2.2 x).2 b)
lemma Curve.kf_sub (C : Curve y₀ g V' Q γ) : Kf g V' ⊆ U ∩ Q := fun z hz => by
  obtain ⟨T, -, t2, t3⟩ := C.good
  have h1 : z ∈ cs (fn (γ 0)) U Q := Kf_subset (C.kf ▸ hz)
  exact ⟨(cs_subset _ _ _ h1).1, t2 (t3.self_of_nhds.sub (subset_closure h1))⟩

lemma Curve.Qo (C : Curve y₀ g V' Q γ) : IsOpen Q := by
  obtain ⟨T, -, -, t3⟩ := C.good
  obtain ⟨⟨-, φ, -, h2, -⟩, -⟩ := t3.self_of_nhds.ql; exact isOpen_unif h2

/-- **properties of curves that do not depend on the curve**: a property of the classes of the maps of a curve that depends only on the parameters near `0`, and that two curves in one slice with near base points have at the same time -/
structure Inv (y₀ : M) (Φ : (ℂ → M → Prop) → Prop) : Prop where
  congr : ∀ P P' : ℂ → M → Prop, (∀ᶠ t in 𝓝 0, ∀ x, P t x ↔ P' t x) → Φ P → Φ P'
  near : ∀ ⦃U Q T : Set ℂ⦄ ⦃h₀ e : Tan U⦄ ⦃ρ r : ℝ⦄ ⦃Λ : M → Tan U → ℂ⦄, Graph y₀ Q T h₀ e ρ r Λ → ∀ ⦃g g' : ℂ → ℂ⦄ ⦃V' W' : Set ℂ⦄ ⦃γ γ' : ℂ → Tan U⦄, Curve y₀ g V' Q γ → Curve y₀ g' W' Q γ' →
    γ 0 ∈ ball h₀ (ρ / 8) → γ' 0 ∈ ball h₀ (ρ / 8) → Φ (mrk Q γ) → Φ (mrk Q γ')

variable {Φ : (ℂ → M → Prop) → Prop}

lemma Inv.iff (I : Inv y₀ Φ) {P P' : ℂ → M → Prop} (h : ∀ᶠ t in 𝓝 0, ∀ x, P t x ↔ P' t x) : Φ P ↔ Φ P' :=
  ⟨I.congr _ _ h, I.congr _ _ (h.mono fun _ h x => (h x).symm)⟩

/-- being null is such a property -/
theorem inv_null (hy : (y₀ : ℂ) ∈ frontier M) (E : Set M) : Inv y₀ fun P => Null0 {t | ∃ x ∈ E, (x : ℂ) ∈ frontier M ∧ P t x} where
  congr P P' h h0 := h0.congr (h.mono fun t ht => by rintro ⟨x, x1, x2, x3⟩; exact ⟨x, x1, x2, (ht x).2 x3⟩)
  near _ _ _ _ _ _ _ _ G _ _ _ _ _ _ C C' h0 h0' h := by
    have hs : ∀ {U : Set ℂ} (h₀ : Tan U) {ρ : ℝ}, 0 < ρ → ball h₀ (ρ / 8) ⊆ ball h₀ (ρ / 5) := fun _ _ hρ => ball_subset_ball (by linarith)
    exact (C.near hy G C' (hs _ G.hρ h0) (hs _ G.hρ h0') E).1 h

/-- **such a property depends only on the germ of the map** -/
theorem Curve.indep {V : Set ℂ} (I : Inv y₀ Φ) (hy : (y₀ : ℂ) ∈ frontier M) (hg : QL g V' V) (hn : Nrm g) (hc : Cls y₀ g V') {U₂ Q₂ : Set ℂ} {γ₂ : ℂ → Tan U₂} (C : Curve y₀ g V' Q γ) (C₂ : Curve y₀ g V' Q₂ γ₂) :
    Φ (mrk Q γ) ↔ Φ (mrk Q₂ γ₂) := by
  obtain ⟨N₀, n1, n2, n3⟩ := graphs_all matingF uniqLine hy hg hn hc
  obtain ⟨U', Q', h', ψ, φ, R, S, -, b1, -, b3⟩ := exists_slice hg hn hc (N := N₀ ∩ ((U ∩ Q) ∩ (U₂ ∩ Q₂))) (n1.inter ((C.uo.inter C.Qo).inter (C₂.uo.inter C₂.Qo)))
    (subset_inter n2 (subset_inter C.kf_sub C₂.kf_sub))
  have hs : U' ⊆ N₀ ∩ ((U ∩ Q) ∩ (U₂ ∩ Q₂)) ∩ V' := subset_closure.trans b1
  have hQU : Q' ⊆ U' := subset_closure.trans S.subQ
  obtain ⟨T, e, ρ, r, Λ, -, -, G⟩ := n3 U' Q' h' (fun z hz => ⟨(hs hz).1.1, (hs hz).2⟩) (fun z hz => b3 z (subset_closure hz)) S
  obtain ⟨γ', -, a1, a2, a3⟩ := C.res hg S (fun z hz => (hs hz).1.2.1.1) (fun z hz => (hs hz).2) (fun z hz => (hs (hQU hz)).1.2.1.2) b3
  obtain ⟨γ₂', -, c1, c2, c3⟩ := C₂.res hg S (fun z hz => (hs hz).1.2.2.1) (fun z hz => (hs hz).2) (fun z hz => (hs (hQU hz)).1.2.2.2) b3
  have hρ : 0 < ρ / 8 := by have := G.hρ; positivity
  have b1 : γ' 0 ∈ ball h' (ρ / 8) := by rw [a1]; exact mem_ball_self hρ
  have b2 : γ₂' 0 ∈ ball h' (ρ / 8) := by rw [c1]; exact mem_ball_self hρ
  rw [I.iff a3, I.iff c3]
  exact ⟨I.near G a2 c2 b1 b2, I.near G c2 a2 b2 b1⟩

/-- a vertical line is a curve -/
theorem line {h₀ e : Tan U} {ρ r : ℝ} {Λ : M → Tan U → ℂ} (S : Slice y₀ U Q h₀) (hT : IsCompact T) (hTQ : T ⊆ Q) (G : Graph y₀ Q T h₀ e ρ r Λ) {h : Tan U} (hh : h ∈ ball h₀ ρ)
    (hc : Cls y₀ (fn h) (cs (fn h) U Q)) (heq : ∀ z ∈ closure U, fn h z = g z) (hK : Kf g V' = Kf (fn h) (cs (fn h) U Q)) : Curve y₀ g V' Q fun t => h + t • e := by
  have hUo : IsOpen U := by obtain ⟨V, hV⟩ := S.src; exact hV.isOpen
  have hQU : Q ⊆ U := subset_closure.trans S.subQ
  have hG : ∀ᶠ k in 𝓝 h, Good U Q T k := by
    filter_upwards [isOpen_ball.mem_nhds hh] with k hk
    simpa using G.good k hk 0 (by simpa using G.hr.le)
  have hct : Tendsto (fun t : ℂ => h + t • e) (𝓝 0) (𝓝 h) := by
    have : Continuous fun t : ℂ => h + t • e := by fun_prop
    simpa using this.tendsto 0
  have e0 : h + (0 : ℂ) • e = h := by simp
  obtain ⟨O, o1, o2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 G.graph
  have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ ≤ r ∧ ∀ x : M, Cls x (fn (h + t • e)) (cs (fn (h + t • e)) U Q) → x ∈ O := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) G.hr, hct.eventually (near_cls hUo hQU hT hTQ hG hc o1)] with t a b using ⟨mem_closedBall_zero_iff.1 a, b⟩
  refine ⟨hUo, hQU, Eventually.of_forall fun t => by fun_prop, ⟨T, hT, hTQ, by simpa using hG⟩, by simpa using heq, by simpa using hK, by simpa using hc, ?_⟩
  filter_upwards [(continuous_fst.tendsto ((0 : ℂ), (0 : ℂ))).eventually h1, (continuous_snd.tendsto ((0 : ℂ), (0 : ℂ))).eventually h1] with p p1 p2 x hx a b
  have g1 := (o2 ⟨p1.2 x a, hx⟩).2 h hh
  rw [(g1.2 _ p1.1).1 a, (g1.2 _ p2.1).1 b]

/-- **the germ of `g` has the property `Φ`** -/
def Has (Φ : (ℂ → M → Prop) → Prop) (y₀ : M) (g : ℂ → ℂ) (V' : Set ℂ) : Prop := ∃ (U Q : Set ℂ) (γ : ℂ → Tan U), Curve y₀ g V' Q γ ∧ Φ (mrk Q γ)

theorem Curve.has_iff {V : Set ℂ} (I : Inv y₀ Φ) (hy : (y₀ : ℂ) ∈ frontier M) (hg : QL g V' V) (hn : Nrm g) (hc : Cls y₀ g V') (C : Curve y₀ g V' Q γ) : Has Φ y₀ g V' ↔ Φ (mrk Q γ) :=
  ⟨fun ⟨_, _, _, C', h⟩ => (C'.indep I hy hg hn hc C).1 h, fun h => ⟨U, Q, γ, C, h⟩⟩

/-- **`E` is null at the germ of `g`** -/
def Nul (E : Set M) (y₀ : M) (g : ℂ → ℂ) (V' : Set ℂ) : Prop := Has (fun P => Null0 {t | ∃ x ∈ E, (x : ℂ) ∈ frontier M ∧ P t x}) y₀ g V'

theorem Curve.nul_iff {V : Set ℂ} (hy : (y₀ : ℂ) ∈ frontier M) (hg : QL g V' V) (hn : Nrm g) (hc : Cls y₀ g V') (C : Curve y₀ g V' Q γ) (E : Set M) : Nul E y₀ g V' ↔ Null0 (Hit E Q γ) :=
  C.has_iff (inv_null hy E) hy hg hn hc

end MLC.Ar
