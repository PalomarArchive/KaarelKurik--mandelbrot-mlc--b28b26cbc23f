module

public import MLC.UvC

@[expose] public section

/-! # Universality, IV: families of maps

* `HasCls F X t y`: a restriction of `F t` to a part of `X` is quadratic-like of the class `y`, i.e. hybrid equivalent to `z ^ 2 + y`;
* **`QFam x F X Y`: a holomorphic family `F t z` of maps with the critical point `0`, through the quadratic-like map `F 0 : X → Y` of the class `x`, that meets each class at most once near `t = 0`**; `quad_fam`: the quadratic family is one;
* `Curve.of_trans`: a curve of a slice that is transversal to the class of its base point meets each class at most once;
* `QFam.curve`: a family, normalized, is a curve in a slice;
* **`universal_fam`: universality for such families**;
* **`feigenbaum_univ`: the parameters of the period doubling cascade in any such family have ratios that converge to Feigenbaum's `δ` of the real quadratic family.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly
open MLC.PrimCopy (f_ql f_cls norm_two)

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Transversality -/

/-- **a transversal family meets each class at most once**: if the height `Λ y₀` of the class of the base point has a simple zero along `γ`, then `γ` is a `Curve` -/
theorem Curve.of_trans {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ r : ℝ} {Λ : M → Tan U → ℂ} {γ : ℂ → Tan U} (hy : (y₀ : ℂ) ∈ frontier M) (G : Graph y₀ Q T h₀ e ρ r Λ) (hU : IsOpen U) (hQU : Q ⊆ U) (hT : IsCompact T) (hTQ : T ⊆ Q)
    (h0 : γ 0 ∈ ball h₀ ρ) (hd : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ γ t) (hc : Cls y₀ (fn (γ 0)) (cs (fn (γ 0)) U Q)) (ht : deriv (fun s => Λ y₀ (γ s)) 0 ≠ 0) :
    Curve y₀ (fn (γ 0)) (cs (fn (γ 0)) U Q) Q γ := by
  have hγ : ContinuousAt γ 0 := hd.self_of_nhds.continuousAt
  have hgood : ∀ᶠ h in 𝓝 (γ 0), Good U Q T h := eventually_of_mem (isOpen_ball.mem_nhds h0) fun _ hh => Graph.good' G hh
  refine ⟨hU, hQU, hd, ⟨T, hT, hTQ, hgood⟩, fun _ _ => rfl, rfl, hc, ?_⟩
  obtain ⟨δ, hδ, hD⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and (hγ.eventually_mem (isOpen_ball.mem_nhds h0)))
  have hyG : y₀ ∈ Gr Q h₀ e ρ r Λ := G.graph.self_of_nhdsWithin (.inl hy)
  have : (𝓝[Idx] y₀).NeBot := nhdsWithin_neBot_of_mem (.inl hy)
  have hdf : ∀ v ∈ Gr Q h₀ e ρ r Λ, DifferentiableOn ℂ (fun s => Λ v (γ s)) (ball 0 δ) := fun v hv s hs => ((hv.1 _ (hD s hs).2).differentiableAt.comp s (hD s hs).1).differentiableWithinAt
  have hlu : TendstoLocallyUniformlyOn (fun (w : M) s => Λ w (γ s)) (fun s => Λ y₀ (γ s)) (𝓝[Idx] y₀) (ball 0 δ) :=
    unif_of_pt (C := r) (G.graph.mono fun w hw => ⟨hdf w hw, fun s hs => (hw.2 _ (hD s hs).2).1.le⟩) (hdf _ hyG) fun s hs => G.lim _ (hD s hs).2
  set a := deriv (fun s => Λ y₀ (γ s)) 0
  have ha : 0 < ‖a‖ := norm_pos_iff.2 ht
  obtain ⟨ρ', hρ', h1⟩ := near_lin hδ (G.graph.mono fun w hw => hdf w hw) hlu (half_pos ha)
  have h2 := near_cls hU hQU hT hTQ hgood hc (eventually_nhdsWithin_iff.1 (h1.and G.graph))
  have h3 : ∀ᶠ s in 𝓝 (0 : ℂ), s ∈ ball (0 : ℂ) ρ' ∧ γ s ∈ ball h₀ ρ ∧ ∀ w : M, Cls w (fn (γ s)) (cs (fn (γ s)) U Q) → w ∈ _ := (eventually_mem_set.2 (ball_mem_nhds 0 hρ')).and ((hγ.eventually_mem (isOpen_ball.mem_nhds h0)).and (hγ.eventually h2))
  have k1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), _ := continuousAt_fst.eventually h3
  have k2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), _ := continuousAt_snd.eventually h3
  filter_upwards [k1, k2] with p ⟨a1, a2, a3⟩ ⟨b1, b2, _⟩ w hw hw1 hw2
  obtain ⟨c1, c2⟩ := a3 w hw1 hw
  have z1 := (Gr.zero G c2 a2).2 hw1
  have z2 := (Gr.zero G c2 b2).2 hw2
  have h5 := c1 _ b1 _ a1
  rw [z1, z2, zero_sub, zero_sub, sub_neg_eq_add, neg_add_eq_sub, ← mul_sub, norm_mul, norm_sub_rev p.2] at h5
  by_contra hne
  have h6 : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith [mul_pos ha h6]

/-! ## 2. The normalized restriction -/

/-- `res U g` is the restriction of `g`, for a normalized map `g` -/
lemma res_eq {U : Set ℂ} (hB : Bornology.IsBounded U) {g : ℂ → ℂ} (han : ∀ z ∈ closure U, AnalyticAt ℂ g z) (hn : Nrm g) : ∀ z ∈ closure U, fn (res U g) z = g z := by
  obtain ⟨k, hk⟩ := exists_tan hB (F := fun z => g z - z ^ 2) (DifferentiableOn.diffContOnCl fun z hz => ((han z hz).differentiableAt.sub (by fun_prop)).differentiableWithinAt) (hn.congr_left fun z => by ring)
  have hex : ∃ k : Tan U, ∀ z ∈ closure U, fn k z = g z := ⟨k, fun z hz => by rw [fn_of _ hz, hk]; ring⟩
  rw [res, dite_eq_left hex]
  exact hex.choose_spec

/-- a map with the critical point `0`, normalized -/
lemma nm_nrm {g : ℂ → ℂ} (h : AnalyticAt ℂ g 0) (h1 : deriv g 0 = 0) (h2 : cf g ≠ 0) : Nrm (nm g) := by
  have hd : HasDerivAt (fun z : ℂ => z / cf g) (1 / cf g) 0 := (hasDerivAt_id _).div_const _
  have h' : AnalyticAt ℂ g (0 / cf g) := by rwa [zero_div]
  have ha : AnalyticAt ℂ (nm g) 0 := analyticAt_const.mul (h'.comp (f := fun z : ℂ => z / cf g) (analyticAt_id.div_const))
  have h3' := h.differentiableAt.hasDerivAt
  rw [h1] at h3'
  have h3 : HasDerivAt g 0 (0 / cf g) := by rwa [zero_div]
  have h4 := (h3.comp (0 : ℂ) hd).const_mul (cf g)
  rw [zero_mul, mul_zero] at h4
  have hcf : cf (nm g) = 1 := by rw [nm_eq, cf_sc (inv_ne_zero h2), inv_mul_cancel₀ h2]
  exact Ly.nrm_of ha h4.deriv (by rw [cf] at hcf; linear_combination 2 * hcf)

lemma cf_ne {g : ℂ → ℂ} {X Y : Set ℂ} (h : QL g X Y) : cf g ≠ 0 := by
  obtain ⟨a, ha, hn⟩ := exists_nrm h
  have h1 := h.sc ha
  have h2 := Ly.nrm_two (h1.diff.analyticAt (h1.isOpen.mem_nhds h1.zero_mem)) hn
  have h3 := cf_sc ha g
  intro h0
  rw [h0, mul_zero, cf, h2] at h3
  norm_num at h3

lemma sc_nm {g : ℂ → ℂ} (h : cf g ≠ 0) : sc (cf g) (nm g) = g := funext fun z => by rw [HC.sc, nm, mul_div_cancel_left₀ _ h, inv_mul_cancel_left₀ h]

/-! ## 3. Families -/

/-- **a restriction of `F t` to a part of `X` is quadratic-like and hybrid equivalent to `z ^ 2 + y`** -/
def HasCls (F : ℂ → ℂ → ℂ) (X : Set ℂ) (t y : ℂ) : Prop := ∃ X' Y', QL (F t) X' Y' ∧ X' ⊆ X ∧ Cls y (F t) X'

/-- **a holomorphic family of maps with the critical point `0` through a quadratic-like map of the class `x`, that meets each class at most once near `t = 0`** -/
structure QFam (x : ℂ) (F : ℂ → ℂ → ℂ) (X Y : Set ℂ) : Prop where
  ql : QL (F 0) X Y
  cls : Cls x (F 0) X
  an : ∀ z ∈ X, AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (0, z)
  crit : ∀ᶠ t in 𝓝 (0 : ℂ), deriv (F t) 0 = 0
  inj : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), ∀ y : M, y ∈ Idx → HasCls F X p.1 y → HasCls F X p.2 y → p.1 = p.2

/-- the quadratic family -/
theorem quad_fam (x : M) : QFam x (fun t z => z ^ 2 + (x + t)) (ball 0 8) (ball x 64) := by
  have e : (fun z : ℂ => z ^ 2 + ((x : ℂ) + 0)) = f x := funext fun z => by simp [f]
  have key : ∀ (t : ℂ) (y : M), HasCls (fun t z => z ^ 2 + (x + t)) (ball 0 8) t y → (y : ℂ) = x + t := fun t y ⟨X', Y', h1, h2, h3⟩ => by
    have h1 : QL (f (x + t)) X' Y' := h1
    have h3 : Cls y (f (x + t)) X' := h3
    have hM : (x : ℂ) + t ∈ M := by
      show Bornology.IsBounded (range fun n => (f ((x : ℂ) + t))^[n] 0)
      refine (isBounded_ball (x := (0 : ℂ)) (r := 8)).subset ?_
      rintro _ ⟨n, rfl⟩; exact h2 (h3.1 n)
    have hq2 := f_ql (norm_two hM)
    have hKK := McM.mcm511 _ _ _ _ _ hq2 h1 h2
    have hx2 : Cls y (f (x + t)) (ball 0 8) := by rw [Cls] at h3 ⊢; rwa [← hKK]
    exact congrArg Subtype.val (cls_inj (y := y) (y' := ⟨x + t, hM⟩) hq2 hx2 (f_cls hM (Lg.fj_conn hM)))
  refine ⟨by rw [e]; exact f_ql (norm_two x.2), by rw [e]; exact f_cls x.2 (Lg.fj_conn x.2), fun z _ => (analyticAt_snd.pow 2).add (analyticAt_const.add analyticAt_fst), .of_forall fun t => by simp, .of_forall fun p y _ h1 h2 => ?_⟩
  exact add_left_cancel ((key _ _ h1).symm.trans (key _ _ h2))

/-- **a family, normalized, is a curve in a slice** -/
theorem QFam.curve {x : M} {F : ℂ → ℂ → ℂ} {X Y : Set ℂ} (H : QFam x F X Y) : ∃ (g : ℂ → ℂ) (U V' Q : Set ℂ) (u : ℂ → Tan U), Curve x g V' Q u ∧ ∀ᶠ t in 𝓝 (0 : ℂ), ∀ y : M, mrk Q u t y → HasCls F X t y := by
  have hX : IsOpen X := H.ql.isOpen
  have h0X : (0 : ℂ) ∈ X := H.ql.zero_mem
  set c : ℂ → ℂ := fun t => cf (F t) with hc
  have hc0 : c 0 ≠ 0 := cf_ne H.ql
  have hca : AnalyticAt ℂ c 0 := ((an_snd (an_snd (H.an 0 h0X))).comp (f := fun t : ℂ => (t, (0 : ℂ))) (analyticAt_id.prod analyticAt_const)).div_const
  have a0 : AnalyticAt ℂ (F 0) 0 := (H.an 0 h0X).comp (f := fun z : ℂ => ((0 : ℂ), z)) (analyticAt_const.prod analyticAt_id)
  -- the slice
  have q1 : QL (nm (F 0)) (pre (c 0)⁻¹ X) (pre (c 0)⁻¹ Y) := by rw [nm_eq]; exact H.ql.sc (inv_ne_zero hc0)
  have q2 : Cls x (nm (F 0)) (pre (c 0)⁻¹ X) := by rw [nm_eq]; exact H.cls.sc (inv_ne_zero hc0)
  have q3 : Nrm (nm (F 0)) := nm_nrm a0 H.crit.self_of_nhds hc0
  obtain ⟨U, Q, h', ψ, φ, R, S, -, b1, -, b3⟩ := exists_slice q1 q3 q2 isOpen_univ (subset_univ _)
  have hb1 : closure U ⊆ pre (c 0)⁻¹ X := fun z hz => (b1 hz).2
  obtain ⟨W, hW⟩ := S.src
  have hU := hW.isOpen
  have hbU : Bornology.IsBounded U := hW.2.1.isBounded.subset subset_closure
  have h0U : (0 : ℂ) ∈ U := hW.zero_mem
  obtain ⟨T, t1, t2, t3⟩ := good_near S
  have hdX : ∀ z ∈ closure U, z / c 0 ∈ X := fun z hz => by rw [div_eq_inv_mul]; exact hb1 hz
  have hct : ∀ z : ℂ, Tendsto (fun p : ℂ × ℂ => p.2 / c p.1) (𝓝 0 ×ˢ 𝓝 z) (𝓝 (z / c 0)) := fun z => tendsto_snd.div (hca.continuousAt.tendsto.comp tendsto_fst) hc0
  -- the normalized maps
  have an : ∀ z ∈ closure U, AnalyticAt ℂ (fun p : ℂ × ℂ => nm (F p.1) p.2) (0, z) := fun z hz => by
    have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => c p.1) (0, z) := AnalyticAt.comp (g := c) (f := Prod.fst) (x := ((0 : ℂ), z)) hca analyticAt_fst
    exact h1.mul ((H.an _ (hdX z hz)).comp (f := fun p : ℂ × ℂ => (p.1, p.2 / c p.1)) (x := ((0 : ℂ), z)) (analyticAt_fst.prod (analyticAt_snd.div h1 hc0)))
  have e1 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ z ∈ closure U, AnalyticAt ℂ (fun p : ℂ × ℂ => nm (F p.1) p.2) (t, z) := tube hbU.isCompact_closure fun z hz => by
    rw [← nhds_prod_eq]; exact (an z hz).eventually_analyticAt
  have e2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ z ∈ closure U, z / c t ∈ X := tube hbU.isCompact_closure fun z hz => (hct z).eventually (hX.mem_nhds (hdX z hz))
  have e3 : ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ (F t) 0 := by
    have h1 : ContinuousAt (fun t : ℂ => (t, (0 : ℂ))) 0 := by fun_prop
    filter_upwards [h1.eventually (H.an 0 h0X).eventually_analyticAt] with t ht
    exact ht.comp (f := fun z : ℂ => (t, z)) (analyticAt_const.prod analyticAt_id)
  have hcn : ContinuousOn (fun z => ‖nm (F 0) z‖) (closure U) := fun z hz => ((an z hz).comp (f := fun z : ℂ => ((0 : ℂ), z)) (analyticAt_const.prod analyticAt_id)).continuousAt.norm.continuousWithinAt
  obtain ⟨C, hC⟩ := hbU.isCompact_closure.exists_bound_of_continuousOn hcn
  obtain ⟨R', hR'⟩ := hbU.isCompact_closure.exists_bound_of_continuousOn (f := fun z : ℂ => z ^ 2) (by fun_prop)
  have e4 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ z ∈ closure U, ‖nm (F t) z‖ < C + 1 := tube hbU.isCompact_closure fun z hz => by
    rw [← nhds_prod_eq]
    refine (an z hz).continuousAt.norm.eventually_lt_const ?_
    have := hC z hz
    rw [norm_norm] at this
    exact lt_of_le_of_lt this (lt_add_one C)
  set u : ℂ → Tan U := fun t => res U (nm (F t)) with hu
  obtain ⟨δ, hδ, hD⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e3.and (e4.and (H.crit.and (hca.continuousAt.eventually_ne hc0)))))
  have hfn : ∀ t ∈ ball (0 : ℂ) δ, ∀ z ∈ closure U, fn (u t) z = nm (F t) z := fun t ht => by
    obtain ⟨d1, d2, -, d4, d5⟩ := hD t ht
    exact res_eq hbU (fun z hz => (d1 z hz).comp (f := fun z : ℂ => (t, z)) (analyticAt_const.prod analyticAt_id)) (nm_nrm d2 d4 d5)
  have hd : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ u t := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hδ)] with t ht
    have hsub : ball t (δ / 2) ⊆ ball 0 δ := ball_subset_ball' (by have := mem_ball.1 ht; linarith)
    refine tan_diff hU h0U (half_pos hδ) (C := C + 1 + R') (fun s hs => ?_) fun z hz s hs => ?_
    · have a1 := (norm_nonneg _).trans_lt ((hD s (hsub hs)).2.2.1 0 (subset_closure h0U))
      have a2 := (norm_nonneg _).trans (hR' 0 (subset_closure h0U))
      refine (BoundedContinuousFunction.norm_le (by linarith)).2 fun z => ?_
      have a3 := (hD s (hsub hs)).2.2.1 z z.2
      rw [← hfn s (hsub hs) z z.2, fn_of _ z.2] at a3
      have a4 := norm_sub_le ((u s).1 z + (z : ℂ) ^ 2) ((z : ℂ) ^ 2)
      rw [add_sub_cancel_right] at a4
      have a5 := hR' z z.2
      exact a4.trans (by have : ‖(u s).1 z + (z : ℂ) ^ 2‖ < C + 1 := a3
                         linarith)
    · have h1 : DifferentiableAt ℂ (fun s => nm (F s) z) s := (((hD s (hsub hs)).1 z hz).comp (f := fun s : ℂ => (s, z)) (analyticAt_id.prod analyticAt_const)).differentiableAt
      refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ball.mem_nhds (hsub hs)] with s' hs' using hfn s' hs' z hz
  have hu0 : u 0 = h' := tan_ext fun z hz => by rw [hfn 0 (mem_ball_self hδ) z hz, b3 z hz]
  -- the classes
  have key : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ y : M, mrk Q u t y → HasCls F X t y := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), Good U Q T (u t) := hd.self_of_nhds.continuousAt.eventually (by rw [hu0]; exact t3)
    filter_upwards [h1, e2, ball_mem_nhds (0 : ℂ) hδ] with t k1 k2 k3 y hy
    have hct0 := (hD t k3).2.2.2.2
    have hcU : cs (fn (u t)) U Q ⊆ closure U := fun z hz => subset_closure (cs_subset _ _ _ hz).1
    have he : EqOn (fn (u t)) (nm (F t)) (cs (fn (u t)) U Q) := fun z hz => hfn t k3 z (hcU hz)
    have h2 := (k1.ql.congr he).sc hct0
    have h3 := (hy.transfer (Kf_congr he).symm k1.ql.isOpen Kf_subset he : Cls y (nm (F t)) (cs (fn (u t)) U Q)).sc hct0
    rw [sc_nm hct0] at h2 h3
    refine ⟨_, _, h2, fun z hz => ?_, h3⟩
    have := k2 _ (hcU hz)
    rwa [mul_div_cancel_left₀ _ hct0] at this
  refine ⟨_, U, _, Q, u, curve_of q1 S hb1 b3 hu0 hd ?_, key⟩
  have k1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), _ := continuousAt_fst.eventually key
  have k2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), _ := continuousAt_snd.eventually key
  filter_upwards [k1, k2, H.inj] with p p1 p2 p3 y hy h1 h2 using p3 y hy (p1 y h1) (p2 y h2)

/-! ## 4. Universality -/

/-- **Universality for families.** For each word `v ≠ []` with the fixed point `x` of its tuning map `τ` there is one number `ζ`, `‖ζ‖ > 1`, the limit of the ratios of the distances of the parameters `τ ^ k w` from `x` in the quadratic family, such that
in every holomorphic family `F t` through a quadratic-like map of the class `x`, that meets each class at most once near `t = 0`, there are parameters `t k → 0`, unique for large `k`, for which `F (t k)` is hybrid equivalent to `z ^ 2 + τ ^ k w`, and `t k / t (k + 1) → ζ`. -/
theorem universal_fam {v : List (𝕋).P} (hv : v ≠ []) {x : M} (hx : (𝕋).comp v x = x) : ∃ ζ : ℂ, 1 < ‖ζ‖ ∧
    (∀ w ∈ Idx, w ≠ x → Tendsto (fun k => (((𝕋).comp v)^[k] w - x : ℂ) / (((𝕋).comp v)^[k + 1] w - x)) atTop (𝓝 ζ)) ∧
    ∀ (F : ℂ → ℂ → ℂ) (X Y : Set ℂ), QFam x F X Y → ∀ w ∈ Idx, w ≠ x →
      ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 0) ∧ (∀ᶠ k in atTop, t k ≠ 0 ∧ HasCls F X (t k) (((𝕋).comp v)^[k] w : M)) ∧ Tendsto (fun k => t k / t (k + 1)) atTop (𝓝 ζ) ∧
        ∀ s : ℕ → ℂ, Tendsto s atTop (𝓝 0) → (∀ᶠ k in atTop, HasCls F X (s k) (((𝕋).comp v)^[k] w : M)) → ∀ᶠ k in atTop, s k = t k := by
  obtain ⟨ζ, h1, h2, H⟩ := universal hv hx
  refine ⟨ζ, h1, h2, fun F X Y hF w hw hwx => ?_⟩
  obtain ⟨g, U, V', Q, u, C, hC⟩ := hF.curve
  obtain ⟨t, t1, t2, t3, -⟩ := H g U V' Q u C w hw hwx
  have t4 : ∀ᶠ k in atTop, t k ≠ 0 ∧ HasCls F X (t k) (((𝕋).comp v)^[k] w : M) := by
    filter_upwards [t2, t1.eventually hC] with k k1 k2 using ⟨k1.1, k2 _ k1.2⟩
  refine ⟨t, t1, t4, t3, fun s s1 s2 => ?_⟩
  filter_upwards [(s1.prodMk_nhds t1).eventually hF.inj, s2, t4] with k k1 k2 k3 using k1 _ (idx_iter v hw k) k2 k3.2

/-- from the ratios of a sequence to the ratios of its differences -/
lemma diff_ratio {t : ℕ → ℂ} (h0 : ∀ᶠ k in atTop, t k ≠ 0) {ζ : ℂ} (hζ : 1 < ‖ζ‖) (h : Tendsto (fun k => t k / t (k + 1)) atTop (𝓝 ζ)) : Tendsto (fun k => (t k - t (k + 1)) / (t (k + 1) - t (k + 2))) atTop (𝓝 ζ) := by
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (one_pos.trans hζ)
  have hζ1 : ζ ≠ 1 := fun h => by rw [h, norm_one] at hζ; exact lt_irrefl _ hζ
  have hd : (1 : ℂ) - ζ⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hζ1 (inv_eq_one.1 h.symm)
  have h2 := ((h.sub_const 1).div (tendsto_const_nhds.sub ((h.comp (tendsto_add_atTop_nat 1)).inv₀ hζ0)) hd)
  rw [show (ζ - 1) / (1 - ζ⁻¹) = ζ by rw [div_eq_iff hd]; field_simp] at h2
  refine h2.congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h0] with k e2
  simp only [Pi.div_apply, comp_apply, inv_div]
  rw [Nat.add_assoc, div_sub_one e2, one_sub_div e2, div_div_div_cancel_right₀ e2]

/-- `feigenbaum_univ`, with the limit of the parameters: the fixed point of the period doubling map -/
theorem feigenbaum_univ_fix : ∃ (c : ℕ → ℝ) (c' δ : ℝ), (∀ i, (𝕋).period i = 2 → ∀ x : M, (𝕋).comp [i] x = x → (x : ℂ) = c') ∧ (c 0 = 0 ∧ StrictAnti c ∧ Tendsto c atTop (𝓝 c') ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + c k) 0 = 2 ^ k) ∧ 1 < δ ∧
    Tendsto (fun k => (c k - c (k + 1)) / (c (k + 1) - c (k + 2))) atTop (𝓝 δ)) ∧
    ∀ (F : ℂ → ℂ → ℂ) (X Y : Set ℂ), QFam c' F X Y → ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 0) ∧ (∀ᶠ k in atTop, HasCls F X (t k) (c k) ∧ minimalPeriod (F (t k)) 0 = 2 ^ k) ∧
      Tendsto (fun k => (t k - t (k + 1)) / (t (k + 1) - t (k + 2))) atTop (𝓝 (δ : ℂ)) ∧ ∀ s : ℕ → ℂ, Tendsto s atTop (𝓝 0) → (∀ᶠ k in atTop, HasCls F X (s k) (c k)) → ∀ᶠ k in atTop, s k = t k := by
  obtain ⟨i, hi, hr, hu⟩ := doubling
  have hv := List.cons_ne_nil i []
  obtain ⟨x, hx, -, hxu⟩ := exists_fix hv
  obtain ⟨ζ, hζ, hl, H⟩ := universal_fam hv hx
  obtain ⟨c, δ, rfl, hc, c0, c1, c2, c3, c4⟩ := feig_pts hi hr hu hζ (scale_diff hx hζ hl)
  set z : M := ⟨0, zero_mem_M⟩ with hz
  have hzI : z ∈ Idx := .inr ⟨1, one_pos, by simp [f, hz]⟩
  have hinj : c 1 ≠ c 0 := (c1 one_pos).ne
  have hzx : z ≠ x := fun h => hinj (by
    have h1 := hc 1; have h2 := hc 0
    rw [iterate_one, h, hx] at h1
    rw [iterate_zero_apply, h] at h2
    exact_mod_cast h1.trans h2.symm)
  -- the limit is real
  have hlim : Tendsto (fun k => (c k : ℂ)) atTop (𝓝 (x : ℂ)) := by
    simp only [hc]
    exact (continuous_subtype_val.tendsto x).comp (iter_lim hv hx z)
  have hre : Tendsto c atTop (𝓝 (x : ℂ).re) := ((Complex.continuous_re.tendsto _).comp hlim).congr fun k => by simp
  have hxr : (((x : ℂ).re : ℝ) : ℂ) = x := tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp hre) hlim
  refine ⟨c, (x : ℂ).re, δ, fun j hj x' hx' => ?_, ⟨c0, c1, hre, c2, c3, c4⟩, fun F X Y hF => ?_⟩
  · obtain rfl := hu j hj
    rw [hxr, hxu x' hx']
  rw [hxr] at hF
  obtain ⟨t, t1, t2, t3, t4⟩ := H F X Y hF z hzI hzx
  simp only [← hc] at t2 t4
  refine ⟨t, t1, t2.mono fun k hk => ⟨hk.2, ?_⟩, diff_ratio (t2.mono fun k hk => hk.1) hζ t3, t4⟩
  obtain ⟨X', Y', h1, -, h3⟩ := hk.2
  rw [hc k] at h3
  have h5 := dbl_per hi k
  have h6 : ∀ n, (F (t k))^[n] 0 = 0 ↔ 2 ^ k ∣ n := fun n => (Lg.cls_per h1 h3 n).trans (h5 n)
  exact Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd ((h6 _).2 dvd_rfl)) ((h6 _).1 iterate_minimalPeriod)

/-- **Feigenbaum universality.** There are real numbers `0 = c 0 > c 1 > c 2 > …` with the limit `c'`, such that `0` is periodic with the exact period `2 ^ k` under `z ↦ z ^ 2 + c k`, and the ratios of the successive distances converge to a number `δ > 1`.
In **every** holomorphic family `F t` with the critical point `0`, through a quadratic-like map hybrid equivalent to `z ^ 2 + c'`, that meets each class at most once near `t = 0`, there are parameters `t k → 0`, for which `F (t k)` is hybrid equivalent to `z ^ 2 + c k` on a part of `X`
(so `0` has the exact period `2 ^ k` under `F (t k)`), and **the ratios of their successive distances converge to the same `δ`**. -/
theorem feigenbaum_univ : ∃ (c : ℕ → ℝ) (c' δ : ℝ), (c 0 = 0 ∧ StrictAnti c ∧ Tendsto c atTop (𝓝 c') ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + c k) 0 = 2 ^ k) ∧ 1 < δ ∧
    Tendsto (fun k => (c k - c (k + 1)) / (c (k + 1) - c (k + 2))) atTop (𝓝 δ)) ∧
    ∀ (F : ℂ → ℂ → ℂ) (X Y : Set ℂ), QFam c' F X Y → ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 0) ∧ (∀ᶠ k in atTop, HasCls F X (t k) (c k) ∧ minimalPeriod (F (t k)) 0 = 2 ^ k) ∧
      Tendsto (fun k => (t k - t (k + 1)) / (t (k + 1) - t (k + 2))) atTop (𝓝 (δ : ℂ)) ∧ ∀ s : ℕ → ℂ, Tendsto s atTop (𝓝 0) → (∀ᶠ k in atTop, HasCls F X (s k) (c k)) → ∀ᶠ k in atTop, s k = t k := by
  obtain ⟨c, c', δ, -, h⟩ := feigenbaum_univ_fix
  exact ⟨c, c', δ, h⟩

end MLC.Ar
