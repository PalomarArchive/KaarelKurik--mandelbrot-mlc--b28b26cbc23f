module

public import MLC.ArK

@[expose] public section

/-! # Area of the boundary of `M`, XII: the two ends, and tuning maps preserve area zero

* `curve_of`: a curve of a slice that meets each class once is a `Curve`;
* `quad_end`: at `f_y`, a set that is null near `y` is null for the quadratic family;
* `quad_curve`, `ren_curve`: the quadratic family near `y`, and the return maps near a point of a copy, as curves;
* `ren_end`: a set that is null at the return map of a parameter `c₀` of a copy has, near the preimage of `c₀`, an image of area zero under the tuning map;
* `push_word`: **the tuning map of every word takes subsets of `∂M` of area zero, without `1/4`, to sets of area zero.** -/

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Ly MLC.Lg MLC.PrimCopy MLC.Fib MLC.ParamFacts
open MLC.Tun (Po Co Kn Tuned q4 HRes)

variable {y₀ : M} {g : ℂ → ℂ} {U Q T V' V : Set ℂ}

/-- **the filled sets are upper semicontinuous in a slice** -/
theorem kf_near (hU : IsOpen U) (hQU : Q ⊆ U) (hT : IsCompact T) (hTQ : T ⊆ Q) {h₀ : Tan U} (hG : ∀ᶠ h in 𝓝 h₀, Good U Q T h) {O : Set ℂ} (hO : IsOpen O) (hK : Kf (fn h₀) (cs (fn h₀) U Q) ⊆ O) :
    ∀ᶠ h in 𝓝 h₀, Kf (fn h) (cs (fn h) U Q) ⊆ O := by
  by_contra hcon
  obtain ⟨h, hl, hs⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hcon).and_eventually hG)
  have h3 : ∀ n, ∃ z ∈ Kf (fn (h n)) (cs (fn (h n)) U Q), z ∉ O := fun n => not_subset.1 (hs n).1
  choose z hz hzO using h3
  have hzT : ∀ n k, (fn (h n))^[k] (z n) ∈ T := fun n k => (hs n).2.sub (subset_closure (hz n k))
  obtain ⟨w, hw, φ, hφ, hlim⟩ := hT.tendsto_subseq fun n => hzT n 0
  have hl' := hl.comp hφ.tendsto_atTop
  have key : ∀ k, (fn h₀)^[k] w ∈ T ∧ Tendsto (fun n => (fn (h (φ n)))^[k] (z (φ n))) atTop (𝓝 ((fn h₀)^[k] w)) := fun k => by
    induction k with
    | zero => exact ⟨hw, hlim⟩
    | succ k ih =>
      have h4 := eval_lim hU hl' (hQU (hTQ ih.1)) ih.2
      simp only [Function.iterate_succ_apply']
      refine ⟨hT.isClosed.mem_of_tendsto h4 (.of_forall fun n => ?_), h4⟩
      have := hzT (φ n) (k + 1)
      rwa [Function.iterate_succ_apply'] at this
  have hwK : w ∈ Kf (fn h₀) (cs (fn h₀) U Q) := fun k => hG.self_of_nhds.full _ (key k).1 (by have := hTQ (key (k + 1)).1; rwa [Function.iterate_succ_apply'] at this)
  obtain ⟨n, hn⟩ := (hlim.eventually_mem (hO.mem_nhds (hK hwK))).exists
  exact hzO _ hn

/-- **a curve of a slice that meets each class once** -/
theorem curve_of (hg : QL g V' V) {h' : Tan U} (S : Slice y₀ U Q h') (hUV : closure U ⊆ V') (he : ∀ z ∈ closure U, fn h' z = g z) {γ : ℂ → Tan U} (h0 : γ 0 = h') (hd : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ γ t)
    (hi : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), ∀ x ∈ Idx, Cls x (fn (γ p.1)) (cs (fn (γ p.1)) U Q) → Cls x (fn (γ p.2)) (cs (fn (γ p.2)) U Q) → p.1 = p.2) : Curve y₀ g V' Q γ := by
  obtain ⟨W, hW⟩ := S.src
  have hcU : cs (fn h') U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have he' : EqOn (fn h') g (cs (fn h') U Q) := fun z hz => he z (subset_closure (hcU hz))
  refine ⟨hW.isOpen, subset_closure.trans S.subQ, hd, by rw [h0]; exact good_near S, by rw [h0]; exact he, ?_, by rw [h0]; exact S.cls, hi⟩
  rw [h0, Kf_congr he']
  exact (McM.mcm511 _ _ _ _ _ hg (S.ql.congr he') fun z hz => hUV (subset_closure (hcU hz))).symm

/-! ## 1. The quadratic family -/

/-- the constant direction -/
lemma exists_one (hb : Bornology.IsBounded U) : ∃ e : Tan U, ∀ (h : Tan U) (d : ℂ), ∀ z ∈ closure U, fn (h + d • e) z = fn h z + d := by
  obtain ⟨e, he⟩ := exists_tan (U := U) hb (F := fun _ => 1) diffContOnCl_const (by simpa using Asymptotics.isBigO_zero _ _)
  refine ⟨e, fun h d z hz => ?_⟩
  rw [fn_of _ hz, fn_of _ hz]
  have h1 : (h + d • e).1 ⟨z, hz⟩ = h.1 ⟨z, hz⟩ + d * e.1 ⟨z, hz⟩ := rfl
  rw [h1, he]; ring

/-- **the quadratic family as a curve** -/
theorem quad_curve (y : M) : ∃ (U Q : Set ℂ) (γ : ℂ → Tan U), Curve y (f y) (ball 0 8) Q γ ∧ ∀ᶠ d in 𝓝 (0 : ℂ), ∀ x : M, mrk Q γ d x → (x : ℂ) = y + d := by
  have hy2 := norm_two y.2
  have hcl : Cls y (f y) (ball 0 8) := f_cls y.2 (Lg.fj_conn y.2)
  obtain ⟨U, Q, h', ψ, φ, R, S, -, b1, -, b3⟩ := exists_slice (f_ql hy2) f_nrm hcl isOpen_univ (subset_univ _)
  have hb1 : closure U ⊆ ball 0 8 := fun z hz => (b1 hz).2
  obtain ⟨W, hW⟩ := S.src
  have hbU : Bornology.IsBounded U := hW.2.1.isBounded.subset subset_closure
  obtain ⟨e, he⟩ := exists_one hbU
  obtain ⟨T, t1, t2, t3⟩ := good_near S
  have hγ : Continuous fun d : ℂ => h' + d • e := by fun_prop
  have hcU : ∀ d : ℂ, cs (fn (h' + d • e)) U Q ⊆ U := fun d z hz => (cs_subset _ _ _ hz).1
  have hfe : ∀ d : ℂ, EqOn (fn (h' + d • e)) (f (y + d)) (cs (fn (h' + d • e)) U Q) := fun d z hz => by
    rw [he _ _ _ (subset_closure (hcU d hz)), b3 z (subset_closure (hcU d hz))]; simp only [f]; ring
  -- the class of the restriction
  have key : ∀ᶠ d in 𝓝 (0 : ℂ), ∀ x : M, Cls x (fn (h' + d • e)) (cs (fn (h' + d • e)) U Q) → (x : ℂ) = y + d := by
    have h1 : ∀ᶠ d in 𝓝 (0 : ℂ), Good U Q T (h' + d • e) := (hγ.tendsto' 0 h' (by simp)).eventually t3
    filter_upwards [h1] with d hd x hx
    have hq := hd.ql.congr (hfe d)
    have hx' : Cls x (f (y + d)) (cs (fn (h' + d • e)) U Q) := hx.transfer (Kf_congr (hfe d)).symm hd.ql.isOpen Kf_subset (hfe d)
    have hM : (y : ℂ) + d ∈ M := by
      show Bornology.IsBounded (range fun n => (f ((y : ℂ) + d))^[n] 0)
      refine hbU.subset ?_
      rintro _ ⟨n, rfl⟩; exact hcU d (hx'.1 n)
    have hq2 := f_ql (norm_two hM)
    have hKK := McM.mcm511 _ _ _ _ _ hq2 hq fun z hz => hb1 (subset_closure (hcU d hz))
    have hx2 : Cls x (f (y + d)) (ball 0 8) := by rw [Cls] at hx' ⊢; rwa [← hKK]
    exact congrArg Subtype.val (cls_inj (y := x) (y' := ⟨y + d, hM⟩) hq2 hx2 (f_cls hM (Lg.fj_conn hM)))
  refine ⟨U, Q, fun d => h' + d • e, curve_of (f_ql hy2) S hb1 b3 (by simp) (Eventually.of_forall fun t => by fun_prop) ?_, key⟩
  have h2 : Tendsto Prod.fst (𝓝 ((0 : ℂ), (0 : ℂ))) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have h3 : Tendsto Prod.snd (𝓝 ((0 : ℂ), (0 : ℂ))) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
  filter_upwards [h2.eventually key, h3.eventually key] with p a1 a2 x _ hx hx'
  exact add_left_cancel ((a1 x hx).symm.trans (a2 x hx'))

/-- **the quadratic end** -/
theorem quad_end (y : M) {E : Set ℂ} (h0 : volume E = 0) : Nul {x : M | (x : ℂ) ∈ E} y (f y) (ball 0 8) := by
  obtain ⟨U, Q, γ, C, key⟩ := quad_curve y
  refine ⟨U, Q, γ, C, _, key, measure_mono_null (t := (fun d => (y : ℂ) + d) ⁻¹' E) ?_ (by rw [measure_preimage_add]; exact h0)⟩
  rintro d ⟨⟨x, hx, -, hc⟩, hd⟩
  show (y : ℂ) + d ∈ E
  rw [← hd x hc]; exact hx

/-! ## 2. The return maps near a copy -/

local notation "𝕋" => MLC.Tn.TT Tn.dht

/-- the coefficient of the return map is not `0` over a copy -/
lemma A_ne {n : ℕ} {c : ℂ} (h : Renorm c n) : A n c ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ two_ne_zero) (Finset.prod_ne_zero_iff.2 fun j hj => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
  exact Fbr.ren_orbit h h1 h2 (Nat.zero_le _)

lemma ev_mem {F : ℂ × ℂ → ℂ} {S : Set ℂ} {q₀ : ℂ × ℂ} (hF : ContinuousAt F q₀) (hS : IsOpen S) (h : F q₀ ∈ S) : ∀ᶠ q in 𝓝 q₀, F q ∈ S := hF.eventually (hS.mem_nhds h)

/-- the source of the restriction of `f_c^p` that belongs to the point `c` of the curve of return maps -/
def Src (p : ℕ) (U Q : Set ℂ) (c : ℂ) : Set ℂ := pre (A p c) (cs (fn (hR p U c)) U Q)

lemma sc_Ret {p : ℕ} {c : ℂ} (hc : A p c ≠ 0) : sc (A p c) (Ret p c) = (f c)^[p] := by
  funext z; rw [sc, Ret_apply, mul_div_cancel_left₀ _ hc, inv_mul_cancel_left₀ hc]

lemma hR_eqOn {p : ℕ} {c : ℂ} (hp1 : 1 ≤ p) (hbU : Bornology.IsBounded U) (hc : A p c ≠ 0) : EqOn (fn (hR p U c)) (Ret p c) (cs (fn (hR p U c)) U Q) :=
  fun _ hz => fn_hR hp1 hbU hc (subset_closure (cs_subset _ _ _ hz).1)

lemma src_kf {p : ℕ} {c z : ℂ} (hp1 : 1 ≤ p) (hbU : Bornology.IsBounded U) (hc : A p c ≠ 0) (hz : z ∈ Kf (f c)^[p] (Src p U Q c)) : A p c * z ∈ Kf (fn (hR p U c)) (cs (fn (hR p U c)) U Q) := by
  rw [Src, ← sc_Ret hc, Kf_sc hc, ← Kf_congr (hR_eqOn hp1 hbU hc)] at hz
  exact hz

lemma src_ql {p : ℕ} {c : ℂ} (hp1 : 1 ≤ p) (hbU : Bornology.IsBounded U) (hc : A p c ≠ 0) (hg : Good U Q T (hR p U c)) :
    QL (f c)^[p] (Src p U Q c) (pre (A p c) Q) ∧ ∀ x : ℂ, Cls x (fn (hR p U c)) (cs (fn (hR p U c)) U Q) ↔ Cls x (f c)^[p] (Src p U Q c) := by
  have he := hR_eqOn (Q := Q) hp1 hbU hc
  refine ⟨by have := (hg.ql.congr he).sc hc; rwa [sc_Ret hc] at this, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 : Cls x (Ret p c) (cs (fn (hR p U c)) U Q) := hx.transfer (Kf_congr he).symm hg.ql.isOpen Kf_subset he
    have := h1.sc hc; rwa [sc_Ret hc] at this
  · have h1 := hx.sc (inv_ne_zero hc)
    have h2 : pre (A p c)⁻¹ (Src p U Q c) = cs (fn (hR p U c)) U Q := by
      ext z; show A p c * ((A p c)⁻¹ * z) ∈ cs (fn (hR p U c)) U Q ↔ _; rw [mul_inv_cancel_left₀ hc]
    rw [h2] at h1
    exact Cls.transfer h1 (Kf_congr he) hg.ql.isOpen Kf_subset he.symm

/-- the open conditions on `A(c) v` and `A(c) f_c^p(v)` persist, uniformly for `v` in a compact set -/
lemma ret_ev {p : ℕ} {c₀ : ℂ} {C X Y : Set ℂ} (hC : IsCompact C) (hX : IsOpen X) (hY : IsOpen Y) (h1 : ∀ v ∈ C, A p c₀ * v ∈ X) (h2 : ∀ v ∈ C, A p c₀ * (f c₀)^[p] v ∈ Y) :
    ∀ᶠ c in 𝓝 c₀, ∀ v ∈ C, A p c * v ∈ X ∧ A p c * (f c)^[p] v ∈ Y := by
  have k1 : Continuous fun q : ℂ × ℂ => A p q.1 * q.2 := ((continuous_A p).comp continuous_fst).mul continuous_snd
  have k2 : Continuous fun q : ℂ × ℂ => A p q.1 * (f q.1)^[p] q.2 := ((continuous_A p).comp continuous_fst).mul (continuous_iter p)
  refine hC.eventually_forall_of_forall_eventually (P := fun c v => A p c * v ∈ X ∧ A p c * (f c)^[p] v ∈ Y) fun v hv => ?_
  exact (ev_mem (q₀ := (c₀, v)) k1.continuousAt hX (h1 v hv)).and (ev_mem (q₀ := (c₀, v)) k2.continuousAt hY (h2 v hv))

lemma ratio_ev {p : ℕ} {c₀ : ℂ} {C O : Set ℂ} (hA : A p c₀ ≠ 0) (hC : IsCompact C) (hO : IsOpen O) (h : C ⊆ O) : ∀ᶠ c in 𝓝 c₀, ∀ v ∈ C, A p c₀ * v / A p c ∈ O := by
  have hcA := continuous_A p
  generalize A p = B at hA hcA ⊢
  refine hC.eventually_forall_of_forall_eventually (P := fun c v => B c₀ * v / B c ∈ O) fun v hv => ?_
  have k1 : ContinuousAt (fun q : ℂ × ℂ => B c₀ * q.2 / B q.1) (c₀, v) :=
    ContinuousAt.div (continuous_const.mul continuous_snd).continuousAt (hcA.comp continuous_fst).continuousAt hA
  have k2 : B c₀ * v / B c₀ ∈ O := by rw [mul_div_cancel_left₀ _ hA]; exact h hv
  exact ev_mem k1 hO k2

/-- **The return maps near `c₀` in one slice**: their restrictions are restrictions of `f_c^p` with the same class, with sources over a fixed neighborhood of the old filled set `K₀`, and with filled sets near `K₀`. -/
theorem ret_frame {p : ℕ} {c₀ : ℂ} {U₀ V₀ : Set ℂ} (hp1 : 1 ≤ p) (hA : A p c₀ ≠ 0) (hQ₀ : QL (f c₀)^[p] U₀ V₀) (hC₀ : Cls y₀ (f c₀)^[p] U₀) :
    ∃ (U Q : Set ℂ) (h' : Tan U), Slice y₀ U Q h' ∧ closure U ⊆ pre (A p c₀)⁻¹ U₀ ∧ (∀ z ∈ closure U, fn h' z = Ret p c₀ z) ∧ hR p U c₀ = h' ∧
      (∀ᶠ c in 𝓝 c₀, QL (f c)^[p] (Src p U Q c) (pre (A p c) Q) ∧ ∀ x : ℂ, Cls x (fn (hR p U c)) (cs (fn (hR p U c)) U Q) ↔ Cls x (f c)^[p] (Src p U Q c)) ∧
      (∃ O₀, IsOpen O₀ ∧ Kf (f c₀)^[p] U₀ ⊆ O₀ ∧ ∀ᶠ c in 𝓝 c₀, O₀ ⊆ Src p U Q c) ∧
      ∀ O, IsOpen O → Kf (f c₀)^[p] U₀ ⊆ O → ∀ᶠ c in 𝓝 c₀, Kf (f c)^[p] (Src p U Q c) ⊆ O := by
  -- the return map
  have hq := hQ₀.sc (inv_ne_zero hA)
  have hc := hC₀.sc (inv_ne_zero hA)
  change QL (Ret p c₀) _ _ at hq
  change Cls y₀ (Ret p c₀) _ at hc
  have hn := nrm_Ret hp1 hA
  obtain ⟨U, Q, h', ψ, φ, R, S, -, b1, b2, b3⟩ := exists_slice hq hn hc isOpen_univ (subset_univ _)
  have hb1 : closure U ⊆ pre (A p c₀)⁻¹ U₀ := fun z hz => (b1 hz).2
  obtain ⟨W, hW⟩ := S.src
  have hbU : Bornology.IsBounded U := hW.2.1.isBounded.subset subset_closure
  have hQU : Q ⊆ U := subset_closure.trans S.subQ
  obtain ⟨T, t1, t2, t3⟩ := good_near S
  have hAe : ∀ᶠ c in 𝓝 c₀, A p c ≠ 0 := (continuous_A p).continuousAt.eventually_ne hA
  have hh' : hR p U c₀ = h' := tan_ext fun z hz => by rw [fn_hR hp1 hbU hA hz, b3 z hz]
  have hl : Tendsto (hR p U) (𝓝 c₀) (𝓝 h') := by rw [← hh']; exact (hR_diff p U hA).continuousAt
  have hcU : ∀ h : Tan U, cs (fn h) U Q ⊆ U := fun h z hz => (cs_subset _ _ _ hz).1
  have hKc := hQ₀.isCompact_Kf
  set K₀ := Kf (f c₀)^[p] U₀ with hK₀
  have hAc : ContinuousAt (A p) c₀ := (continuous_A p).continuousAt
  -- the filled set of the slice
  have hKs : ∀ z, z ∈ Kf (fn h') (cs (fn h') U Q) ↔ z / A p c₀ ∈ K₀ := fun z => by
    have he' : EqOn (fn h') (Ret p c₀) (cs (fn h') U Q) := fun z hz => b3 z (subset_closure (hcU _ hz))
    rw [Kf_congr he', McM.mcm511 _ _ _ _ _ hq (S.ql.congr he') fun z hz => hb1 (subset_closure (hcU _ hz)), Ret, Kf_sc (inv_ne_zero hA)]
    show (A p c₀)⁻¹ * z ∈ K₀ ↔ _
    rw [div_eq_inv_mul]
  have hKs' : ∀ v ∈ K₀, A p c₀ * v ∈ Kf (fn h') (cs (fn h') U Q) := fun v hv => (hKs _).2 (by rwa [mul_div_cancel_left₀ _ hA])
  -- the restrictions near `c₀`
  have hgood : ∀ᶠ c in 𝓝 c₀, Good U Q T (hR p U c) := hl.eventually t3
  -- a fixed neighborhood of the little set is in all sources
  have hQo : IsOpen Q := by obtain ⟨⟨-, φ, -, h2, -⟩, -⟩ := S.ql; exact isOpen_unif h2
  have hso : IsOpen (pre (A p c₀) (cs (fn h') U Q)) := S.ql.isOpen.preimage (continuous_const.mul continuous_id)
  obtain ⟨C, hC, hKC, hCs⟩ := exists_compact_between hKc hso fun v hv => (Kf_subset (hKs' v hv) : A p c₀ * v ∈ cs (fn h') U Q)
  have F3 : ∀ᶠ c in 𝓝 c₀, ∀ v ∈ C, v ∈ pre (A p c) (cs (fn (hR p U c)) U Q) := by
    have h1 : ∀ᶠ c in 𝓝 c₀, ∀ v ∈ C, A p c * v ∈ cs (fn h') U Q ∧ A p c * (f c)^[p] v ∈ Q := by
      refine ret_ev hC S.ql.isOpen hQo hCs fun v hv => ?_
      have k3 : A p c₀ * v ∈ cs (fn h') U Q := hCs hv
      have := (cs_subset _ _ _ k3).2
      rwa [b3 _ (subset_closure (hcU _ k3)), Ret_apply, mul_div_cancel_left₀ _ hA] at this
    filter_upwards [h1, hgood, hAe] with c h2 hg hc v hv
    obtain ⟨k1, k2⟩ := h2 v hv
    have hG0 : Good U Q T h' := t3.self_of_nhds
    refine hg.full _ (hG0.sub (subset_closure k1)) ?_
    rwa [fn_hR hp1 hbU hc (subset_closure (hcU _ k1)), Ret_apply, mul_div_cancel_left₀ _ hc]
  -- the little sets are near the one of `c₀`
  have F4 : ∀ O, IsOpen O → K₀ ⊆ O → ∀ᶠ c in 𝓝 c₀, Kf (f c)^[p] (pre (A p c) (cs (fn (hR p U c)) U Q)) ⊆ O := fun O hO hKO => by
    obtain ⟨C₂, d1, d2, d3⟩ := exists_compact_between hKc hO hKO
    have h1 := hl.eventually (kf_near hW.isOpen hQU t1 t2 t3 (O := (fun z => z / A p c₀) ⁻¹' interior C₂) (isOpen_interior.preimage (continuous_id.div_const _)) fun z hz => d2 ((hKs z).1 hz))
    have h2 : ∀ᶠ c in 𝓝 c₀, ∀ v ∈ C₂, A p c₀ * v / A p c ∈ O := ratio_ev hA d1 hO d3
    filter_upwards [h1, h2, hAe] with c a1 a2 hc z hz
    have h3 := a2 _ (interior_subset (a1 (src_kf hp1 hbU hc hz)))
    rwa [mul_div_cancel₀ _ hA, mul_div_cancel_left₀ _ hc] at h3
  refine ⟨U, Q, h', S, hb1, b3, hh', ?_, ⟨interior C, isOpen_interior, hKC, F3.mono fun c h v hv => h v (interior_subset hv)⟩, F4⟩
  filter_upwards [hgood, hAe] with c hg hc
  exact src_ql hp1 hbU hc hg

/-- **the return maps near a parameter of a copy as a curve**; the parameters whose return map has the class `x` are the points of the copy -/
theorem ren_curve (w : List (𝕋).P) (i : (𝕋).P) (hy : y₀ ≠ q4) : ∃ (g : ℂ → ℂ) (V' V U Q : Set ℂ) (γ : ℂ → Tan U), QL g V' V ∧ Nrm g ∧ Cls y₀ g V' ∧ Curve y₀ g V' Q γ ∧
    ∀ᶠ d in 𝓝 (0 : ℂ), ∀ x : M, mrk Q γ d x ↔ (pt 𝕋 w i x : ℂ) = pt 𝕋 w i y₀ + d := by
  obtain ⟨s, s', P, Tu, -⟩ := (Tn.sys Tn.dht).word Tn.dht w i
  set p := per 𝕋 w i with hp
  set c₀ := pt 𝕋 w i y₀ with hc₀
  have P : Po p s s' ((𝕋).root (w ++ [i])) := P
  have Tu : Tuned p s s' ((𝕋).root (w ++ [i])) ((𝕋).comp (w ++ [i])) := Tu
  have hp1 : 1 ≤ p := Tn.npos P
  have hin : ∀ x, pt 𝕋 w i x ∈ Co p s s' ((𝕋).root (w ++ [i])) := fun x => by rw [← Tu.img]; exact ⟨_, ⟨x, rfl⟩, rfl⟩
  have hne : ∀ x, x ≠ q4 → pt 𝕋 w i x ≠ (𝕋).root (w ++ [i]) := fun x hx h => hx (Tu.inj (Subtype.ext (by rw [Tu.root]; exact h)))
  have hA : A p c₀ ≠ 0 := A_ne (Tn.renorm_off P (hin y₀) (hne y₀ hy))
  obtain ⟨U₀, V₀, hQ₀, hC₀⟩ := Tu.cls y₀ (.inl hy)
  have hQ₀ : QL (f c₀)^[p] U₀ V₀ := hQ₀
  have hC₀ : Cls y₀ (f c₀)^[p] U₀ := hC₀
  have hKn : Kn c₀ p = Kf (f c₀)^[p] U₀ := Tn.kn_of hp1 hQ₀ hC₀.1 hC₀.2.1
  have hq := hQ₀.sc (inv_ne_zero hA)
  have hc := hC₀.sc (inv_ne_zero hA)
  change QL (Ret p c₀) _ _ at hq
  change Cls y₀ (Ret p c₀) _ at hc
  have hn := nrm_Ret hp1 hA
  obtain ⟨U, Q, h', S, hb1, b3, hh', F2, ⟨O₀, u1, u2, F3⟩, F4⟩ := ret_frame hp1 hA hQ₀ hC₀
  rw [← hKn] at u2 F4
  have hsh : Tendsto (fun d : ℂ => c₀ + d) (𝓝 0) (𝓝 c₀) := (continuous_const.add continuous_id).tendsto' _ _ (add_zero _)
  obtain ⟨O, o1, o2, o3⟩ := pt_near w i hy u1 u2
  have key1 : ∀ᶠ c in 𝓝 c₀, ∀ x : M, Cls x (fn (hR p U c)) (cs (fn (hR p U c)) U Q) → c = pt 𝕋 w i x := by
    filter_upwards [o3, F2, F3, F4 O o1 o2] with c a1 a2 a3 a4 x hx
    exact a1 _ _ a2.1 a3 a4 x ((a2.2 x).1 hx)
  have key2 : ∀ᶠ c in 𝓝 c₀, ∀ x : M, x ≠ q4 → c = pt 𝕋 w i x → Cls x (fn (hR p U c)) (cs (fn (hR p U c)) U Q) := by
    filter_upwards [eventually_nhdsWithin_iff.1 (Tn.semi _ _ _ _ P c₀ (hin y₀) (hne y₀ hy) _ u1 u2), F2, F3] with c a1 a2 a3 x hx e
    subst e
    obtain ⟨U', V', hq', hc'⟩ := Tu.cls x (.inl hx)
    have hq' : QL (f (pt 𝕋 w i x))^[p] U' V' := hq'
    have hc' : Cls x (f (pt 𝕋 w i x))^[p] U' := hc'
    have h1 := a1 (hin x)
    rw [Tn.kn_of hp1 hq' hc'.1 hc'.2.1] at h1
    have h2 : (0 : ℂ) ∈ Kf (f (pt 𝕋 w i x))^[p] (Src p U Q (pt 𝕋 w i x)) := fun k => a3 (h1 (Lg.kf_iter hc'.1 k))
    refine (a2.2 x).2 ?_
    have hKK := McL.mcM71 _ _ _ _ _ _ hp1 hq' a2.1 hc'.1 hc'.2.1 h2
    rw [Cls] at hc' ⊢; rwa [← hKK]
  have hAe : ∀ᶠ c in 𝓝 c₀, A p c ≠ 0 := (continuous_A p).continuousAt.eventually_ne hA
  set γ : ℂ → Tan U := fun d => hR p U (c₀ + d) with hγ
  have h0 : γ 0 = h' := by rw [← hh']; exact congrArg (hR p U) (add_zero c₀)
  -- the curve of the return maps
  have hCv : Curve y₀ (Ret p c₀) (pre (A p c₀)⁻¹ U₀) Q γ := by
    refine curve_of hq S hb1 b3 h0 ?_ ?_
    · filter_upwards [hsh.eventually hAe] with d hd
      exact (hR_diff p U hd).comp d ((differentiableAt_const c₀).add differentiableAt_id)
    · have h2 : Tendsto Prod.fst (𝓝 ((0 : ℂ), (0 : ℂ))) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
      have h3 : Tendsto Prod.snd (𝓝 ((0 : ℂ), (0 : ℂ))) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
      filter_upwards [h2.eventually (hsh.eventually key1), h3.eventually (hsh.eventually key1)] with q a1 a2 x _ hx hx'
      exact add_left_cancel ((a1 x hx).trans (a2 x hx').symm)
  have hr : ∀ᶠ c in 𝓝 c₀, c ≠ pt 𝕋 w i q4 := isOpen_ne.mem_nhds fun h => hne y₀ hy (by rw [← Tu.root]; exact h)
  refine ⟨_, _, _, U, Q, γ, hq, hn, hc, hCv, ?_⟩
  filter_upwards [hsh.eventually key1, hsh.eventually key2, hsh.eventually hr] with d a1 a2 a3 x
  exact ⟨fun h => (a1 x h).symm, fun h => a2 x (fun h4 => a3 (by rw [← h4]; exact h.symm)) h.symm⟩

/-- **The renormalization end.** A set null at every normalized map of class `y₀` has near `y₀` an image of area zero under the tuning map. -/
theorem ren_end (w : List (𝕋).P) (i : (𝕋).P) (hy : y₀ ≠ q4) (hyf : (y₀ : ℂ) ∈ frontier M) {E : Set M} (hE : ∀ x ∈ E, (x : ℂ) ∈ frontier M) (hN : ∀ g V' V, QL g V' V → Nrm g → Cls y₀ g V' → Nul E y₀ g V') :
    ∃ N ∈ 𝓝 y₀, volume (pt 𝕋 w i '' (E ∩ N)) = 0 := by
  obtain ⟨g, V', V₁, U, Q, γ, hq, hn, hc, hCv, key⟩ := ren_curve w i hy
  obtain ⟨V, hV, hV0⟩ := (hCv.nul_iff hyf hq hn hc E).1 (hN _ _ _ hq hn hc)
  set c₀ := pt 𝕋 w i y₀
  have hpt : Continuous (pt 𝕋 w i) := continuous_subtype_val.comp ((𝕋).continuous_comp (w ++ [i]))
  have hs : Tendsto (fun c => c - c₀) (𝓝 c₀) (𝓝 0) := (continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)
  refine ⟨_, hpt.continuousAt.eventually (hs.eventually (key.and hV)), ?_⟩
  refine measure_mono_null (t := (fun c => c - c₀) ⁻¹' (Hit E Q γ ∩ V)) ?_ (by simp only [sub_eq_add_neg]; rw [measure_preimage_add_right]; exact hV0)
  rintro _ ⟨x, ⟨hx, k1, k2⟩, rfl⟩
  exact ⟨⟨x, hx, hE x hx, (k1 x).2 (add_sub_cancel _ _).symm⟩, k2⟩

/-! ## 3. Tuning maps preserve area zero -/

/-- the image of a subset of `M` under a map of `M` -/
def img (τ : M → M) (E : Set ℂ) : Set ℂ := (fun x : M => ((τ x : M) : ℂ)) '' {x | (x : ℂ) ∈ E}

/-- **Tuning maps take subsets of `∂M` of area zero, without `1/4`, to sets of area zero.** For primitive copies a part of [Lyu99, Theorem 5.5]; the proof here covers satellite copies too. -/
theorem push_word (w : List (𝕋).P) {E : Set ℂ} (hE : E ⊆ frontier M) (h4 : (1 / 4 : ℂ) ∉ E) (h0 : volume E = 0) : volume (img ((𝕋).comp w) E) = 0 := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w, i, rfl⟩
  · refine measure_mono_null ?_ h0
    rintro _ ⟨x, hx, rfl⟩; exact hx
  rw [List.concat_eq_append]
  set S : Set M := {x | (x : ℂ) ∈ E}
  have h1 : ∀ y ∈ S, ∃ N ∈ 𝓝 y, volume (pt 𝕋 w i '' (S ∩ N)) = 0 := fun y hy =>
    ren_end w i (fun e => h4 (by have := congrArg Subtype.val e; rw [← show (y : ℂ) = 1 / 4 from this]; exact hy)) (hE hy) (fun x hx => hE hx)
      fun g V' V hg hn hc => (nul_class (hE hy) hg hn hc S).2 (quad_end y h0)
  choose! N hN hN0 using h1
  obtain ⟨t, htS, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := S) (f := N) fun y hy => nhdsWithin_le_nhds (hN y hy)
  refine measure_mono_null (t := ⋃ y ∈ t, pt 𝕋 w i '' (S ∩ N y)) ?_ ((measure_biUnion_null_iff htc).2 fun y hy => hN0 y (htS hy))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  exact mem_iUnion₂.2 ⟨y, hy, x, ⟨hx, hxy⟩, rfl⟩

end MLC.Ar
