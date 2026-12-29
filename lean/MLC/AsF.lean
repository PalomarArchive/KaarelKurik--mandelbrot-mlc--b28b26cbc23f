module

public import MLC.AsE
public import MLC.YzCo
public import MLC.ArA

@[expose] public section

/-! # Univalent returns give disks off `M`

* `adm_uni`: univalent functions `G` on the unit disk with small images near `d`, that map one fixed disk off `S`, make `S` porous at `d` (Koebe);
* `Un`: "`f^k` is univalent on `P_{n+k}(d)`";
* `Stg.one_const`: then `f_c^k(c) = x` has at most one solution `c ∈ Q_{n+k}(d)`, for `x` in a compact part of the piece: the solutions of `f_c^k(c) = H_{s,c}(x)`, `0 ≤ s ≤ 1`, are counted with `count_const`;
* **`uni_adm`**: if this happens for infinitely many `k` with `f^k(d)` near a point off the graph, `M` is porous at `d`. -/

open Set Filter Topology Metric Complex MeasureTheory Function

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR MLC.Ar
open MLC.Prim (fill)

/-- **porosity from univalent functions** -/
theorem adm_uni {S : Set ℂ} {d w₀ : ℂ} {η : ℝ} (hη : 0 < η) (hw : ball w₀ η ⊆ ball (0 : ℂ) 1)
    (h : ∀ δ > 0, ∃ (G : ℂ → ℂ) (u : ℂ), DifferentiableOn ℂ G (ball 0 1) ∧ InjOn G (ball 0 1) ∧ ‖u‖ ≤ 1 / 2 ∧ G u = d ∧ MapsTo G (ball 0 1) (ball d δ) ∧ ∀ w ∈ ball w₀ η, G w ∉ S) : ∃ κ > 0, Adm κ S d := by
  have hw1 : ‖w₀‖ < 1 := mem_ball_zero_iff.1 (hw (mem_ball_self hη))
  choose! G u h1 h2 hu hud h3 h4 using h
  set δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hδd
  have hδ : ∀ m, 0 < δ m := fun m => by positivity
  set A := (1 - ‖w₀‖) / (1 + ‖w₀‖) ^ 3 with hA
  have hA0 : 0 < A := by have := norm_nonneg w₀; have : 0 < 1 - ‖w₀‖ := by linarith
                         positivity
  set E := ‖w₀‖ / (1 - ‖w₀‖) ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  set s : ℕ → ℝ := fun m => η * ‖deriv (G (δ m)) w₀‖ / 4 with hs
  have hd0 : ∀ m, 0 < ‖deriv (G (δ m)) 0‖ := fun m => norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball (h1 _ (hδ m)) (h2 _ (hδ m)) (mem_ball_self one_pos))
  have hsl : ∀ m, η * A / 4 * ‖deriv (G (δ m)) 0‖ ≤ s m := fun m => by
    have h5 := (Koebe.distortion (h1 _ (hδ m)) (h2 _ (hδ m)) hw1).2
    rw [mul_div_assoc] at h5
    simp only [hs]
    have : η * (‖deriv (G (δ m)) 0‖ * A) ≤ η * ‖deriv (G (δ m)) w₀‖ := by gcongr
    linarith
  have hs0 : ∀ m, 0 < s m := fun m => lt_of_lt_of_le (by have := hd0 m; positivity) (hsl m)
  have hsub : ∀ m, ball (G (δ m) w₀) (s m) ⊆ G (δ m) '' ball w₀ η := fun m => (Two.koebe_disk hη ((h1 _ (hδ m)).mono hw) ((h2 _ (hδ m)).mono hw)).1
  have hsδ : ∀ m, s m ≤ 2 * δ m := fun m => by
    by_contra! h5
    have hin : ball (G (δ m) w₀) (s m) ⊆ ball d (δ m) := (hsub m).trans ((image_mono hw).trans (h3 _ (hδ m)).image_subset)
    have a1 := hin (mem_ball_self (hs0 m))
    have a2 := hin (show G (δ m) w₀ + ((2 * δ m : ℝ) : ℂ) ∈ ball (G (δ m) w₀) (s m) by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by have := hδ m; positivity)]; exact h5)
    rw [mem_ball, dist_eq_norm] at a1 a2
    have a3 : ((2 * δ m : ℝ) : ℂ) = (G (δ m) w₀ + ((2 * δ m : ℝ) : ℂ) - d) - (G (δ m) w₀ - d) := by ring
    have a4 : ‖((2 * δ m : ℝ) : ℂ)‖ = 2 * δ m := by rw [norm_real, Real.norm_of_nonneg (by have := hδ m; positivity)]
    have a5 := norm_sub_le (G (δ m) w₀ + ((2 * δ m : ℝ) : ℂ) - d) (G (δ m) w₀ - d)
    rw [← a3, a4] at a5; linarith
  have hlim : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun m => (hs0 m).le) hsδ ?_, Eventually.of_forall hs0⟩
    have h5 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at h5; exact h5
  refine ⟨_, ?_, Adm.of_near (C := (2 + E) / (η * A / 4)) (l := atTop) (a := fun m => G (δ m) w₀) (by positivity) hlim (Eventually.frequently (Eventually.of_forall fun m => ⟨?_, ?_⟩))⟩
  · positivity
  · have h5 := Koebe.growth (h1 _ (hδ m)) (h2 _ (hδ m)) hw1
    have h6 := Koebe.growth (h1 _ (hδ m)) (h2 _ (hδ m)) (z := u (δ m)) ((hu _ (hδ m)).trans_lt (by norm_num))
    rw [hud _ (hδ m)] at h6
    have h7 : ‖deriv (G (δ m)) 0‖ * ‖u (δ m)‖ / (1 - ‖u (δ m)‖) ^ 2 ≤ ‖deriv (G (δ m)) 0‖ * 2 := by
      have b1 := hu _ (hδ m)
      have b2 := norm_nonneg (u (δ m))
      rw [div_le_iff₀ (by nlinarith), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      nlinarith
    have h8 : ‖d - G (δ m) w₀‖ ≤ ‖deriv (G (δ m)) 0‖ * (2 + E) := by
      have b1 := norm_sub_le (d - G (δ m) 0) (G (δ m) w₀ - G (δ m) 0)
      rw [sub_sub_sub_cancel_right] at b1
      have b2 : ‖deriv (G (δ m)) 0‖ * ‖w₀‖ / (1 - ‖w₀‖) ^ 2 = ‖deriv (G (δ m)) 0‖ * E := mul_div_assoc _ _ _
      rw [mul_add]; linarith
    refine h8.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = (2 + E) * (η * A / 4 * ‖deriv (G (δ m)) 0‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsl m) (by positivity)
  · refine disjoint_left.2 fun x hx hxS => ?_
    obtain ⟨w, hw', rfl⟩ := hsub m hx
    exact h4 _ (hδ m) w hw' hxS

variable {Θ : Finset ℝ} {W : Set ℂ} {α : ℂ → ℂ} {d : ℂ} {n k : ℕ}

/-- no critical value of `f^k` on `P_{n+k}(d)` -/
def Un (Θ : Finset ℝ) (d : ℂ) (n k : ℕ) : Prop := ∀ j, 1 ≤ j → j ≤ k → d ∉ P Θ (n + k - j) d ((f d)^[j] d)

lemma Un.stg {ψ : ℂ → ℂ} {Mo : Transport.Motion} (h : Un Θ d n k) (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep) (hcl : closure (Q Θ W (n + k) d) ⊆ Q Θ W n d) (X : Ext Θ α (Q Θ W n d) d (n + 1) ψ Mo) : Stg Θ W α d n 0 k ∅ ψ Mo :=
  ⟨B, hd, hm, finite_empty, fun _ h => h.elim, fun j h1 _ h2 h3 => (h j h1 h2 h3).elim, fun j h1 h2 => by omega, hcl, X⟩

lemma Rg_empty {r : ℕ} : Rg Θ d n r k ∅ = P Θ n d ((f d)^[k] d) := by simp [Rg, Kp]

namespace Stg
variable {ψ : ℂ → ℂ} {Mo : Transport.Motion} (T : Stg Θ W α d n 0 k ∅ ψ Mo) (hU : Un Θ d n k)
include T hU

/-- one solution, for the moving target -/
lemma one_mov {x : ℂ} (hx : x ∈ P Θ n d ((f d)^[k] d)) {c c' : ℂ} (hc : c ∈ Q Θ W (n + k) d) (hc' : c' ∈ Q Θ W (n + k) d) (h : (f c)^[k] c = Mo.H (ψ c) x) (h' : (f c')^[k] c' = Mo.H (ψ c') x) : c = c' := by
  have Z := T.pz
  have hi : InjOn (f d)^[k] (P Θ (n + k) d d) := Z.inj_iter T.fd T.orb k n fun j hj h0 => by
    refine hU (j + 1) (by omega) (by omega) ?_
    have h1 : (0 : ℂ) ∈ P Θ (n + k - (j + 1) + 1) d ((f d)^[j] d) := by rwa [show n + k - (j + 1) + 1 = n + (k - j) by omega]
    rw [Z.P_crit (T.fdi j) (T.orb' _ _), ← Function.iterate_succ_apply' (f d)] at h1; exact h1
  have h1 := (T.count (x := x) (by rw [Rg_empty]; exact hx)).trans (encard_le_one_iff.2 fun a b ha hb => hi ha.1 hb.1 (ha.2.trans hb.2.symm))
  exact encard_le_one_iff.1 h1 c c' ⟨hc, h⟩ ⟨hc', h'⟩

/-- **one solution, for the constant target** -/
theorem one_const {x : ℂ} (hx : ∀ c ∈ closure (Q Θ W (n + k) d), ∀ s ∈ Icc (0 : ℝ) 1, (Mo.H (ψ c)).symm (Mo.H (s * ψ c) x) ∈ P Θ n d ((f d)^[k] d)) {c c' : ℂ} (hc : c ∈ Q Θ W (n + k) d) (hc' : c' ∈ Q Θ W (n + k) d) (h : (f c)^[k] c = x) (h' : (f c')^[k] c' = x) : c = c' := by
  set V := Q Θ W (n + k) d with hV
  have hVo : IsOpen V := T.B.Q_open _
  have hx1 : x ∈ P Θ n d ((f d)^[k] d) := by
    have := hx d (subset_closure T.dV) 1 ⟨zero_le_one, le_rfl⟩
    rwa [ofReal_one, one_mul, Homeomorph.symm_apply_apply] at this
  have hb : ∀ c ∈ closure V, ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * ψ c ∈ ball (0 : ℂ) 1 := fun c hc s hs => by
    have h1 := mem_ball_zero_iff.1 (T.X.ball (T.cl hc))
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt h1
  -- no solutions on the boundary
  have hbd : ∀ c ∈ closure V, ∀ s ∈ Icc (0 : ℝ) 1, (f c)^[k] c = Mo.H (s * ψ c) x → c ∈ V := fun c hc s hs e => by
    by_contra h1
    have h2 := T.off (hx c hc s hs) (T.cl hc)
    rw [Homeomorph.apply_symm_apply, ← e] at h2
    exact h2 (T.bdy hc h1)
  obtain ⟨φ', hφ⟩ := riem Tn.hyps.riem hVo (T.B.Q_sc T.hd T.hm (n + k)) (T.B.Q_ne (n + k)) T.dV
  obtain ⟨ψ', h1, h2, h3, h4⟩ := hφ.exists_inv
  have hm : ∀ w ∈ ball (0 : ℂ) 1, φ' w ∈ V := fun w hw => hφ.image ▸ mem_image_of_mem φ' hw
  have hψc : ContinuousOn ψ (closure V) := T.X.diff.continuousOn.mono T.cl
  have hHc : ContinuousOn (fun p : ℝ × ℂ => Mo.H (p.1 * ψ p.2) x) (Icc 0 1 ×ˢ closure V) :=
    Mo.cont.comp (f := fun p : ℝ × ℂ => ((p.1 : ℂ) * ψ p.2, x)) (((continuous_ofReal.comp continuous_fst).continuousOn.mul (hψc.comp (t := closure V) continuousOn_snd fun (p : ℝ × ℂ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ closure V) => hp.2)).prodMk continuousOn_const) fun p hp => ⟨hb _ hp.2 _ hp.1, mem_univ _⟩
  -- the solutions stay in a compact part
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ < 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ ball (0 : ℂ) 1, (f (φ' u))^[k] (φ' u) = Mo.H (s * ψ (φ' u)) x → ‖u‖ < ρ := by
    have hcV : IsCompact (closure V) := Metric.isCompact_of_isClosed_isBounded isClosed_closure (T.B.bdd.subset (Base.Q_W _)).closure
    set S : Set (ℝ × ℂ) := {p ∈ Icc (0 : ℝ) 1 ×ˢ closure V | (f p.2)^[k] p.2 = Mo.H (p.1 * ψ p.2) x} with hS
    have hSc : IsCompact S := by
      have hp : IsCompact (Icc (0 : ℝ) 1 ×ˢ closure V) := isCompact_Icc.prod hcV
      refine hp.of_isClosed_subset ?_ (sep_subset _ _)
      have h5 := (((own_diff k).continuous.comp continuous_snd).continuousOn.sub hHc).preimage_isClosed_of_isClosed hp.isClosed (isClosed_singleton (x := (0 : ℂ)))
      convert h5 using 1
      ext p; simp [hS, sub_eq_zero]
    have hSm : ∀ p ∈ S, p.2 ∈ V := fun p hp => hbd _ hp.1.2 _ hp.1.1 hp.2
    have hc5 : ContinuousOn (fun p : ℝ × ℂ => ‖ψ' p.2‖) S := (h1.continuousOn.comp continuousOn_snd hSm).norm
    rcases S.eq_empty_or_nonempty with h6 | h6
    · refine ⟨0, one_pos, fun s hs u hu e => ?_⟩
      have : ((s, φ' u) : ℝ × ℂ) ∈ S := ⟨⟨hs, subset_closure (hm u hu)⟩, e⟩
      rw [h6] at this; exact this.elim
    · obtain ⟨p, hp, hmax⟩ := hSc.exists_isMaxOn h6 hc5
      have h7 : ‖ψ' p.2‖ < 1 := mem_ball_zero_iff.1 (h2 (hSm p hp))
      refine ⟨(‖ψ' p.2‖ + 1) / 2, by linarith, fun s hs u hu e => ?_⟩
      have h8 : ‖ψ' (φ' u)‖ ≤ ‖ψ' p.2‖ := hmax (show ((s, φ' u) : ℝ × ℂ) ∈ S from ⟨⟨hs, subset_closure (hm u hu)⟩, e⟩)
      rw [h3 u hu] at h8; linarith
  set Ω : Set ℂ := (fun s : ℝ => (s : ℂ)) '' Icc 0 1 with hΩ
  have hφ2 : ContinuousOn (fun p : ℂ × ℂ => φ' p.2) (Ω ×ˢ ball 0 1) := hφ.diff.continuousOn.comp (t := ball 0 1) continuousOn_snd fun (p : ℂ × ℂ) (hp : p ∈ Ω ×ˢ ball (0 : ℂ) 1) => hp.2
  have key : One (fun u => (f (φ' u))^[k] (φ' u) - Mo.H (0 * ψ (φ' u)) x) (ball 0 1) := by
    refine count_const (Ω := Ω) (F := fun s u => (f (φ' u))^[k] (φ' u) - Mo.H (s * ψ (φ' u)) x) (isPreconnected_Icc.image _ continuous_ofReal.continuousOn) ?_ ?_ ?_ (y₀ := 1) ⟨1, ⟨zero_le_one, le_rfl⟩, ofReal_one⟩ ?_ ⟨0, ⟨le_rfl, zero_le_one⟩, ofReal_zero⟩
    · refine ((own_diff k).continuous.comp_continuousOn hφ2).sub ?_
      refine Mo.cont.comp (f := fun p : ℂ × ℂ => (p.1 * ψ (φ' p.2), x)) ((continuousOn_fst.mul (hψc.comp hφ2 fun (p : ℂ × ℂ) (hp : p ∈ Ω ×ˢ ball (0 : ℂ) 1) => subset_closure (hm _ hp.2))).prodMk continuousOn_const) ?_
      rintro ⟨_, u⟩ ⟨⟨s, hs, rfl⟩, hu⟩
      exact ⟨hb _ (subset_closure (hm u hu)) s hs, mem_univ _⟩
    · rintro _ ⟨s, hs, rfl⟩
      refine ((own_diff k).differentiableOn.comp hφ.diff (fun _ _ => mem_univ _)).sub ?_
      exact (Mo.hol x).comp (((T.X.diff.mono (subset_closure.trans T.cl)).comp hφ.diff hm).const_mul _) fun u hu => hb _ (subset_closure (hm u hu)) s hs
    · rintro _ -
      refine ⟨ρ, hρ, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with _ ⟨s, hs, e⟩ u hu h0
      subst e
      exact hρs s hs u hu (sub_eq_zero.1 h0)
    · refine ⟨fun u hu u' hu' e e' => hφ.inj hu hu' (T.one_mov hU hx1 (hm u hu) (hm u' hu') ?_ ?_), fun u hu e => ?_⟩
      · have := sub_eq_zero.1 e; rwa [one_mul] at this
      · have := sub_eq_zero.1 e'; rwa [one_mul] at this
      · have e := sub_eq_zero.1 e
        rw [one_mul] at e
        have h5 := T.simple (x := x) (by rw [Rg_empty]; exact hx1) (hm u hu) e
        have h6 : DifferentiableAt ℂ (fun c => (f c)^[k] c - Mo.H (ψ c) x) (φ' u) :=
          (own_diff k _).sub (((T.X.hol x).mono T.sub).differentiableAt (hVo.mem_nhds (hm u hu)))
        have h7 := h6.hasDerivAt.comp u (hφ.diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
        have h8 : (fun u => (f (φ' u))^[k] (φ' u) - Mo.H (1 * ψ (φ' u)) x) = (fun c => (f c)^[k] c - Mo.H (ψ c) x) ∘ φ' := by ext v; simp
        show deriv (fun u => (f (φ' u))^[k] (φ' u) - Mo.H (1 * ψ (φ' u)) x) u ≠ 0
        rw [h8, h7.deriv]
        exact mul_ne_zero h5 (Koebe.deriv_ne_zero_of_injOn isOpen_ball hφ.diff hφ.inj hu)
  have h5 := key.1 (ψ' c) (h2 hc) (ψ' c') (h2 hc') (by simp only [h4 c hc, zero_mul, Mo.start]; exact sub_eq_zero.2 h) (by simp only [h4 c' hc', zero_mul, Mo.start]; exact sub_eq_zero.2 h')
  rw [← h4 c hc, h5, h4 c' hc']

end Stg

/-- the closures of the pieces are in each neighborhood of `d` -/
lemma Base.Q_small (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep) (hcl : ∀ n, ∃ m, closure (Q Θ W m d) ⊆ Q Θ W n d) (hpt : ⋂ n, Q Θ W n d = {d}) {O : Set ℂ} (hO : O ∈ 𝓝 d) : ∃ m, closure (Q Θ W m d) ⊆ O := by
  have hanti : Antitone fun m => closure (Q Θ W m d) := fun m n h => closure_mono (B.Q_anti hd hm h)
  obtain ⟨O', hO', ho, hdO⟩ := _root_.mem_nhds_iff.1 hO
  have h1 : ⋂ m, closure (Q Θ W m d) ⊆ {d} := fun x hx => hpt ▸ mem_iInter.2 fun n => by
    obtain ⟨m, hm'⟩ := hcl n; exact hm' (mem_iInter.1 hx m)
  obtain ⟨m, hm'⟩ := exists_subset_nhds_of_isCompact' (V := fun m => closure (Q Θ W m d)) hanti.directed_ge
    (fun m => Metric.isCompact_of_isClosed_isBounded isClosed_closure (B.bdd.subset (Base.Q_W _)).closure) (fun m => isClosed_closure) (ho.mem_nhdsSet.2 (h1.trans (singleton_subset_iff.2 hdO)))
  exact ⟨m, hm'.trans hO'⟩

/-- **the branch**: a univalent function `q` with a compact image in the piece lifts to the parameter plane -/
theorem Stg.branch {ψ : ℂ → ℂ} {Mo : Transport.Motion} (T : Stg Θ W α d n 0 k ∅ ψ Mo) (hU : Un Θ d n k) {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1)) (hqi : InjOn q (ball 0 1))
    (hx : ∀ c ∈ closure (Q Θ W (n + k) d), ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ q '' ball 0 1, (Mo.H (ψ c)).symm (Mo.H (s * ψ c) x) ∈ P Θ n d ((f d)^[k] d)) (hdq : (f d)^[k] d ∈ q '' ball 0 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ InjOn G (ball 0 1) ∧ MapsTo G (ball 0 1) (Q Θ W (n + k) d) ∧ (∀ w ∈ ball (0 : ℂ) 1, (f (G w))^[k] (G w) = q w) ∧ ∀ u ∈ ball (0 : ℂ) 1, q u = (f d)^[k] d → G u = d := by
  set V := Q Θ W (n + k) d with hV
  have hVo : IsOpen V := T.B.Q_open _
  set Φ : ℂ → ℂ := fun c => (f c)^[k] c with hΦ
  have hΦd : Differentiable ℂ Φ := own_diff k
  set D := q '' ball 0 1 with hD
  have hDo : IsOpen D := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hq hqi
  have hDc : IsPreconnected D := (convex_ball (0 : ℂ) 1).isPreconnected.image _ hq.continuousOn
  set A := V ∩ Φ ⁻¹' D with hA
  have hAo : IsOpen A := hVo.inter (hDo.preimage hΦd.continuous)
  have hAi : InjOn Φ A := fun c hc c' hc' e => T.one_const hU (fun c₁ h1 s hs => hx c₁ h1 s hs _ hc'.2) hc.1 hc'.1 e rfl
  have hAd : DifferentiableOn ℂ Φ A := hΦd.differentiableOn
  have hIo : IsOpen (Φ '' A) := TauCeti.isOpen_image_of_differentiableOn_of_injOn hAo hAd hAi
  have hcV : IsCompact (closure V) := Metric.isCompact_of_isClosed_isBounded isClosed_closure (T.B.bdd.subset (Base.Q_W _)).closure
  have hsub : D ⊆ Φ '' A := by
    refine hDc.subset_of_closure_inter_subset hIo ⟨Φ d, hdq, mem_image_of_mem Φ ⟨T.dV, hdq⟩⟩ ?_
    rintro x ⟨h1, h2⟩
    have h3 : x ∈ Φ '' closure V := closure_minimal (image_mono (inter_subset_left.trans subset_closure)) (hcV.image hΦd.continuous).isClosed h1
    obtain ⟨c, hc, rfl⟩ := h3
    by_cases hcV' : c ∈ V
    · exact mem_image_of_mem Φ ⟨hcV', h2⟩
    · exfalso
      have h4 := hx c hc 0 ⟨le_rfl, zero_le_one⟩ _ h2
      rw [ofReal_zero, zero_mul, Mo.start] at h4
      have h5 := T.off h4 (T.cl hc)
      rw [Homeomorph.apply_symm_apply] at h5
      exact h5 (T.bdy hc hcV')
  have hinv : ∀ x ∈ D, invFunOn Φ A x ∈ A ∧ Φ (invFunOn Φ A x) = x := fun x hx => ⟨invFunOn_mem (hsub hx), invFunOn_eq (hsub hx)⟩
  have hqD : MapsTo q (ball 0 1) D := mapsTo_image _ _
  refine ⟨fun w => invFunOn Φ A (q w), ((hAd.invFunOn hAo hAi).mono hsub).comp hq hqD, fun w hw w' hw' e => hqi hw hw' ?_, fun w hw => (hinv _ (hqD hw)).1.1, fun w hw => (hinv _ (hqD hw)).2, fun u hu e => ?_⟩
  · rw [← (hinv _ (hqD hw)).2, ← (hinv _ (hqD hw')).2]; exact congrArg Φ e
  · exact hAi (hinv _ (hqD hu)).1 ⟨T.dV, hdq⟩ ((hinv _ (hqD hu)).2.trans e)

/-- **univalent returns near a point off the graph: `M` is porous** -/
theorem uni_adm (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep) (hcl : ∀ n, ∃ m, closure (Q Θ W m d) ⊆ Q Θ W n d) (hpt : ⋂ n, Q Θ W n d = {d}) {y : ℂ} (hyK : y ∈ fill d) (hy : y ∉ G Θ n d)
    (h : ∀ ρ > 0, ∀ K, ∃ k ≥ K, Un Θ d n k ∧ dist ((f d)^[k] d) y < ρ) : ∃ κ > 0, Adm κ M d := by
  have Z := B.pz hd hm.1
  set O := P Θ n d y with hO
  have hyO : y ∈ O := Pz.P_mem hy
  have hOo : IsOpen O := Z.P_open
  have hOu : O ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ Z.P_bdd hyK)
  obtain ⟨φ, hφ⟩ := riem Tn.hyps.riem hOo (Z.P_sc hyK hy) hOu hyO
  obtain ⟨χ, k1, k2, k3, k4⟩ := hφ.exists_inv
  -- a point off `K`
  obtain ⟨θ, t, -, ht, -, hp⟩ := Z.piece_ray hyK hy
  set p := Rb d θ t with hpd
  have hpG : 0 < Gr d p := by rw [hpd, Z.dyn.gr _ _ ht]; exact ht
  have hw0 : ‖χ p‖ < 1 := mem_ball_zero_iff.1 (k2 hp)
  set σ := (1 + ‖χ p‖) / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ < 1 := by linarith
  have hpσ : ‖χ p‖ < σ := by linarith
  set q : ℂ → ℂ := fun w => φ (σ * w) with hq
  have hnσ : ∀ w : ℂ, ‖(σ : ℂ) * w‖ = σ * ‖w‖ := fun w => by rw [norm_mul, norm_real, Real.norm_of_nonneg hσ0.le]
  have hmσ : MapsTo (fun w : ℂ => (σ : ℂ) * w) (ball 0 1) (closedBall 0 σ) := fun w hw => by
    rw [mem_closedBall_zero_iff, hnσ]; exact mul_le_of_le_one_right hσ0.le (mem_ball_zero_iff.1 hw).le
  have hbb : closedBall (0 : ℂ) σ ⊆ ball 0 1 := closedBall_subset_ball hσ1
  have hqd : DifferentiableOn ℂ q (ball 0 1) := hφ.diff.comp (by fun_prop) fun w hw => hbb (hmσ hw)
  have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
  have hqi : InjOn q (ball 0 1) := fun w hw w' hw' e => mul_left_cancel₀ hσc (hφ.inj (hbb (hmσ hw)) (hbb (hmσ hw')) e)
  set C := φ '' closedBall 0 σ with hC
  have hCc : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn (hφ.diff.continuousOn.mono hbb)
  have hCO : C ⊆ O := by rw [hC, ← hφ.image]; exact image_mono hbb
  have hqC : q '' ball 0 1 ⊆ C := by rintro _ ⟨w, hw, rfl⟩; exact mem_image_of_mem φ (hmσ hw)
  -- the disk off `K`
  set w₁ : ℂ := χ p / σ with hw₁
  have hqw : q w₁ = p := by simp only [hq, hw₁, mul_div_cancel₀ _ hσc]; exact k4 p hp
  have hw1b : w₁ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hw₁, norm_div, norm_real, Real.norm_of_nonneg hσ0.le, div_lt_one hσ0]; exact hpσ
  obtain ⟨N₁, hN₁, η, hη, hηb, hηG⟩ : ∃ N₁ ∈ 𝓝 d, ∃ η > 0, ball w₁ η ⊆ ball 0 1 ∧ ∀ c ∈ N₁, ∀ w ∈ ball w₁ η, 0 < Gr c (q w) := by
    have hcq : ContinuousAt q w₁ := hqd.continuousOn.continuousAt (isOpen_ball.mem_nhds hw1b)
    have h1 : ContinuousAt (fun x : ℂ × ℂ => Gr x.1 (q x.2)) (d, w₁) :=
      ContinuousAt.comp (g := fun x : ℂ × ℂ => Gr x.1 x.2) (f := fun x : ℂ × ℂ => (x.1, q x.2)) LitRen.Gr_joint.continuousAt
        (continuousAt_fst.prodMk (ContinuousAt.comp (g := q) (f := Prod.snd) hcq continuousAt_snd))
    have h2 := (h1.eventually (lt_mem_nhds (show (0 : ℝ) < Gr d (q w₁) by rw [hqw]; exact hpG))).and ((continuousAt_snd (p := (d, w₁))).eventually (isOpen_ball.mem_nhds hw1b))
    rw [nhds_prod_eq] at h2
    obtain ⟨N₁, hN₁, N₂, hN₂, h3⟩ := Filter.mem_prod_iff.1 h2
    obtain ⟨η, hη, h4⟩ := Metric.mem_nhds_iff.1 hN₂
    exact ⟨N₁, hN₁, η, hη, fun w hw => (h3 (mk_mem_prod (mem_of_mem_nhds hN₁) (h4 hw))).2, fun c hc w hw => (h3 (mk_mem_prod hc (h4 hw))).1⟩
  -- the motion near `d`
  obtain ⟨ψ, Mo, X⟩ := B.Q_ext hd hm n
  obtain ⟨N₂, hN₂, hN₂O⟩ : ∃ N₂ ∈ 𝓝 d, ∀ c ∈ N₂, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, (Mo.H (ψ c)).symm (Mo.H (s * ψ c) x) ∈ O := by
    have h1 : ∀ᶠ c in 𝓝 d, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ C, (Mo.H (ψ c)).symm (Mo.H (z.1 * ψ c) z.2) ∈ O := by
      refine (isCompact_Icc.prod hCc).eventually_forall_of_forall_eventually fun ⟨s, x⟩ ⟨hs, hx⟩ => ?_
      have hψ : ContinuousAt ψ d := X.diff.continuousOn.continuousAt (X.opn.mem_nhds X.mem)
      have hψ1 : ContinuousAt (fun z : ℂ × ℝ × ℂ => ψ z.1) (d, s, x) := ContinuousAt.comp (g := ψ) (f := Prod.fst) hψ continuousAt_fst
      have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have a1 : ContinuousAt (fun z : ℂ × ℝ × ℂ => Mo.H (z.2.1 * ψ z.1) z.2.2) (d, s, x) := by
        have b1 : ContinuousAt (fun p : ℂ × ℂ => Mo.H p.1 p.2) ((s : ℂ) * ψ d, x) := Mo.cont.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨by rw [X.zero, mul_zero]; exact h0b, mem_univ _⟩)
        exact ContinuousAt.comp (g := fun p : ℂ × ℂ => Mo.H p.1 p.2) (f := fun z : ℂ × ℝ × ℂ => ((z.2.1 : ℂ) * ψ z.1, z.2.2)) b1 (((by fun_prop : Continuous fun z : ℂ × ℝ × ℂ => (z.2.1 : ℂ)).continuousAt.mul hψ1).prodMk (by fun_prop))
      have a2 : ContinuousAt (fun z : ℂ × ℝ × ℂ => (Mo.H (ψ z.1)).symm (Mo.H (z.2.1 * ψ z.1) z.2.2)) (d, s, x) := by
        have b1 : ContinuousAt (fun p : ℂ × ℂ => (Mo.H p.1).symm p.2) (ψ d, Mo.H (s * ψ d) x) := Mo.cont_symm.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨by rw [X.zero]; exact h0b, mem_univ _⟩)
        exact ContinuousAt.comp (g := fun p : ℂ × ℂ => (Mo.H p.1).symm p.2) (f := fun z : ℂ × ℝ × ℂ => (ψ z.1, Mo.H (z.2.1 * ψ z.1) z.2.2)) b1 (hψ1.prodMk a1)
      refine a2.eventually (hOo.mem_nhds ?_)
      show (Mo.H (ψ d)).symm (Mo.H (s * ψ d) x) ∈ O
      have e : (Mo.H (ψ d)).symm x = x := by rw [Homeomorph.symm_apply_eq]; exact (X.id_at _).symm
      rw [X.zero, mul_zero, Mo.start, ← X.zero, e]; exact hCO hx
    exact ⟨_, h1, fun c hc s hs x hx => hc (s, x) ⟨hs, hx⟩⟩
  -- points near `y` are images of the half disk
  obtain ⟨ρ, hρ, hρu⟩ : ∃ ρ > 0, ∀ x, dist x y < ρ → x ∈ O ∧ ‖χ x‖ ≤ σ / 2 := by
    have h1 : ContinuousAt (fun x => ‖χ x‖) y := (k1.continuousOn.continuousAt (hOo.mem_nhds hyO)).norm
    have h2 : ‖χ y‖ < σ / 2 := by rw [← hφ.zero, k3 0 (mem_ball_self one_pos), norm_zero]; positivity
    obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 ((h1.eventually (gt_mem_nhds h2)).and (hOo.mem_nhds hyO))
    exact ⟨ρ, hρ, fun x hx => ⟨(h3 hx).2, (h3 hx).1.le⟩⟩
  refine adm_uni hη hηb fun δ hδ => ?_
  obtain ⟨m, hm'⟩ := B.Q_small hd hm hcl hpt (inter_mem (inter_mem (inter_mem hN₁ hN₂) (ball_mem_nhds d hδ)) ((B.Q_open (d := d) n).mem_nhds (B.Q_mem hd hm n)))
  obtain ⟨k, hk, hU, hky⟩ := h ρ hρ m
  have hle : closure (Q Θ W (n + k) d) ⊆ closure (Q Θ W m d) := closure_mono (B.Q_anti hd hm (by omega))
  have T := hU.stg B hd hm (fun c hc => (hm' (hle hc)).2) X
  obtain ⟨hkO, hkσ⟩ := hρu _ hky
  have hPk : P Θ n d ((f d)^[k] d) = O := Pz.P_same hkO
  set u : ℂ := χ ((f d)^[k] d) / σ with hu
  have hu2 : ‖u‖ ≤ 1 / 2 := by
    rw [hu, norm_div, norm_real, Real.norm_of_nonneg hσ0.le, div_le_iff₀ hσ0]; linarith
  have hub : u ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have hqu : q u = (f d)^[k] d := by simp only [hq, hu, mul_div_cancel₀ _ hσc]; exact k4 _ hkO
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := T.branch hU hqd hqi (fun c hc s hs x hx => by rw [hPk]; exact hN₂O c (hm' (hle hc)).1.1.2 s hs x (hqC hx)) (hqu ▸ mem_image_of_mem q hub)
  refine ⟨g, u, g1, g2, hu2, g5 u hub hqu, fun w hw => (hm' (hle (subset_closure (g3 hw)))).1.2, fun w hw hM => ?_⟩
  have h1 := hηG _ (hm' (hle (subset_closure (g3 (hηb hw))))).1.1.1 w hw
  rw [← g4 w (hηb hw), Gr_iter, gr_self, Gr_eq_zero hM] at h1
  simp at h1

end MLC.Yoc
