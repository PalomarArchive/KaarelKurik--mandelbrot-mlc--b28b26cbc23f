module

public import MLC.QbA
public import MLC.ArZR

@[expose] public section

/-! # Levels of quadratic-like maps, II: the levels as a chain

* `ar_mul`, `ren_mul`: **the normalized `n q`-th iterate is the normalized `q`-th iterate of the normalized `n`-th iterate**, for the maps of a box;
* `iter_exp`, `nrm_ren`: the normalized iterates are normalized;
* `small_lvl`: **the deep levels of the parameters of type `≤ b` lie in `{G_x < ε}`**, with one modulus and one depth, since `f_x^p` maps `X` onto `Y` and doubles `G_x` `p` times;
* `Tg`, `exists_tg`: **from one depth on, the levels of a map in a compact box, of type `≤ b`, are a chain of pairs in one compact box.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen
open MLC.Ck (JQL)
open MLC.Mx (ModGe)
open MLC.FinOrb (Gr Gr_iter Gr_nonneg Gr_le Lp)

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ} {s : Co}

/-! ## 1. The chain rule on the critical orbit -/

lemma crit_dv (hs : s ∈ Box B δ θ) (h0 : 0 ∈ Kf (G s) (src s)) (m j : ℕ) : HasDerivAt (G s)^[m] (∏ k ∈ Finset.range m, deriv (G s) ((G s)^[j + k] 0)) ((G s)^[j] 0) := by
  have h1 := deriv_iter_on (isOpen_unif (unif_src hs)) (G_diff hs) (z := (G s)^[j] 0) m fun k _ => by rw [← iterate_add_apply]; exact h0 _
  convert h1 using 3 with k
  rw [Nat.add_comm, iterate_add_apply]

lemma ar_prod (hs : s ∈ Box B δ θ) (h0 : 0 ∈ Kf (G s) (src s)) (q : ℕ) : ar q (G s) = ∏ k ∈ Finset.range (q - 1), deriv (G s) ((G s)^[k + 1] 0) := ar_eq hs h0 (fun _ _ => rfl) q

theorem ar_mul (hs : s ∈ Box B δ θ) (h0 : 0 ∈ Kf (G s) (src s)) {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (ha : ar n (G s) ≠ 0) : ar (n * q) (G s) = ar n (G s) * ar q (ren n (G s)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have ha' := inv_ne_zero ha
  have e1 : ar (q + 1) (ren (n + 1) (G s)) = deriv (G s)^[(n + 1) * q] ((G s)^[n + 1] 0) := by
    have e2 : (ren (n + 1) (G s))^[q] = fun z => (ar (n + 1) (G s))⁻¹⁻¹ * ((G s)^[n + 1])^[q] ((ar (n + 1) (G s))⁻¹ * z) := funext fun z => sc_iterate ha' _ _ z
    rw [ar, Nat.add_sub_cancel, e2, deriv_const_mul_field, deriv_comp_mul_left, ren, sc, mul_zero, mul_inv_cancel_left₀ ha', smul_eq_mul, inv_mul_cancel_left₀ ha', ← iterate_mul]
  rw [e1, (crit_dv hs h0 _ _).deriv, ar_prod hs h0, ar_prod hs h0, show (n + 1) * (q + 1) - 1 = n + (n + 1) * q by rw [Nat.mul_succ]; omega, Finset.prod_range_add]
  congr 1
  exact Finset.prod_congr rfl fun k _ => by rw [show n + k + 1 = n + 1 + k by omega]

theorem ren_mul (hs : s ∈ Box B δ θ) (h0 : 0 ∈ Kf (G s) (src s)) {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (ha : ar n (G s) ≠ 0) : ren (n * q) (G s) = ren q (ren n (G s)) := by
  funext z
  have e1 : (ren n (G s))^[q] = sc (ar n (G s))⁻¹ ((G s)^[n])^[q] := funext fun z => sc_iterate (inv_ne_zero ha) _ _ z
  rw [show ren q (ren n (G s)) = sc (ar q (ren n (G s)))⁻¹ (ren n (G s))^[q] from rfl, e1, ren, ar_mul hs h0 hn hq ha, sc, sc, sc, inv_inv, inv_inv, inv_inv, iterate_mul, mul_inv]
  ring_nf

/-- the expansion of an iterate at the critical point -/
theorem iter_exp (hδ : 0 < δ) (hθ : θ < 1) (hs : s ∈ Box B δ θ) (h0 : 0 ∈ Kf (G s) (src s)) {q : ℕ} (hq : 1 ≤ q) : (fun z => (G s)^[q] z - (G s)^[q] 0 - ar q (G s) * z ^ 2) =O[𝓝 0] fun z : ℂ => z ^ 3 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq
  set F := (G s)^[q] with hF
  set w₀ := G s 0
  have hVo := (stay_dom (ql_G hθ hs) h0 q).1
  have hV : Stay (G s) (src s) q ∈ 𝓝 w₀ := hVo.mem_nhds fun k _ => by have := h0 (k + 1); rwa [iterate_succ_apply] at this
  have hFd : DifferentiableOn ℂ F (Stay (G s) (src s) q) := fun z hz => (deriv_iter_on (isOpen_unif (unif_src hs)) (G_diff hs) q fun k hk => hz k hk.le).differentiableAt.differentiableWithinAt
  have hd : DifferentiableAt ℂ (dslope F w₀) w₀ := ((differentiableOn_dslope hV).2 hFd).differentiableAt hV
  have ha : dslope F w₀ w₀ = ar (q + 1) (G s) := by rw [dslope_same]; rfl
  have h1 : (fun w => F w - F w₀ - ar (q + 1) (G s) * (w - w₀)) =O[𝓝 w₀] fun w => (w - w₀) * (w - w₀) := by
    refine ((Asymptotics.isBigO_refl (fun w => w - w₀) _).mul hd.isBigO_sub).congr_left fun w => ?_
    have := sub_smul_dslope F w₀ w
    rw [smul_eq_mul] at this
    rw [ha, mul_sub, this]; ring
  have hn := nrm_G hδ hs
  have h2 : (fun z => G s z - w₀) =O[𝓝 0] fun z : ℂ => z ^ 2 := by
    have h3 : (fun z : ℂ => z ^ 3) =O[𝓝 0] fun z : ℂ => z ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
      rw [mem_ball_zero_iff] at hz
      rw [norm_pow, norm_pow, one_mul]; exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (by norm_num)
    exact ((hn.trans h3).add (Asymptotics.isBigO_refl _ _)).congr_left fun z => by ring
  have hc : Tendsto (G s) (𝓝 0) (𝓝 w₀) := ((G_diff hs).differentiableAt ((isOpen_unif (unif_src hs)).mem_nhds (h0 0))).continuousAt
  have h4 : (fun z => F (G s z) - F w₀ - ar (q + 1) (G s) * (G s z - w₀)) =O[𝓝 0] fun z : ℂ => z ^ 3 := by
    refine (h1.comp_tendsto hc).trans ((h2.mul h2).trans ?_)
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [mem_ball_zero_iff] at hz
    rw [← pow_add, norm_pow, norm_pow, one_mul]; exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (by norm_num)
  refine (h4.add (hn.const_mul_left (ar (q + 1) (G s)))).congr_left fun z => ?_
  rw [iterate_succ_apply, iterate_succ_apply]; ring

lemma nrm_ren (hδ : 0 < δ) (hθ : θ < 1) (hs : s ∈ Box B δ θ) (h0 : 0 ∈ Kf (G s) (src s)) {q : ℕ} (hq : 1 ≤ q) (ha : ar q (G s) ≠ 0) : Nrm (ren q (G s)) := by
  have h1 : Tendsto (fun z : ℂ => (ar q (G s))⁻¹ * z) (𝓝 0) (𝓝 0) := by simpa using (continuous_const_mul (ar q (G s))⁻¹).tendsto (0 : ℂ)
  have h2 := ((iter_exp hδ hθ hs h0 hq).comp_tendsto h1).const_mul_left (ar q (G s))
  refine (h2.congr_left fun z => ?_).trans ?_
  · simp only [comp_apply]
    rw [ren, sc, sc, inv_inv, mul_zero]; field_simp
  · have : (fun z : ℂ => z ^ 3) ∘ (fun z : ℂ => (ar q (G s))⁻¹ * z) = fun z => (ar q (G s))⁻¹ ^ 3 * z ^ 3 := by funext z; simp only [comp_apply, mul_pow]
    rw [this]; exact Asymptotics.isBigO_const_mul_self _ _ _

/-! ## 2. The levels of `f_x` -/

/-- the critical values are bounded from below -/
lemma g0_low (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ c > 0, ∀ (s : Co) (y : M), s ∈ Box B δ θ → Bty b y → Cls y (G s) (src s) → c ≤ ‖G s 0‖ := by
  by_contra! hcon
  choose s y hs hb hc hne using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨⟨s₀, y₀⟩, hp, φ, hφ, hl⟩ := ((show IsCompact (Box B δ θ) from box_compact hδ hθ).prod (isCompact_univ (X := M))).tendsto_subseq (x := fun k => (s k, y k)) fun k => ⟨hs k, mem_univ _⟩
  have l1 : Tendsto (fun k => s (φ k)) atTop (𝓝 s₀) := (continuous_fst.tendsto _).comp hl
  have l2 : Tendsto (fun k => y (φ k)) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hl
  have hc₀ : Cls y₀ (G s₀) (src s₀) := limclass TnE.lyu413 hδ hθ (fun k => hs _) hp.1 l1 l2 fun k => hc _
  have h1 := (g_lim hδ hp.1 (box_nw (fun k => hs _) l1) (tendsto_const_nhds (x := (0 : ℂ))) (hc₀.1 0)).norm
  have h2 : Tendsto (fun k => ‖G (s (φ k)) 0‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => (hne (φ k)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  exact g0_ne hθ hp.1 (bty_lim (fun k => hb _) l2) hc₀ (norm_eq_zero.1 (tendsto_nhds_unique h1 h2))

/-- the filled set of a renormalization is in that of the map -/
lemma kf_fj {c : ℂ} {n : ℕ} {U V : Set ℂ} (hn : 1 ≤ n) (h : QL (f c)^[n] U V) : Kf (f c)^[n] U ⊆ FJ c := fun z hz => by
  obtain ⟨Q, hQ⟩ := h.2.1.exists_bound_of_continuousOn (f := fun z => Gr c z) (Delay.Gr_continuous c).continuousOn
  have h1 : ∀ k : ℕ, (2 : ℝ) ^ k * Gr c z ≤ Q := fun k => by
    have h2 := (le_abs_self _).trans (hQ _ (subset_closure (hz k)))
    rw [← iterate_mul, Gr_iter] at h2
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left k hn)) (Gr_nonneg c z)).trans h2
  rw [Str.FJ_eq]
  by_contra hne
  have h3 : 0 < Gr c z := lt_of_le_of_ne (Gr_nonneg c z) (Ne.symm hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Q / Gr c z) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ h3] at hk
  exact absurd (h1 k) (not_le.2 hk)

/-- **the deep levels of `f_x` are in `{G_x < ε}`** -/
theorem small_lvl (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ ν > 0, ∀ ε > 0, ∃ n₀ : ℕ, ∀ (x : M) (l : ℕ → (𝕋).P) (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d → ∀ L ≥ n₀, ∃ X Y, JQL (f x)^[lp l L] X Y ∧
    Kf (f x)^[lp l L] X = Tun.Kn x (lp l L) ∧ ModGe X Y ν ∧ Y ⊆ {z | Gr x z < ε} ∧ Cls (d L) (f x)^[lp l L] X := by
  obtain ⟨ν, hν, H⟩ := box_jql (B := B) hδ hθ
  obtain ⟨c, hc, hlow⟩ := g0_low (B := B) b hδ hθ
  refine ⟨ν, hν, fun ε hε => ?_⟩
  set R : ℝ := max 1 (3 * B / c) with hR
  set Q : ℝ := Real.log R + Real.log 4 with hQ
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (Q / ε) one_lt_two
  refine ⟨n₀, fun x l S d T L hL => ?_⟩
  have hs := T.lv.box L
  have hcl := T.lv.cls L
  have hA : A (lp l L) x ≠ 0 := T.ne L
  obtain ⟨X, Y, J, h1, h2, h3⟩ := H _ hs _ hcl
  have he : ∀ z ∈ pre (A (lp l L) x) Y, sc (A (lp l L) x) (G (S L)) z = (f x)^[lp l L] z := fun z hz => by
    rw [sc, T.lv.eq L (h3 hz)]
    show (A (lp l L) x)⁻¹ * Ret (lp l L) x (A (lp l L) x * z) = _
    rw [Ret_apply, inv_mul_cancel_left₀ hA, mul_div_cancel_left₀ _ hA]
  have J' := jql_congr (jql_sc hA J) he
  have hXY := J.ql.subset
  have hkn : Kf (sc (A (lp l L) x) (G (S L))) (pre (A (lp l L) x) X) = Tun.Kn x (lp l L) := by
    rw [Kf_sc hA, h1]
    ext z
    have := T.kn L (A (lp l L) x * z)
    rwa [show A ((𝕋).lvlPeriod l (L + 1)) x = A (lp l L) x from rfl, mul_div_cancel_left₀ _ hA] at this
  have hk : Kf (f x)^[lp l L] (pre (A (lp l L) x) X) = Tun.Kn x (lp l L) := by rw [← hkn]; exact (Kf_congr fun z hz => he z (hXY hz)).symm
  have hcX : Cls (d L) (G (S L)) X := by unfold Cls at hcl ⊢; rwa [h1]
  refine ⟨_, _, J', hk, modGe_pre hA h2, fun z hz => ?_, (hcX.sc hA).transfer (hk.trans hkn.symm) J'.ql.isOpen Kf_subset fun z hz => he z (hXY hz)⟩
  -- the size of the range
  have hx2 : ‖(x : ℂ)‖ ≤ 2 := Btt.M_bdd x.2
  have hB : 0 ≤ B := (norm_nonneg _).trans (src_bdd hθ hs (hcl.1 0))
  have hAl : c / 3 ≤ ‖A (lp l L) x‖ := by
    have a1 := hlow _ _ hs ⟨_, T.lv.itin L, fun k => T.bd _⟩ hcl
    have a2 : G (S L) 0 / A (lp l L) x ∈ Kf (f x)^[lp l L] (pre (A (lp l L) x) X) := by rw [hk]; exact (T.kn L _).1 (kf_iter hcl.1 1)
    have a3 := TnE.fj_bd x.2 (kf_fj (lp_pos l L) J'.ql a2)
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hA)] at a3
    linarith
  have hp : ‖(f x)^[lp l L] z‖ ≤ 3 * B / c := by
    have b1 : z ∈ pre (A (lp l L) x) Y := hz
    rw [← he z b1, sc, norm_mul, norm_inv, ← div_eq_inv_mul]
    have b2 := G_norm_le hs (h3 b1)
    rw [div_le_div_iff₀ (by linarith) hc]
    nlinarith
  have hG := Gr_le (x : ℂ) ((f x)^[lp l L] z)
  have hG2 : Gr x ((f x)^[lp l L] z) ≤ Q := by
    refine hG.trans (add_le_add (Real.log_le_log (by positivity) (max_le_max le_rfl hp)) (Real.log_le_log (by positivity) (by linarith)))
  rw [Gr_iter] at hG2
  have hL2 : n₀ ≤ lp l L := hL.trans ((Nat.le_succ L).trans ((Wr.lvl_mono l).le_apply))
  have hlt : Q < 2 ^ lp l L * ε := by
    rw [div_lt_iff₀ hε] at hn₀
    exact hn₀.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hL2) hε.le)
  have h2p : (0 : ℝ) < 2 ^ lp l L := by positivity
  exact lt_of_mul_lt_mul_left (hG2.trans_lt hlt) h2p.le

/-! ## 3. The chain -/

/-- the levels `n₀, n₀ + 1, …` of the map `g` on `U` in the class `x`, with letters `l`, as points `S` of a compact box -/
structure Tg (b : ℕ) (B δ θ : ℝ) (g : ℂ → ℂ) (U : Set ℂ) (x : M) (l : ℕ → (𝕋).P) (n₀ : ℕ) (S : ℕ → Co) (d : ℕ → M) : Prop where
  pr : ∀ L, Pr b B δ θ (l (n₀ + L + 1)) (S L) (S (L + 1)) (d (n₀ + L)) (d (n₀ + L + 1)) (ar ((𝕋).period (l (n₀ + L + 1))) (G (S L)))
  eq : ∀ L, EqOn (G (S L)) (ren (lp l (n₀ + L)) g) (src (S L))
  comp : ∀ L, (𝕋).comp ((𝕋).pre l (L + 1)) (d L) = x
  it : ∀ L, (𝕋).Itin (d L) fun k => l (L + k + 1)
  ne : ∀ L, ar (lp l (n₀ + L)) g ≠ 0
  orb : ∀ L, ∀ z ∈ src (S L), ∀ i ≤ lp l (n₀ + L), g^[i] ((ar (lp l (n₀ + L)) g)⁻¹ * z) ∈ U

/-- **the levels of the maps of a compact box are chains in one compact box, from one depth on** -/
theorem exists_tg (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ (B' δ' θ' : ℝ) (n₀ : ℕ), 0 < δ' ∧ θ' < 1 ∧ ∀ s ∈ Box B δ θ, ∀ (x : M) (l : ℕ → (𝕋).P), Cls x (G s) (src s) → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) →
    ∃ (S : ℕ → Co) (d : ℕ → M), Tg b B' δ' θ' (G s) (src s) x l n₀ S d := by
  obtain ⟨B₀, δ₀, θ₀, hδ₀, hθ₀, hT⟩ := exists_lv b
  obtain ⟨μ, hμ, hJ⟩ := box_jql (B := B) hδ hθ
  obtain ⟨K, η, hη, hK⟩ := exists_copy hμ
  obtain ⟨ν, hν, hsm⟩ := small_lvl (B := B₀) b hδ₀ hθ₀
  obtain ⟨n₀, hn₀⟩ := hsm η hη
  have hK1 : 0 < max K 1 := by positivity
  obtain ⟨B', δ', θ', hδ', hθ', hbox⟩ := box_of (μ := ν / max K 1 / 2) (by positivity)
  refine ⟨B', δ', θ', n₀, hδ', hθ', fun s hs x l hc hl hb => ?_⟩
  obtain ⟨S₀, d, T⟩ := hT x l hl hb
  obtain ⟨X, Y, J, j1, j2, j3⟩ := hJ s hs x hc
  have hcX : Cls x (G s) X := by unfold Cls at hc ⊢; rwa [j1]
  obtain ⟨h, Φ, HH, W, X', D, C, hW, hWX, Cn, hinv, hD⟩ := hK _ X Y J.ql j2 x hcX
  have K1 : 1 ≤ K := C.qc.1
  set g := G s with hg
  have h0 := hc.1
  -- one level
  have hne : ∀ L, ar (lp l L) g ≠ 0 := fun L => by
    rw [hg, ar_prod hs h0]
    exact arG_ne hθ hs hc (by have : lp l L ∈ renPeriods (x : ℂ) := by rw [Ck.periods_eq hl]; exact ⟨L, rfl⟩
                              exact this)
  have one : ∀ L, n₀ ≤ L → ∃ s' ∈ Box B' δ' θ', EqOn (G s') (ren (lp l L) g) (src s') ∧ Kf (G s') (src s') = pre (ar (lp l L) g)⁻¹ ((fun z => Φ (h.symm z)) '' Tun.Kn x (lp l L)) ∧ Cls (d L) (G s') (src s') ∧ ∀ z ∈ src s', ∀ i ≤ lp l L, g^[i] ((ar (lp l L) g)⁻¹ * z) ∈ src s := fun L hL => by
    obtain ⟨Xs, Ys, a1, a2, a3, a4, a5⟩ := hn₀ x l S₀ d T L hL
    obtain ⟨X₁, Y₁, b1, b2, ⟨m, b3, b3'⟩, b4, b5⟩ := copy_lvl C hW Cn hinv hD (lp_pos l L) hν (hne L) (iter_exp hδ hθ hs h0 (lp_pos l L)) a1 a3 a4 a5 (kf_fj (lp_pos l L) a1.ql)
    have hi := inv_ne_zero (hne L)
    have c1 : QL (ren (lp l L) g) (pre (ar (lp l L) g)⁻¹ X₁) (pre (ar (lp l L) g)⁻¹ Y₁) := b1.ql.sc hi
    have c2 : Cls (d L) (ren (lp l L) g) (pre (ar (lp l L) g)⁻¹ X₁) := b4.sc hi
    obtain ⟨s', e1, e2, -, e3, e4⟩ := hbox _ _ _ m c1 (nrm_ren hδ hθ hs h0 (lp_pos l L) (hne L)) (by rw [closure_pre' hi]; exact mod_pre hi b3') (by rwa [max_eq_left K1]) c2.1
    refine ⟨s', e1, e3, ?_, c2.transfer e4 (isOpen_unif (unif_src e1)) (by rw [← e4]; exact Kf_subset) e3.symm, fun z hz i hi => j3 (J.ql.subset (hWX (b5 _ (e2 hz) i hi)))⟩
    rw [e4, ren, Kf_sc hi, b2, a2]
  choose! S' f1 f2 f3 f4 f5 using one
  have hle : ∀ L, n₀ ≤ n₀ + L := fun L => Nat.le_add_right _ _
  obtain ⟨t, t', ρ, y, HL, -⟩ := Mx.lvm_run hl hb
  refine ⟨fun L => S' (n₀ + L), d, fun L => ?_, fun L => f2 _ (hle L), T.comp, T.lv.itin, fun L => hne _, fun L => f5 _ (hle L)⟩
  have hq : 1 ≤ (𝕋).period (l (n₀ + L + 1)) := one_le_two.trans ((𝕋).two_le_period _)
  have g0 := hle L
  have g1 : n₀ ≤ n₀ + L + 1 := by omega
  have k0 := (f4 _ g0).1
  have e1 : ar ((𝕋).period (l (n₀ + L + 1))) (G (S' (n₀ + L))) = ar ((𝕋).period (l (n₀ + L + 1))) (ren (lp l (n₀ + L)) g) := by rw [ar_eq (f1 _ g0) k0 (f2 _ g0), ar_prod (f1 _ g0) k0]
  have e2 : ar (lp l (n₀ + L + 1)) g = ar (lp l (n₀ + L)) g * ar ((𝕋).period (l (n₀ + L + 1))) (G (S' (n₀ + L))) := by rw [e1, lp_succ, hg, ar_mul hs h0 (lp_pos _ _) hq (hne _)]
  have e3 : ren (lp l (n₀ + L + 1)) g = ren ((𝕋).period (l (n₀ + L + 1))) (ren (lp l (n₀ + L)) g) := by rw [lp_succ, hg, ren_mul hs h0 (lp_pos _ _) hq (hne _)]
  have hα : ar ((𝕋).period (l (n₀ + L + 1))) (G (S' (n₀ + L))) ≠ 0 := fun h => hne (n₀ + L + 1) (by rw [e2, h, mul_zero])
  refine ⟨f1 _ g0, f1 _ g1, f4 _ g0, f4 _ g1, hb _, ⟨_, T.lv.itin _, fun k => hb _⟩, T.lv.dyn _, rfl, fun z hz => ?_, fun z hz hj => ?_⟩
  · have hz' : z ∈ Kf (G (S' (n₀ + L + 1))) (src (S' (n₀ + L + 1))) := hz
    rw [f3 _ g1] at hz'
    show _ ∈ Kf (G (S' (n₀ + L))) (src (S' (n₀ + L)))
    rw [f3 _ g0]
    have h5 := image_mono (f := fun z => Φ (h.symm z)) (kn_sub HL (n₀ + L + 1)) hz'
    show (ar (lp l (n₀ + L)) g)⁻¹ * (z / ar ((𝕋).period (l (n₀ + L + 1))) (G (S' (n₀ + L)))) ∈ (fun z => Φ (h.symm z)) '' Tun.Kn x (lp l (n₀ + L))
    have h6 : (ar (lp l (n₀ + L + 1)) g)⁻¹ * z ∈ (fun z => Φ (h.symm z)) '' Tun.Kn x (lp l (n₀ + L)) := h5
    rw [e2, mul_inv] at h6
    convert h6 using 1
    rw [div_eq_mul_inv]; ring
  · show G (S' (n₀ + L + 1)) z = _
    rw [f2 _ g1 hz, e3, ren, sc, inv_inv, ← div_eq_inv_mul, ← e1, iter_eqOn (f2 _ g0) _ hj]

end MLC.Ar
