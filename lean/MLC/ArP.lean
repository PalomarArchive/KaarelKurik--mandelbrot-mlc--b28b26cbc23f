module

public import MLC.ArO
public import MLC.MxTC

@[expose] public section

/-! # The levels of a return map

* `ar q G = (G^(q-1))'(G 0)`: the scaling factor of the `q`-th iterate of a normalized map;
* `A_mul`, `Ret_mul`: **`Ret (n q) c` is the normalized `q`-th iterate of `Ret n c`**, with the factor `ar q (Ret n c)`;
* `lvl_box`: a level with modulus `≥ μ` is given by a point of one compact set `Box`;
* `levels`: **all levels `≥ 1` of all parameters of type `≤ b`**, in one `Box`, with their classes and letters;
* `hist_lim`: the levels `n k, n k - 1, …` have limits for all indices at once. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC

/-- the scaling factor of the `q`-th iterate -/
def ar (q : ℕ) (G : ℂ → ℂ) : ℂ := deriv G^[q - 1] (G 0)

/-- the normalized `q`-th iterate -/
def ren (q : ℕ) (G : ℂ → ℂ) : ℂ → ℂ := sc (ar q G)⁻¹ G^[q]

lemma deriv_iter_f (c : ℂ) (m : ℕ) (z : ℂ) : deriv (f c)^[m] z = 2 ^ m * ∏ j ∈ Finset.range m, (f c)^[j] z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := (Pseudo.f_iter_diff c m z).hasDerivAt
    have h2 := (FinOrb.hasDerivAt_f c ((f c)^[m] z)).comp z h1
    rw [iterate_succ', h2.deriv, ih, Finset.prod_range_succ]; ring

lemma A_eq {p : ℕ} (c : ℂ) : A p c = ar p (f c) := by
  rw [A, ar, deriv_iter_f, Finset.prod_Ico_eq_prod_range]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Nat.add_comm, iterate_succ_apply]

lemma deriv_sc {l : ℂ} (hl : l ≠ 0) {G : ℂ → ℂ} (hG : Differentiable ℂ G) (z : ℂ) : deriv (sc l G) z = deriv G (l * z) := by
  have h1 : HasDerivAt (fun z : ℂ => l * z) l z := by simpa using (hasDerivAt_id z).const_mul l
  have h2 := ((hG (l * z)).hasDerivAt.comp z h1).const_mul l⁻¹
  have h3 : l⁻¹ * (deriv G (l * z) * l) = deriv G (l * z) := by field_simp
  rw [h3] at h2; exact h2.deriv

/-- **the factor of a level is a product** -/
theorem A_mul {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) {c : ℂ} (hA : A n c ≠ 0) : A (n * q) c = A n c * ar q (Ret n c) := by
  have hA' : (A n c)⁻¹ ≠ 0 := inv_ne_zero hA
  have hd : ∀ m, Differentiable ℂ (f c)^[m] := Pseudo.f_iter_diff c
  have e1 : (Ret n c)^[q - 1] = sc (A n c)⁻¹ ((f c)^[n])^[q - 1] := funext fun z => sc_iterate hA' _ _ z
  have e2 : (A n c)⁻¹ * Ret n c 0 = (f c)^[n] 0 := by rw [Ret_apply, zero_div, inv_mul_cancel_left₀ hA]
  have e3 : ar q (Ret n c) = deriv ((f c)^[n])^[q - 1] ((f c)^[n] 0) := by
    rw [ar, e1, deriv_sc hA' (by rw [← iterate_mul]; exact hd _), e2]
  have e4 : (f c)^[n * q - 1] = ((f c)^[n])^[q - 1] ∘ (f c)^[n - 1] := by
    rw [← iterate_mul, ← iterate_add]
    congr 1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq
    simp only [Nat.add_sub_cancel]
    have : (n + 1) * (q + 1) = (n + 1) * q + (n + 1) := by ring
    omega
  have e5 : (f c)^[n - 1] (f c 0) = (f c)^[n] 0 := by rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  rw [A_eq, A_eq, e3, ar, ar, e4]
  have h1 := (hd (n - 1) (f c 0)).hasDerivAt
  have h2 : HasDerivAt ((f c)^[n])^[q - 1] (deriv ((f c)^[n])^[q - 1] ((f c)^[n] 0)) ((f c)^[n - 1] (f c 0)) := by
    rw [e5, ← iterate_mul]; exact (hd _ _).hasDerivAt
  rw [(h2.comp (f c 0) h1).deriv]; ring

/-- **a level is the normalized iterate of a level above it** -/
theorem Ret_mul {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) {c : ℂ} (hA : A n c ≠ 0) (ha : ar q (Ret n c) ≠ 0) : Ret (n * q) c = ren q (Ret n c) := by
  funext z
  have e1 : (Ret n c)^[q] = sc (A n c)⁻¹ ((f c)^[n])^[q] := funext fun z => sc_iterate (inv_ne_zero hA) _ _ z
  rw [ren, e1, Ret_apply, A_mul hn hq hA, sc, sc, inv_inv, inv_inv, iterate_mul]
  have e2 : (A n c)⁻¹ * ((ar q (Ret n c))⁻¹ * z) = z / (A n c * ar q (Ret n c)) := by field_simp
  rw [e2]; ring

/-! ## 2. All levels in one compact set -/

lemma mod_pre {l : ℂ} (hl : l ≠ 0) {A : Set ℂ} {m : ℝ} (h : Funnel.IsMod A m) : Funnel.IsMod (pre l A) m := by
  obtain ⟨m0, E, hE, hon⟩ := h
  refine ⟨m0, fun z => l⁻¹ * E z, ⟨hE.diff.const_mul _, fun z hz => by rw [hE.period z hz], fun z hz w hw e => hE.inj z hz w hw (mul_left_cancel₀ (inv_ne_zero hl) e), fun z hz => ?_⟩, ?_⟩
  · show l * (l⁻¹ * E z) ∈ A
    rw [mul_inv_cancel_left₀ hl]; exact hE.maps hz
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show l * (l⁻¹ * E z) ∈ A
      rw [mul_inv_cancel_left₀ hl, ← hon]; exact mem_image_of_mem E hz
    · intro hw
      have : l * w ∈ E '' Funnel.S m := by rw [hon]; exact hw
      obtain ⟨z, hz, e⟩ := this
      exact ⟨z, hz, by simp only; rw [e, inv_mul_cancel_left₀ hl]⟩

lemma closure_pre' {l : ℂ} (hl : l ≠ 0) (U : Set ℂ) : closure (pre l U) = pre l (closure U) := by
  rw [pre_eq hl, pre_eq hl, Homeomorph.preimage_closure]

open Tun in
/-- **a level with modulus `≥ μ` is given by a point of one compact set** -/
theorem lvl_box {μ : ℝ} (hμ : 0 < μ) : ∃ B δ θ : ℝ, 0 < δ ∧ θ < 1 ∧ ∀ {n : ℕ} {t t' : ℝ} {r : ℂ} {τ : M → M} {d : M}, Po n t t' r → Tuned n t t' r τ → d ≠ q4 → A n (τ d : M) ≠ 0 → Mx.QLAt (τ d : M) n μ →
    ∃ s ∈ Box B δ θ, EqOn (G s) (Ret n (τ d : M)) (src s) ∧ Cls d (G s) (src s) := by
  obtain ⟨B, δ, θ, hδ, hθ, H⟩ := box_of hμ
  refine ⟨B, δ, θ, hδ, hθ, fun {n t t' r τ d} P T hd hA hQ => ?_⟩
  obtain ⟨X, Y, J, h0, hc, m, hm, hmod⟩ := hQ
  have hn := Tn.npos P
  have hA' := inv_ne_zero hA
  have h1 : QL (Ret n (τ d : M)) (pre (A n (τ d : M))⁻¹ X) (pre (A n (τ d : M))⁻¹ Y) := J.ql.sc hA'
  have h2 : 0 ∈ Kf (Ret n (τ d : M)) (pre (A n (τ d : M))⁻¹ X) := by
    rw [Ret, Kf_sc hA']
    show (A n (τ d : M))⁻¹ * 0 ∈ Kf (f (τ d : M))^[n] X
    rwa [mul_zero]
  obtain ⟨s, hs, -, -, e1, e2⟩ := H _ _ _ m h1 (nrm_Ret hn hA) (by rw [closure_pre' hA']; exact mod_pre hA' hmod) hm h2
  refine ⟨s, hs, e1, ?_⟩
  obtain ⟨U, V, hU, hCU⟩ := T.cls d (.inl hd)
  have h3 : Kf (f (τ d : M))^[n] X = Kf (f (τ d : M))^[n] U := McL.mcM71 n _ X Y U V hn J.ql hU h0 hc hCU.1
  have h4 : Cls d (f (τ d : M))^[n] X := by unfold Cls at hCU ⊢; rwa [h3]
  exact (h4.sc hA').transfer (by exact e2) (isOpen_unif (unif_src hs)) (by rw [show Kf (sc (A n (τ d : M))⁻¹ (f (τ d : M))^[n]) (pre (A n (τ d : M))⁻¹ X) = _ from e2.symm]; exact Kf_subset) fun z hz => (e1 hz).symm

local notation "𝕋" => Tn.TT Tn.dht

/-- **the levels `L + 1`, `L ≥ 0`, of the parameters of type `≤ b`** -/
theorem levels (b : ℕ) : ∃ B δ θ : ℝ, 0 < δ ∧ θ < 1 ∧ ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∃ (S : ℕ → Co) (d : ℕ → M),
    (∀ L, S L ∈ Box B δ θ ∧ EqOn (G (S L)) (Ret ((𝕋).lvlPeriod l (L + 1)) x) (src (S L)) ∧ Cls (d L) (G (S L)) (src (S L)) ∧ A ((𝕋).lvlPeriod l (L + 1)) x ≠ 0 ∧ (𝕋).comp ((𝕋).pre l (L + 1)) (d L) = x ∧
      (𝕋).Itin (d L) fun k => l (L + 1 + k)) ∧ ∀ L, d L = (𝕋).τ (l (L + 1)) (d (L + 1)) := by
  obtain ⟨μ, hμ, hA⟩ := Mx.thmA b
  obtain ⟨B, δ, θ, hδ, hθ, H⟩ := lvl_box hμ
  refine ⟨B, δ, θ, hδ, hθ, fun x l hl hb => ?_⟩
  have hF : Ck.Feig (x : ℂ) b := (Ck.feig_iff _ b).1 (Mx.itin_feig hl hb)
  obtain ⟨t, t', ρ, y, HL, -⟩ := Mx.lvm_run hl hb
  have key : ∀ L, ∃ s : Co, ∃ d : M, s ∈ Box B δ θ ∧ EqOn (G s) (Ret ((𝕋).lvlPeriod l (L + 1)) x) (src s) ∧ Cls d (G s) (src s) ∧ A ((𝕋).lvlPeriod l (L + 1)) x ≠ 0 ∧ (𝕋).comp ((𝕋).pre l (L + 1)) d = x ∧
      (𝕋).Itin d fun k => l (L + 1 + k) := fun L => by
    obtain ⟨d, h1, h2⟩ := Wr.shift (L + 1) hl
    obtain ⟨s, s', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht ((𝕋).pre l L) (l L)
    have hp : (𝕋).pre l (L + 1) = (𝕋).pre l L ++ [l L] := by simp [TuningData.pre, List.range_succ]
    rw [← hp, ← Lit.lvl_eq] at P T
    have hr : (𝕋).lvlPeriod l (L + 1) ∈ renPeriods (x : ℂ) := by rw [Ck.periods_eq hl]; exact ⟨L, rfl⟩
    have hAn : A ((𝕋).lvlPeriod l (L + 1)) x ≠ 0 := A_ne hr
    have hD : Ck.DHRen (x : ℂ) ((𝕋).lvlPeriod l (L + 1)) := (Ck.dhRen_iff (Bd.renPeriods_infinite₀ Ck.out hl) _).2 hr
    obtain ⟨S, hS, e1, e2⟩ := H P T (Wd.itin_ne h2) (by rw [h1]; exact hAn) (by rw [h1]; exact hA x x.2 hF _ hD)
    rw [h1] at e1
    exact ⟨S, d, hS, e1, e2, hAn, h1, h2⟩
  choose S d h using key
  refine ⟨S, d, h, fun L => ?_⟩
  have h1 := (h L).2.2.2.2.1
  have h2 := (h (L + 1)).2.2.2.2.1
  have hp : (𝕋).pre l (L + 1 + 1) = (𝕋).pre l (L + 1) ++ [l (L + 1)] := by simp [TuningData.pre, List.range_succ]
  rw [hp, (𝕋).comp_append] at h2
  exact (𝕋).comp_injective _ (h1.trans h2.symm)

lemma fin_letters (b : ℕ) : {i : (𝕋).P | (𝕋).period i ≤ b}.Finite := by
  have e : {i : (𝕋).P | (𝕋).period i ≤ b} = ⋃ n ∈ Finset.range (b + 1), {i | (𝕋).period i = n} := by ext i; simp
  rw [e]; exact Finset.finite_toSet _ |>.biUnion fun n _ => Bd.fin_of (sizeF Tn.dht) n

/-- **limits of all levels at once**: the levels `n k - m + 1`, `m = 0, 1, …` -/
theorem hist_lim {b : ℕ} {B δ θ : ℝ} (hδ : 0 < δ) (hθ : θ < 1) {l : ℕ → ℕ → (𝕋).P} (hb : ∀ k j, (𝕋).period (l k j) ≤ b) {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M} (hS : ∀ k L, S k L ∈ Box B δ θ)
    (hc : ∀ k L, Cls (d k L) (G (S k L)) (src (S k L))) (hd : ∀ k L, d k L = (𝕋).τ (l k (L + 1)) (d k (L + 1))) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∃ (φ : ℕ → ℕ) (s : ℕ → Co) (y : ℕ → M) (i : ℕ → (𝕋).P), StrictMono φ ∧ ∀ m, s m ∈ Box B δ θ ∧ Tendsto (fun k => S (φ k) (n (φ k) - m)) atTop (𝓝 (s m)) ∧ Tendsto (fun k => d (φ k) (n (φ k) - m)) atTop (𝓝 (y m)) ∧
      (∀ᶠ k in atTop, l (φ k) (n (φ k) - m) = i m) ∧ (𝕋).period (i m) ≤ b ∧ Cls (y m) (G (s m)) (src (s m)) ∧ y (m + 1) = (𝕋).τ (i m) (y m) := by
  have hf : Finite {i : (𝕋).P // (𝕋).period i ≤ b} := (fin_letters b).to_subtype
  let _ : TopologicalSpace {i : (𝕋).P // (𝕋).period i ≤ b} := ⊥
  have : DiscreteTopology {i : (𝕋).P // (𝕋).period i ≤ b} := ⟨rfl⟩
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hK : IsCompact (univ.pi fun _ : ℕ => (Box B δ θ ×ˢ (univ : Set M)) ×ˢ (univ : Set {i : (𝕋).P // (𝕋).period i ≤ b})) :=
    isCompact_univ_pi fun _ => ((box_compact hδ hθ).prod isCompact_univ).prod isCompact_univ
  obtain ⟨p, hp, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun k m => ((S k (n k - m), d k (n k - m)), ⟨l k (n k - m), hb _ _⟩)) fun k m _ => ⟨⟨hS _ _, mem_univ _⟩, mem_univ _⟩
  have hl' := fun m => (tendsto_pi_nhds.1 hl) m
  have a1 : ∀ m, Tendsto (fun k => S (φ k) (n (φ k) - m)) atTop (𝓝 (p m).1.1) := fun m => ((continuous_fst.comp continuous_fst).tendsto _).comp (hl' m)
  have a2 : ∀ m, Tendsto (fun k => d (φ k) (n (φ k) - m)) atTop (𝓝 (p m).1.2) := fun m => ((continuous_snd.comp continuous_fst).tendsto _).comp (hl' m)
  have a3 : ∀ m, ∀ᶠ k in atTop, l (φ k) (n (φ k) - m) = (p m).2.1 := fun m => by
    have h1 : Tendsto (fun k => (⟨l (φ k) (n (φ k) - m), hb _ _⟩ : {i : (𝕋).P // (𝕋).period i ≤ b})) atTop (𝓝 (p m).2) := (continuous_snd.tendsto _).comp (hl' m)
    rw [nhds_discrete, tendsto_pure] at h1
    exact h1.mono fun k hk => congrArg Subtype.val hk
  have a4 : ∀ m, (p m).1.1 ∈ Box B δ θ := fun m => (hp m (mem_univ m)).1.1
  refine ⟨φ, fun m => (p m).1.1, fun m => (p m).1.2, fun m => (p m).2.1, hφ, fun m => ⟨a4 m, a1 m, a2 m, a3 m, (p m).2.2, limclass TnE.lyu413 hδ hθ (fun k => hS _ _) (a4 m) (a1 m) (a2 m) fun k => hc _ _, ?_⟩⟩
  -- the link
  obtain ⟨t, t', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht [] (p m).2.1
  have hτ : Continuous ((𝕋).τ (p m).2.1) := T.cont
  refine tendsto_nhds_unique (a2 (m + 1)) (((hτ.tendsto _).comp (a2 m)).congr' ?_)
  filter_upwards [a3 m, (hn.comp hφ.tendsto_atTop).eventually_gt_atTop m] with k k1 k2
  have k3 : m < n (φ k) := k2
  have e : n (φ k) - m = n (φ k) - (m + 1) + 1 := by omega
  rw [comp_apply, hd (φ k) (n (φ k) - (m + 1)), ← e, k1]

end MLC.Ar
