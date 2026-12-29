module

public import MLC.ArZN

@[expose] public section

/-! # The class of a near map

For a map `R` near a level `s` the filled set is `Kf R (Stay (G s) (src s) r)`: the points whose orbits do not leave the domain where `R` is near `G s`. So the class of `R` needs no choice of a domain.

* `Sq`: a sequence of near maps with errors tending to `0`; `Sq.small`, `Sq.deep`, `Sq.ql`, `Sq.cls_lim`;
* `copy_seq`: the class of `R k` is `τ_i` of the class of its renormalization;
* **`near_dyn`: the same with one `ε` for all pairs of levels.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ}

/-- the part of a joint neighborhood of a compact set -/
lemma joint_cpt {K : Set ℂ} (hK : IsCompact K) {p : ℕ × ℂ → Prop} (h : ∀ z ∈ K, ∀ᶠ u in atTop ×ˢ 𝓝 z, p u) : ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ᶠ k in atTop, ∀ z ∈ O, p (k, z) := by
  have h1 : {u | p u} ∈ (atTop : Filter ℕ) ×ˢ 𝓝ˢ K := hK.mem_prod_nhdsSet_of_forall h
  obtain ⟨P, hP, Q, hQ, h2⟩ := eventually_prod_iff.1 h1
  obtain ⟨O, o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 hQ
  exact ⟨O, o1, o2, hP.mono fun k hk z hz => h2 hk (o3 hz)⟩

lemma Nr.le {r r' : ℕ} {ε ε' : ℝ} {s : Co} {R : ℂ → ℂ} (h : Nr r ε s R) (hr : r ≤ r') (hε : ε ≤ ε') : Nr r' ε' s R :=
  ⟨h.diff.mono (stay_mono hr), fun z hz => (h.near z (stay_mono hr hz)).trans hε⟩

lemma kf_stay_eq (g : ℂ → ℂ) (U : Set ℂ) (n : ℕ) : Kf g (Stay g U n) = Kf g U :=
  Subset.antisymm (fun _ hz k => hz k 0 (Nat.zero_le _)) fun _ hz k => kf_stay n (kf_iter hz k)

/-- a sequence of near maps, the errors tend to `0` -/
structure Sq (B δ θ : ℝ) (r : ℕ) (S : ℕ → Co) (s : Co) (y : M) (R : ℕ → ℂ → ℂ) : Prop where
  box : ∀ k, S k ∈ Box B δ θ
  mem : s ∈ Box B δ θ
  lim : Tendsto S atTop (𝓝 s)
  cls : Cls y (G s) (src s)
  nr : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ k, Nr r (ε k) (S k) (R k)
  nrm : ∀ k, Nrm (R k)
  one : 1 ≤ r

section
variable {S : ℕ → Co} {s : Co} {y : M} {R : ℕ → ℂ → ℂ} {r : ℕ}

lemma Sq.sub (H : Sq B δ θ r S s y R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Sq B δ θ r (fun k => S (φ k)) s y (fun k => R (φ k)) := by
  obtain ⟨ε, h1, h2⟩ := H.nr
  exact ⟨fun k => H.box _, H.mem, H.lim.comp hφ, H.cls, ⟨fun k => ε (φ k), h1.comp hφ, fun k => h2 _⟩, fun k => H.nrm _, H.one⟩

lemma Sq.up (H : Sq B δ θ r S s y R) {r' : ℕ} (hr : r ≤ r') : Sq B δ θ r' S s y R := by
  obtain ⟨ε, h1, h2⟩ := H.nr
  exact ⟨H.box, H.mem, H.lim, H.cls, ⟨ε, h1, fun k => (h2 k).le hr le_rfl⟩, H.nrm, H.one.trans hr⟩

lemma Sq.cv (H : Sq B δ θ r S s y R) (hδ : 0 < δ) (hθ : θ < 1) : Cv R (G s) (Stay (G s) (src s) r) := by
  obtain ⟨ε, h1, h2⟩ := H.nr
  exact nr_cv hδ hθ H.box H.mem H.lim H.cls.1 h2 h1

/-- limits of points that do not leave -/
lemma Sq.orb (H : Sq B δ θ r S s y R) (hδ : 0 < δ) (hθ : θ < 1) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (h : ∀ᶠ k in atTop, v k ∈ Kf (R k) (Stay (G (S k)) (src (S k)) r)) : w ∈ Kf (G s) (src s) := by
  obtain ⟨ε, h1, h2⟩ := H.nr
  have key : ∀ n, Tendsto (fun k => (R k)^[n] (v k)) atTop (𝓝 ((G s)^[n] w)) → (G s)^[n] w ∈ src s := fun n hn =>
    src_lim hθ H.box H.mem H.lim hn (h.mono fun k hk => ⟨hk n 0 (Nat.zero_le _), by simpa using hk n 1 H.one⟩)
  have : ∀ n, Tendsto (fun k => (R k)^[n] (v k)) atTop (𝓝 ((G s)^[n] w)) := fun n => by
    induction n with
    | zero => exact hv
    | succ n ih =>
      have h3 := g_lim hδ H.mem (box_nw H.box H.lim) ih (key n ih)
      have h4 : Tendsto (fun k => R k ((R k)^[n] (v k)) - G (S k) ((R k)^[n] (v k))) atTop (𝓝 0) :=
        squeeze_zero_norm' (h.mono fun k hk => (h2 k).near _ (hk n)) h1
      have h5 := h3.add h4
      rw [add_zero] at h5
      simp only [iterate_succ_apply']
      exact h5.congr fun k => by ring
  exact fun n => key n (this n)

/-- the filled sets are near the filled set of the limit -/
lemma Sq.small (H : Sq B δ θ r S s y R) (hδ : 0 < δ) (hθ : θ < 1) {O : Set ℂ} (hO : IsOpen O) (hK : Kf (G s) (src s) ⊆ O) : ∀ᶠ k in atTop, Kf (R k) (Stay (G (S k)) (src (S k)) r) ⊆ O := by
  by_contra hcon
  obtain ⟨φ, hφ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  choose v h1 h2 using fun k => not_subset.1 (hne k)
  have hvB : ∀ k, v k ∈ closedBall (0 : ℂ) B := fun k => mem_closedBall_zero_iff.2 (src_bdd hθ (H.box _) (h1 k 0 0 (Nat.zero_le _)))
  obtain ⟨w, -, ψ, hψ, hw⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq hvB
  have h3 := (H.sub (hφ.comp hψ).tendsto_atTop).orb hδ hθ hw (.of_forall fun k => h1 (ψ k))
  obtain ⟨k, hk⟩ := (hw.eventually (hO.mem_nhds (hK h3))).exists
  exact h2 _ hk

lemma Sq.cpt (H : Sq B δ θ r S s y R) (hδ : 0 < δ) {C : Set ℂ} (hC : IsCompact C) {m : ℕ} (h : C ⊆ Stay (G s) (src s) m) : ∀ᶠ k in atTop, C ⊆ Stay (G (S k)) (src (S k)) m := by
  obtain ⟨O, -, o2, o3⟩ := joint_cpt hC fun z hz => stay_joint hδ H.box H.mem H.lim m (h hz)
  exact o3.mono fun k hk z hz => hk z (o2 hz)

lemma Sq.deep (H : Sq B δ θ r S s y R) (hδ : 0 < δ) (hθ : θ < 1) (m : ℕ) : ∀ᶠ k in atTop, Kf (R k) (Stay (G (S k)) (src (S k)) r) ⊆ Stay (G (S k)) (src (S k)) m := by
  obtain ⟨O, o1, o2, o3⟩ := sub_stay hδ hθ H.box H.mem H.lim H.cls.1 m
  filter_upwards [H.small hδ hθ o1 o2, o3] with k h1 h2 using h1.trans h2

/-- a point that does not leave a larger piece does not leave a smaller one -/
lemma kf_eq_of {g : ℂ → ℂ} {U V : Set ℂ} (h : Kf g U ⊆ V) (h' : V ⊆ U) : Kf g V = Kf g U :=
  Subset.antisymm (fun _ hz k => h' (hz k)) fun _ hz k => h (kf_iter hz k)

/-- quadratic-like restrictions in a given `Stay` -/
lemma Sq.ql (H : Sq B δ θ r S s y R) (hδ : 0 < δ) (hθ : θ < 1) {r' : ℕ} (hr : r ≤ r') : ∃ r₃, r' ≤ r₃ ∧ ∀ᶠ k in atTop, ∃ U V, QL (R k) U V ∧ Stay (G (S k)) (src (S k)) r₃ ⊆ U ∧ U ⊆ Stay (G (S k)) (src (S k)) r' ∧
    V ⊆ Stay (G (S k)) (src (S k)) r' ∧ Kf (R k) U = Kf (R k) (Stay (G (S k)) (src (S k)) r) := by
  obtain ⟨ε, h1, h2⟩ := (H.up hr).nr
  obtain ⟨r₃, μ, -, h3⟩ := near_seq hδ hθ H.box H.mem H.lim H.cls h2 h1 H.nrm
  refine ⟨max r' r₃, le_max_left _ _, ?_⟩
  filter_upwards [h3, H.deep hδ hθ r₃] with k ⟨U, V, a1, a2, a3, a4, _⟩ hk
  exact ⟨U, V, a1, (stay_mono (le_max_right _ _)).trans a2, a3, a4, kf_eq_of (hk.trans a2) (a3.trans (stay_mono hr))⟩

/-- **the classes converge** -/
theorem Sq.cls_lim (H : Sq B δ θ r S s y R) (hδ : 0 < δ) (hθ : θ < 1) {z : ℕ → M} (hz : ∀ᶠ k in atTop, Cls (z k) (R k) (Stay (G (S k)) (src (S k)) r)) : Tendsto z atTop (𝓝 y) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  refine tendsto_of_subseq_tendsto fun ν hν => ?_
  obtain ⟨z₀, -, φ, hφ, hl⟩ := (isCompact_univ (X := M)).tendsto_subseq (x := fun k => z (ν k)) fun _ => mem_univ _
  have hνφ : Tendsto (fun k => ν (φ k)) atTop atTop := hν.comp hφ.tendsto_atTop
  have H' := H.sub hνφ
  obtain ⟨r₃, hr₃, h1⟩ := H'.ql hδ hθ le_rfl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (hνφ.eventually hz))
  have hsh := tendsto_add_atTop_nat N
  choose U V a1 a2 a3 a4 a5 using fun k => (hN (k + N) (Nat.le_add_left _ _)).1
  have a6 := fun k => (hN (k + N) (Nat.le_add_left _ _)).2
  have hQ := ql_G hθ H.mem
  have h2 : Cls z₀ (G s) (Stay (G s) (src s) (r₃ + 1)) := by
    refine TnE.lyu413 (fun k => z (ν (φ (k + N)))) z₀ (fun k => R (ν (φ (k + N)))) (G s) U V _ _ (hl.comp hsh) a1 (fun k => H.nrm _) (fun k => ?_) (stay_ql hQ H.cls.1 r₃) (nrm_G hδ H.mem) (by rw [kf_stay_eq]; exact H.cls.1) fun C h3 h4 => ⟨?_, ?_⟩
    · exact (a6 k).transfer (a5 k) (a1 k).isOpen (by rw [← a5 k]; exact Kf_subset) fun _ _ => rfl
    · exact ((H'.sub hsh).cpt hδ h4 h3).mono fun k hk => hk.trans ((stay_mono (Nat.le_succ _)).trans (a2 k))
    · exact ((H'.sub hsh).cv hδ hθ).unif h4 (h3.trans (stay_mono (by omega)))
  have h3 : Cls z₀ (G s) (src s) := h2.transfer (kf_stay_eq _ _ _).symm hQ.isOpen (by rw [kf_stay_eq]; exact Kf_subset) fun _ _ => rfl
  have h4 : z₀ = y := Ly.cls_inj hQ h3 H.cls
  exact ⟨φ, h4 ▸ hl⟩

end

/-! ## The class of the renormalization -/

lemma per_nil (i : (𝕋).P) : per 𝕋 [] i = (𝕋).period i := by simp [per, TuningData.wordPeriod]

lemma sc_ren {q : ℕ} {F : ℂ → ℂ} (h : ar q F ≠ 0) : sc (ar q F) (ren q F) = F^[q] := by
  funext z; rw [sc, ren, sc, inv_inv, inv_mul_cancel_left₀ h, inv_mul_cancel_left₀ h]

/-- orbits of the approximants of points near a compact set -/
lemma Cv.tube {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {W : Set ℂ} (C : Cv F g W) {a : ℕ → ℂ} {α : ℂ} (ha : Tendsto a atTop (𝓝 α)) (hα : α ≠ 0) {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (m : ℕ)
    (h : ∀ z ∈ K, ∀ j ≤ m, g^[j] (z / α) ∈ O ∩ W) : ∃ O', IsOpen O' ∧ K ⊆ O' ∧ ∀ᶠ k in atTop, ∀ z ∈ O', ∀ j ≤ m, (F k)^[j] (z / a k) ∈ O := by
  refine joint_cpt (p := fun u => ∀ j ≤ m, (F u.1)^[j] (u.2 / a u.1) ∈ O) hK fun z hz => ?_
  rw [Filter.eventually_iff_seq_eventually]
  intro x hx
  have h1 : Tendsto (fun n => (x n).1) atTop atTop := tendsto_fst.comp hx
  have h2 : Tendsto (fun n => (x n).2 / a (x n).1) atTop (𝓝 (z / α)) := (tendsto_snd.comp hx).div (ha.comp h1) hα
  have h3 : ∀ j ∈ Finset.range (m + 1), ∀ᶠ n in atTop, (F (x n).1)^[j] ((x n).2 / a (x n).1) ∈ O := fun j hj => by
    have := Finset.mem_range.1 hj
    exact ((C.sub h1).orb h2 j fun i hi => (h z hz i (by omega)).2).eventually (hO.mem_nhds (h z hz j (by omega)).1)
  filter_upwards [(Finset.eventually_all _).2 h3] with n hn j hj using hn j (Finset.mem_range.2 (by omega))

/-- **the class of `R k` is the image, under the tuning map of a word, of the class of its renormalization**: `R k → G σ₀`, and the renormalizations converge to `G σ₁`, the renormalization of `G σ₀` -/
theorem copy_word (hδ : 0 < δ) (hθ : θ < 1) {r : ℕ} {S₀ S₁ : ℕ → Co} {σ₀ σ₁ : Co} {y₀ y₁ : M} {R R' : ℕ → ℂ → ℂ} {w : List (𝕋).P} {i : (𝕋).P} {α : ℂ} (H₀ : Sq B δ θ r S₀ σ₀ y₀ R) (H₁ : Sq B δ θ r S₁ σ₁ y₁ R') (hq4 : y₁ ≠ Tun.q4) (hdyn : (y₀ : ℂ) = pt 𝕋 w i y₁) {q : ℕ} (hqp : q = per 𝕋 w i) (hq : 0 < q)
    (har : α = ar q (G σ₀)) (hα : α ≠ 0) (hnest : ∀ z ∈ Kf (G σ₁) (src σ₁), z / α ∈ Kf (G σ₀) (src σ₀)) (hlink : ∀ z ∈ src σ₁, (∀ j < q, (G σ₀)^[j] (z / α) ∈ src σ₀) → G σ₁ z = α * (G σ₀)^[q] (z / α))
    (hR : ∀ k, R' k = ren q (R k)) {z x : ℕ → M} (hz : ∀ k, Cls (z k) (R k) (Stay (G (S₀ k)) (src (S₀ k)) r)) (hx : ∀ k, Cls (x k) (R' k) (Stay (G (S₁ k)) (src (S₁ k)) r)) :
    ∀ᶠ k in atTop, (z k : ℂ) = pt 𝕋 w i (x k) := by
  have C₀ := H₀.cv hδ hθ
  set a : ℕ → ℂ := fun k => ar q (R k) with had
  have ha : Tendsto a atTop (𝓝 α) := by rw [har]; exact C₀.ar (fun j _ => kf_stay _ (kf_iter H₀.cls.1 j)) hq
  have hQ₀ := ql_G hθ H₀.mem
  have hQ₁ := ql_G hθ H₁.mem
  obtain ⟨r₃, hr₃, h1⟩ := H₀.ql hδ hθ le_rfl
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  have hsh := tendsto_add_atTop_nat N
  choose U V a1 a2 a3 a4 a5 using fun k => hN (k + N) (Nat.le_add_left _ _)
  have hzl : Tendsto z atTop (𝓝 y₀) := H₀.cls_lim hδ hθ (.of_forall hz)
  suffices h : ∀ᶠ k in atTop, (z (k + N) : ℂ) = pt 𝕋 w i (x (k + N)) by
    obtain ⟨N', hN'⟩ := eventually_atTop.1 h
    refine eventually_atTop.2 ⟨N' + N, fun k hk => ?_⟩
    have := hN' (k - N) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this
  refine copy_lim (w := w) (g := fun k => R (k + N)) (g₀ := G σ₀) (X := U) (Y := V) (X₀ := Stay (G σ₀) (src σ₀) (r₃ + 1)) (Y₀ := Stay (G σ₀) (src σ₀) r₃) (z := fun k => z (k + N)) (x := fun k => x (k + N)) (y₀ := y₀) i hq4 hdyn a1
    (fun k => (hz _).transfer (a5 k) (a1 k).isOpen (by rw [← a5 k]; exact Kf_subset) fun _ _ => rfl) (stay_ql hQ₀ H₀.cls.1 r₃) (by rw [kf_stay_eq]; exact H₀.cls.1) (hzl.comp hsh)
    (fun C h3 h4 => ⟨((H₀.sub hsh).cpt hδ h4 h3).mono fun k hk => hk.trans ((stay_mono (Nat.le_succ _)).trans (a2 k)), ((H₀.sub hsh).cv hδ hθ).unif h4 (h3.trans (stay_mono (by omega)))⟩) fun O hO hKO => ?_
  rw [kf_stay_eq] at hKO
  rw [← hqp]
  -- small pieces of the finer level
  have hK₁ := hQ₁.isCompact_Kf
  obtain ⟨O₁, o1, o2, o3⟩ := C₀.tube ha hα hK₁ hO q fun w hw j _ => ⟨hKO (kf_iter (hnest w hw) j), kf_stay _ (kf_iter (hnest w hw) j)⟩
  obtain ⟨O₂, p1, p2, p3⟩ := (box_cv hδ (fun _ => H₀.mem) H₀.mem (tendsto_const_nhds (x := σ₀))).tube (tendsto_const_nhds (x := α)) hα hK₁ (hO.inter hQ₀.isOpen) q
    fun w hw j _ => ⟨⟨hKO (kf_iter (hnest w hw) j), hnest w hw j⟩, hnest w hw j⟩
  obtain ⟨-, p4⟩ := p3.exists
  obtain ⟨n₁, hn₁⟩ := stay_sub hδ hθ H₁.box H₁.mem H₁.lim o1 o2
  obtain ⟨n₂, hn₂⟩ := stay_small hQ₁ p1 p2
  set n := max r (max n₁ n₂) with hn
  have hnr : r ≤ n := le_max_left _ _
  have hsO : Stay (G σ₁) (src σ₁) n ⊆ O₂ := hn₂ n (by omega)
  -- the renormalization of the limit
  set E := pre α (Stay (G σ₁) (src σ₁) (n + 1)) with hE
  set F := pre α (Stay (G σ₁) (src σ₁) n) with hF
  have horb : ∀ w ∈ F, ∀ j ≤ q, (G σ₀)^[j] w ∈ O ∩ src σ₀ := fun w hw j hj => by
    have := p4 (α * w) (hsO hw) j hj
    rwa [mul_div_cancel_left₀ _ hα] at this
  have hEF : E ⊆ F := fun w hw => stay_mono (Nat.le_succ _) hw
  have he : EqOn (sc α (G σ₁)) (G σ₀)^[q] E := fun w hw => by
    have h2 := hlink (α * w) (hw 0 (Nat.zero_le _)) fun j hj => by rw [mul_div_cancel_left₀ _ hα]; exact (horb w (hEF hw) j hj.le).2
    rw [mul_div_cancel_left₀ _ hα] at h2
    rw [sc, h2, inv_mul_cancel_left₀ hα]
  have hql : QL (G σ₀)^[q] E F := ((stay_ql hQ₁ H₁.cls.1 n).sc hα).congr he
  have hKE : Kf (G σ₀)^[q] E = pre α (Kf (G σ₁) (src σ₁)) := by rw [← Kf_congr he, Kf_sc hα, kf_stay_eq]
  have hcE : Cls y₁ (sc α (G σ₁)) E := Cls.sc hα (H₁.cls.transfer (kf_stay_eq _ _ _) hQ₁.isOpen Kf_subset fun _ _ => rfl)
  have hc0 : 0 ∈ Kf (G σ₀)^[q] E := by rw [← Kf_congr he]; exact hcE.1
  have hcc : IsConnected (Kf (G σ₀)^[q] E) := by rw [← Kf_congr he]; exact hcE.2.1
  -- the renormalizations of the approximants
  obtain ⟨r₄, -, h2⟩ := H₁.ql hδ hθ hnr
  obtain ⟨N', hN'⟩ := eventually_atTop.1 h2
  choose! U' V' b1 b2 b3 b4 b5 using hN'
  obtain ⟨O₃, c1, c2, c3⟩ := sub_stay hδ hθ H₁.box H₁.mem H₁.lim H₁.cls.1 r₄
  have hKc : IsCompact (Kf (G σ₀)^[q] E) := hql.isCompact_Kf
  obtain ⟨O₀, d1, d2, d3⟩ := joint_cpt (p := fun u => a u.1 * u.2 ∈ O₃) hKc fun w hw => by
    have h3 : Tendsto (fun u : ℕ × ℂ => a u.1 * u.2) (atTop ×ˢ 𝓝 w) (𝓝 (α * w)) := (ha.comp tendsto_fst).mul tendsto_snd
    exact h3.eventually (c1.mem_nhds (c2 (by rw [hKE] at hw; exact hw)))
  have hane : ∀ᶠ k in atTop, a k ≠ 0 := ha.eventually_ne hα
  have hKk : ∀ k, a k ≠ 0 → N' ≤ k → Kf (R k)^[q] (pre (a k) (U' k)) = pre (a k) (Kf (R' k) (Stay (G (S₁ k)) (src (S₁ k)) r)) := fun k k1 k2 => by
    rw [← sc_ren k1, ← hR, Kf_sc k1, b5 k k2]
  refine ⟨E, F, fun k => pre (a (k + N)) (U' (k + N)), fun k => pre (a (k + N)) (V' (k + N)), O₀, hql, hc0, hcc, fun w hw => (horb w hw 0 (Nat.zero_le _)).1, fun w hw j hj => (horb w (hEF hw) j hj.le).1, d1, d2, ?_, fun O' h3 h4 => ?_⟩
  · filter_upwards [hsh.eventually hane, hsh.eventually_ge_atTop N', hsh.eventually d3, hsh.eventually c3, hsh.eventually o3, hsh.eventually hn₁] with k k1 k2 k3 k4 k5 k6
    have hs : ∀ w ∈ pre (a (k + N)) (V' (k + N)), ∀ j ≤ q, (R (k + N))^[j] w ∈ O := fun w hw j hj => by
      have := k5 (a (k + N) * w) (k6 (stay_mono (by omega) (b4 _ k2 hw))) j hj
      rwa [mul_div_cancel_left₀ _ k1] at this
    have h5 : QL (R (k + N))^[q] (pre (a (k + N)) (U' (k + N))) (pre (a (k + N)) (V' (k + N))) := by rw [← sc_ren k1, ← hR]; exact (b1 _ k2).sc k1
    refine ⟨h5, ?_, fun w hw => hs w hw 0 (Nat.zero_le _), fun w hw j hj => hs w (h5.subset hw) j hj.le, fun w hw => b2 _ k2 (k4 (k3 w hw))⟩
    rw [← sc_ren k1, ← hR]
    exact Cls.sc k1 ((hx _).transfer (b5 _ k2) (b1 _ k2).isOpen (by rw [← b5 _ k2]; exact Kf_subset) fun _ _ => rfl)
  · obtain ⟨O₄, e1, e2, e3⟩ := joint_cpt (p := fun u => u.2 / a u.1 ∈ O') hK₁ fun w hw => by
      have h5 : Tendsto (fun u : ℕ × ℂ => u.2 / a u.1) (atTop ×ˢ 𝓝 w) (𝓝 (w / α)) := tendsto_snd.div (ha.comp tendsto_fst) hα
      refine h5.eventually (h3.mem_nhds (h4 ?_))
      rw [hKE]; show α * (w / α) ∈ Kf (G σ₁) (src σ₁)
      rwa [mul_div_cancel₀ _ hα]
    filter_upwards [hsh.eventually hane, hsh.eventually_ge_atTop N', hsh.eventually e3, hsh.eventually (H₁.small hδ hθ e1 e2)] with k k1 k2 k3 k4
    rw [hKk _ k1 k2]
    intro w hw
    have : a (k + N) * w / a (k + N) ∈ O' := k3 _ (k4 hw)
    rwa [mul_div_cancel_left₀ _ k1] at this

/-- **the class of `R k` is `τ_i` of the class of its renormalization** -/
theorem copy_seq (hδ : 0 < δ) (hθ : θ < 1) {r : ℕ} {S₀ S₁ : ℕ → Co} {σ₀ σ₁ : Co} {y₀ y₁ : M} {R R' : ℕ → ℂ → ℂ} {i : (𝕋).P} {α : ℂ} (H₀ : Sq B δ θ r S₀ σ₀ y₀ R) (H₁ : Sq B δ θ r S₁ σ₁ y₁ R') (P : Pr b B δ θ i σ₀ σ₁ y₀ y₁ α)
    (hR : ∀ k, R' k = ren ((𝕋).period i) (R k)) {z x : ℕ → M} (hz : ∀ k, Cls (z k) (R k) (Stay (G (S₀ k)) (src (S₀ k)) r)) (hx : ∀ k, Cls (x k) (R' k) (Stay (G (S₁ k)) (src (S₁ k)) r)) :
    ∀ᶠ k in atTop, z k = (𝕋).τ i (x k) := by
  have := copy_word hδ hθ (w := []) H₀ H₁ P.q4 (by rw [P.dyn]; rfl) (per_nil i).symm P.pos P.ar (P.ne hθ) P.nest P.link hR hz hx
  exact this.mono fun k hk => Subtype.ext hk

/-! ## One `ε` for all pairs -/

/-- points that do not leave stay in any given `Stay` -/
theorem near_deep (hδ : 0 < δ) (hθ : θ < 1) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) : ∃ ε > 0, ∀ s ∈ Box B δ θ, ∀ y : M, Cls y (G s) (src s) → ∀ R, Nr r ε s R → Nrm R → Kf R (Stay (G s) (src s) r) ⊆ Stay (G s) (src s) m := by
  by_contra! hcon
  choose S hS y hc R hR hn hne using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨⟨s, y₀⟩, hp, φ, hφ, hl⟩ := ((show IsCompact (Box B δ θ) from box_compact hδ hθ).prod (isCompact_univ (X := M))).tendsto_subseq (x := fun k => (S k, y k)) fun k => ⟨hS k, mem_univ _⟩
  have l1 : Tendsto (fun k => S (φ k)) atTop (𝓝 s) := (continuous_fst.tendsto _).comp hl
  have l2 : Tendsto (fun k => y (φ k)) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hl
  have H : Sq B δ θ r (fun k => S (φ k)) s y₀ (fun k => R (φ k)) := ⟨fun k => hS _, hp.1, l1, limclass TnE.lyu413 hδ hθ (fun k => hS _) hp.1 l1 l2 fun k => hc _,
    ⟨fun k => 1 / ((φ k : ℝ) + 1), tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop, fun k => hR _⟩, fun k => hn _, hr⟩
  obtain ⟨k, hk⟩ := (H.deep hδ hθ m).exists
  exact hne _ hk

/-- **the filled set of the renormalization, divided by the factor, is in the filled set** -/
theorem near_nest (b : ℕ) (B : ℝ) (hδ : 0 < δ) (hθ : θ < 1) {r : ℕ} (hr : 1 ≤ r) : ∃ ε > 0, ∀ (i : (𝕋).P) (s₀ s₁ : Co) (y₀ y₁ : M) (a : ℂ), Pr b B δ θ i s₀ s₁ y₀ y₁ a → ∀ R, Nr r ε s₀ R →
    Nr r ε s₁ (ren ((𝕋).period i) R) → Nrm (ren ((𝕋).period i) R) → ar ((𝕋).period i) R ≠ 0 ∧
      ∀ w ∈ Kf (ren ((𝕋).period i) R) (Stay (G s₁) (src s₁) r), w / ar ((𝕋).period i) R ∈ Kf R (Stay (G s₀) (src s₀) r) := by
  obtain ⟨n₁, h1⟩ := pr_near b B hδ hθ
  obtain ⟨ε₁, e1, h2⟩ := h1 (max n₁ r) (le_max_left _ _) r (le_max_right _ _) 1 one_pos
  obtain ⟨ε₂, e2, h3⟩ := near_deep (B := B) hδ hθ hr (max n₁ r)
  refine ⟨min ε₁ ε₂, lt_min e1 e2, fun i s₀ s₁ y₀ y₁ a P R hR hR' hn => ?_⟩
  obtain ⟨k1, -, k2⟩ := h2 i s₀ s₁ y₀ y₁ a P R (hR.le le_rfl (min_le_left _ _))
  have k3 := h3 s₁ P.b₁ y₁ P.c₁ _ (hR'.le le_rfl (min_le_right _ _)) hn
  refine ⟨k1, fun w hw n => ?_⟩
  set q := (𝕋).period i
  have hq := P.pos
  have key : ∀ m, R^[q * m] (w / ar q R) = (ren q R)^[m] w / ar q R := fun m => by
    have h4 : (R^[q])^[m] (w / ar q R) = (ar q R)⁻¹ * (ren q R)^[m] (ar q R * (w / ar q R)) := by rw [← sc_ren k1, sc_iterate k1]
    rw [iterate_mul, h4, mul_div_cancel₀ _ k1, div_eq_inv_mul]
  have h5 : R^[n] (w / ar q R) = R^[n % q] ((ren q R)^[n / q] w / ar q R) := by rw [← key, ← iterate_add_apply, Nat.mod_add_div]
  rw [h5]
  exact stay_mono (le_max_right _ _) (k2 _ (k3 (kf_iter hw _)) _ ((Nat.mod_lt _ hq).le.trans P.per))

/-- **the class at the coarser level is `τ_i` of the class at the finer level**, one `ε` for all pairs -/
theorem near_dyn (b : ℕ) (B : ℝ) (hδ : 0 < δ) (hθ : θ < 1) {r : ℕ} (hr : 1 ≤ r) : ∃ ε > 0, ∀ (i : (𝕋).P) (s₀ s₁ : Co) (y₀ y₁ : M) (a : ℂ), Pr b B δ θ i s₀ s₁ y₀ y₁ a → ∀ R, Nr r ε s₀ R → Nrm R →
    Nr r ε s₁ (ren ((𝕋).period i) R) → Nrm (ren ((𝕋).period i) R) → ∀ x : M, Cls x (ren ((𝕋).period i) R) (Stay (G s₁) (src s₁) r) → Cls ((𝕋).τ i x) R (Stay (G s₀) (src s₀) r) := by
  obtain ⟨ε₀, e0, hne⟩ := near_nest b B hδ hθ hr
  by_contra! hcon
  choose i s₀ s₁ y₀ y₁ a H R hR hn hR' hn' x hx hno using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨φ, i', σ₀, σ₁, x₀, x₁, α, hφ, P, e, l1, l2, -, -, -⟩ := pr_lim hδ hθ H
  have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have H₀ : Sq B δ θ r (fun k => s₀ (φ k)) σ₀ x₀ (fun k => R (φ k)) := ⟨fun k => (H _).b₀, P.b₀, l1, P.c₀, ⟨_, hε, fun k => hR _⟩, fun k => hn _, hr⟩
  have H₁ : Sq B δ θ r (fun k => s₁ (φ k)) σ₁ x₁ (fun k => ren ((𝕋).period (i (φ k))) (R (φ k))) := ⟨fun k => (H _).b₁, P.b₁, l2, P.c₁, ⟨_, hε, fun k => hR' _⟩, fun k => hn' _, hr⟩
  obtain ⟨r₃, -, h1⟩ := H₀.ql hδ hθ le_rfl
  have h2 : ∀ᶠ k in atTop, ∃ z : M, Cls z (R (φ k)) (Stay (G (s₀ (φ k))) (src (s₀ (φ k))) r) := by
    filter_upwards [h1, hε.eventually (gt_mem_nhds e0)] with k ⟨U, V, a1, _, _, _, a5⟩ k2
    have h3 := (hne _ _ _ _ _ _ (H (φ k)) _ ((hR _).le le_rfl k2.le) ((hR' _).le le_rfl k2.le) (hn' _)).2 0 (hx _).1
    rw [zero_div] at h3
    obtain ⟨z, hz⟩ := Lg.exists_cls a1 (by rw [a5]; exact h3)
    exact ⟨z, hz.transfer a5.symm a1.isOpen Kf_subset fun _ _ => rfl⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  choose z hz using fun k => hN (k + N) (Nat.le_add_left _ _)
  have hsh := tendsto_add_atTop_nat N
  obtain ⟨k, hk⟩ := (copy_seq hδ hθ (H₀.sub hsh) (H₁.sub hsh) P (fun k => by rw [e]) hz fun k => hx _).exists
  refine hno (φ (k + N)) ?_
  rw [e, ← hk]; exact hz k

end MLC.Ar
