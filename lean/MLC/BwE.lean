module

public import MLC.BwD

@[expose] public section

/-! # Widths of the little bushes of quadratic-like maps

**[DL, Theorem 7.1] for quadratic-like maps of bounded type, with beau bounds**: `beau_wid`.
* `LitQ g U p`, `BuQ g U p`: the little sets of period `p` of `g : U → V` and the bush of `0`, as `PBw.Lit` and `PBw.Bu` for polynomials; `lit_push`, `bu_push`: a conjugacy maps them to those of the polynomial;
* `ring_wid`: the ring of a disk bounds the width in any larger domain;
* `beau_wid`: for each `b` there is `K`, and for each `μ` a level `n₁`, such that the widths at the bushes of the levels `n ≥ n₁` exist and are at most `K`, for all maps of modulus `≥ μ` with periods `≤ b`. The levels may be satellite or primitive, in any order;
* `ren_wid`: the same for the renormalizations `g^(p_k)`, `k ≥ n₁`, as maps in their own domains; the constant and the number `n₂` of levels depend on `b` only. -/

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.Bw
open MLC.HC MLC.Ck MLC.CoverFacts
open MLC.Mx (ModGe)
open MLC.Pt (Cont)
open MLC.Tun (Kn)
open MLC.PBw (Lit Bu WidthAt)
open MLC.LitRen (SameOrb)
open MLC.Ar (lp lp_pos no_touch)
open MLC.Ly (Gl)
open MLC.Wd (Lvm)

local notation "𝕋" => Tn.TT Tn.dht

/-- the little sets of period `p` of the map `g` on `U` -/
def LitQ (g : ℂ → ℂ) (U : Set ℂ) (p : ℕ) : Set ℂ := ⋃ i ∈ Finset.range p, g^[i] '' Kg g U p
/-- the bush that contains `0` -/
def BuQ (g : ℂ → ℂ) (U : Set ℂ) (p : ℕ) : Set ℂ := connectedComponentIn (LitQ g U p) 0

/-- **the ring bounds the width** in any domain that contains the disk -/
theorem ring_wid {Ω 𝒦 B X Y : Set ℂ} {g : ℂ → ℂ} {μ w : ℝ} (J : JQL g X Y) (hM : ModGe X Y μ) (hμ : 0 < μ) (cB : Cont B) (hB𝒦 : B ⊆ 𝒦) (hBX : B ⊆ closure X) (hY : Y ⊆ Ω)
    (hL : ∀ z ∈ Y, z ∈ 𝒦 → z ∈ B) (hw : WidthAt Ω 𝒦 B w) : w ≤ 1 / μ := by
  obtain ⟨H, Q, A, hH⟩ := ring_ac J hM hμ cB hBX
  obtain ⟨h, P, A', rfl⟩ := hw
  refine one_div_le_one_div_of_le hμ (hH.trans (Wd.collar_le A' hB𝒦 A.h_pos A.diff (fun z hz => ?_) A.period A.low A.inj A.onto))
  obtain ⟨a1, a2⟩ := A.maps hz
  exact ⟨hY a1, fun h => a2 (hL _ a1 h)⟩

lemma symm_img (h : ℂ ≃ₜ ℂ) (A : Set ℂ) : h.symm '' (h '' A) = A := by
  rw [image_image]; simp only [h.symm_apply_apply, image_id']

lemma cont_img {A : Set ℂ} (h : ℂ ≃ₜ ℂ) (cA : Cont A) : Cont (h '' A) :=
  ⟨cA.cpt.image h.continuous, cA.conn.image _ h.continuous.continuousOn, by rw [← h.image_compl]; exact cA.full.image _ h.continuous.continuousOn, cA.ntr.image h.injective⟩

/-- the component of `0` is in a closed set `K`, if `K` has a neighborhood without other points of the set -/
lemma comp_sub {L K Y : Set ℂ} (hY : IsOpen Y) (hK : IsClosed K) (hKY : K ⊆ Y) (h0 : (0 : ℂ) ∈ K) (h : ∀ z ∈ Y, z ∈ L → z ∈ K) : connectedComponentIn L 0 ⊆ K := fun z hz => by
  have h0L : (0 : ℂ) ∈ L := by
    by_contra hne
    rw [connectedComponentIn_eq_empty hne] at hz; exact hz
  have h2 : connectedComponentIn L 0 ⊆ Y := by
    refine ((isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn) Y Kᶜ hY hK.isOpen_compl (fun u _ => ?_) ?_).resolve_right fun h1 => h1 (mem_connectedComponentIn h0L) h0
    · by_cases hu : u ∈ K
      exacts [.inl (hKY hu), .inr hu]
    · exact eq_empty_of_forall_notMem fun u hu => hu.2.2 (h u hu.2.1 (connectedComponentIn_subset _ _ hu.1))
  exact h z (h2 hz) (connectedComponentIn_subset _ _ hz)

section
variable {g : ℂ → ℂ} {U O : Set ℂ} {x : M} {p : ℕ} {H : ℂ ≃ₜ ℂ}

lemma lit_push (L : Gl g U x H O) (hK : Kg g U p ⊆ Kf g U) (hH : H '' Kg g U p = Kn x p) : H '' LitQ g U p = Lit x p := by
  simp only [LitQ, Lit, image_iUnion]
  exact iUnion₂_congr fun i _ => by rw [gl_img L hK, hH]

lemma bu_push (L : Gl g U x H O) (hK : Kg g U p ⊆ Kf g U) (hH : H '' Kg g U p = Kn x p) (h0 : (0 : ℂ) ∈ LitQ g U p) : H '' BuQ g U p = Bu x p := by
  rw [BuQ, H.image_connectedComponentIn h0, lit_push L hK hH, L.zero, Bu]
end

/-- at a satellite level, the little sets in the little set of the level before are in the bush of `0` -/
lemma lit_bu {b : ℕ} {x : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (H : Lvm b x 0 n t t' ρ y) (k : ℕ) (hs : SameOrb (t (k + 2)) (t' (k + 2))) {z : ℂ} (h1 : z ∈ Kn x (n (k + 1))) (h2 : z ∈ Lit x (n (k + 2))) : z ∈ Bu x (n (k + 2)) := by
  obtain ⟨y₁, K₁, L₁, T₁⟩ := Ar.pet H k
  simp only [Lit, mem_iUnion, exists_prop] at h2
  obtain ⟨m, -, hzm⟩ := h2
  have hdvd : m % n (k + 1) = 0 := by
    by_contra hne
    have h4 : z ∈ (f x)^[m] '' Kn x (n (k + 1)) := by
      obtain ⟨y₂, K₂, L₂, -⟩ := Ar.pet H (k + 1)
      rw [← Ar.lit_mod T₁]
      exact Rg.petal_sub L₁ T₁ L₂ (H.mono (Nat.lt_succ_self _)) m hzm
    exact no_touch H k (i := 0) (j := m) (by rw [Nat.zero_mod]; exact fun h => hne h.symm) (by simpa using h1) h4 m hzm
  obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hdvd
  rw [mul_comm] at hzm
  exact flw H (k + 1) hs j hzm

/-- **the width exists** in every bounded domain that contains the filled set -/
theorem exists_widQ {b : ℕ} {g : ℂ → ℂ} {U O Ω : Set ℂ} {x : M} {H : ℂ ≃ₜ ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (Hv : Lvm b x 0 n t t' ρ y) (k : ℕ) (L : Gl g U x H O)
    (hK : Kg g U (n (k + 1)) ⊆ Kf g U) (hH : H '' Kg g U (n (k + 1)) = Kn x (n (k + 1))) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hΩb : Bornology.IsBounded Ω) (hU : Kf g U ⊆ Ω) :
    ∃ w, WidthAt Ω (LitQ g U (n (k + 1))) (BuQ g U (n (k + 1))) w := by
  set p := n (k + 1) with hp
  have hHL := lit_push L hK hH
  have hLH : LitQ g U p = H.symm '' Lit x p := by rw [← hHL, symm_img]
  have h00 : (0 : ℂ) ∈ LitQ g U p := by rw [hLH]; exact ⟨0, zero_lit Hv k, H.symm_apply_eq.2 L.zero.symm⟩
  have hLU : LitQ g U p ⊆ Ω := fun z hz => by
    simp only [LitQ, mem_iUnion, exists_prop] at hz
    obtain ⟨i, -, v, hv, rfl⟩ := hz
    exact hU (Ar.kf_iter (hK hv) i)
  have hBH : BuQ g U p = H.symm '' Bu x p := by rw [← bu_push L hK hH h00, symm_img]
  set 𝒞 : Set (Set ℂ) := (fun i => H.symm '' connectedComponentIn (Lit x p) ((f (x : ℂ))^[i] 0)) '' Iio p with h𝒞
  have : Finite 𝒞 := ((finite_Iio _).image _).to_subtype
  have hc : ∀ s : 𝒞, Cont (s : Set ℂ) := by rintro ⟨_, i, -, rfl⟩; exact cont_img _ (comp_cont Hv k i)
  have hsub : ∀ s : 𝒞, (s : Set ℂ) ⊆ LitQ g U p := by rintro ⟨_, i, -, rfl⟩; rw [hLH]; exact image_mono (connectedComponentIn_subset _ _)
  have hu : ⋃ s : 𝒞, (s : Set ℂ) = LitQ g U p := by
    refine Subset.antisymm (iUnion_subset hsub) fun z hz => ?_
    rw [hLH] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    simp only [Lit, mem_iUnion, exists_prop, Finset.mem_range] at hv
    obtain ⟨i, hi, hv⟩ := hv
    obtain ⟨y', K, L', T⟩ := Ar.pet Hv k
    exact mem_iUnion.2 ⟨⟨_, i, hi, rfl⟩, mem_image_of_mem _ ((T.conn.isPreconnected.image _ (Pseudo.f_iter_diff (x : ℂ) _).continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ T.zero) (fun z hz => Hv.mem_lit i hz) hv)⟩
  have hd : ∀ s s' : 𝒞, s ≠ s' → Disjoint (s : Set ℂ) (s' : Set ℂ) := by
    rintro ⟨_, i, hi, rfl⟩ ⟨_, j, hj, rfl⟩ hij
    refine (disjoint_image_iff H.symm.injective).2 (disjoint_left.2 fun z h1 h2 => hij (Subtype.ext ?_))
    exact congrArg (fun A => H.symm '' A) ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)
  obtain ⟨h, P, A, -⟩ := Pw.exists_annular_family (V := Ω) hΩ ⟨⟨0, hLU h00⟩, hΩc⟩ hΩb
    (K := fun s : 𝒞 => (s : Set ℂ)) (fun s => (hc s).cpt) (fun s => (hc s).conn) (fun s => (hc s).full) (fun s => (hc s).ntr) hd (fun s => (hsub s).trans hLU) ⟨H.symm '' Bu x p, 0, Hv.pos _, rfl⟩
  rw [hu] at A
  rw [hBH]
  exact ⟨_, h, P, A, rfl⟩

/-- **[DL, Theorem 7.1] for quadratic-like maps, with beau bounds.** For each `b` there is a constant `K`, and for each `μ > 0` a level `n₁`, such that for every quadratic-like map `g : U → V` with modulus at least `μ`, in the class of a parameter `x` that is infinitely renormalizable with periods at most `b`,
and every level `n ≥ n₁`, the width at the bush of `0` of the level `n` is at most `K`, in any domain `Ω ⊇ U`; if `Ω` is open, connected and bounded, the width exists. -/
theorem beau_wid (b : ℕ) : ∃ K : ℝ, ∀ μ > 0, ∃ n₁ : ℕ, ∀ (g : ℂ → ℂ) (U V : Set ℂ), QL g U V → ModGe U V μ → ∀ (x : M) (l : ℕ → (𝕋).P), Cls x g U → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) →
    ∀ n ≥ n₁, ∀ Ω, U ⊆ Ω → (∀ w, WidthAt Ω (LitQ g U (lp l n)) (BuQ g U (lp l n)) w → w ≤ K) ∧
      (IsOpen Ω → IsPreconnected Ω → Bornology.IsBounded Ω → ∃ w, WidthAt Ω (LitQ g U (lp l n)) (BuQ g U (lp l n)) w) := by
  obtain ⟨ν, hν, hB⟩ := beau_gd b
  refine ⟨1 / ν, fun μ hμ => ?_⟩
  obtain ⟨n₁, hn₁⟩ := hB μ hμ
  refine ⟨n₁ + 1, fun g U V hQ hM x l hx hl hb n hn Ω hΩ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, t', ρ, y, Hv, hsat, -⟩ := Mx.lvm_run hl hb
  obtain ⟨H, O, L⟩ := exists_gl hQ hx
  obtain ⟨X, Y, D⟩ := hn₁ g U V hQ hM x l hx hl hb (n + 1) (by omega)
  have hE := D.eq hQ hx
  have hK : Kg g U (lp l (n + 1)) ⊆ Kf g U := by rw [hE]; exact kf_sub (lp_pos _ _) D.orb
  have hH : H '' Kg g U (lp l (n + 1)) = Kn x (lp l (n + 1)) := by rw [hE]; exact kg_push hQ hx.1 L (lp_pos _ _) D.jql.ql D.orb D.zero D.conn
  refine ⟨fun w hw => ?_, fun h1 h2 h3 => exists_widQ Hv (n + 1) L hK hH h1 h2 h3 ((Kf_subset).trans hΩ)⟩
  have h0K : (0 : ℂ) ∈ Kg g U (lp l (n + 1)) := by rw [hE]; exact D.zero
  have h0L : (0 : ℂ) ∈ LitQ g U (lp l (n + 1)) := mem_iUnion₂.2 ⟨0, Finset.mem_range.2 (lp_pos _ _), 0, h0K, rfl⟩
  have hBp := bu_push L hK hH h0L
  have hBH : BuQ g U (lp l (n + 1)) = H.symm '' Bu x (lp l (n + 1)) := by rw [← hBp, symm_img]
  have cB : Cont (BuQ g U (lp l (n + 1))) := by rw [hBH]; exact cont_img _ (bu_cont Hv (n + 1))
  have hLm : ∀ z ∈ LitQ g U (lp l (n + 1)), ∃ m, z ∈ g^[m] '' Kg g U (lp l (n + 1)) := fun z hz => by
    simp only [LitQ, mem_iUnion, exists_prop] at hz
    obtain ⟨m, -, hm⟩ := hz; exact ⟨m, hm⟩
  -- the bush is in the filled set of a disk without other little sets of the level
  have fin : ∀ {q : ℕ} {X Y : Set ℂ}, JQL g^[q] X Y → ModGe X Y ν → 0 ∈ Kf g^[q] X → Y ⊆ U → (∀ z ∈ Y, z ∈ LitQ g U (lp l (n + 1)) → z ∈ Kf g^[q] X) → (∀ z ∈ Kf g^[q] X, z ∈ LitQ g U (lp l (n + 1)) → z ∈ BuQ g U (lp l (n + 1))) → w ≤ 1 / ν :=
    fun {q X Y} J hMd h0 hYU hin hback => by
      have hYo : IsOpen Y := HC.isOpen_unif J.ql.1.choose_spec.choose_spec.2.1
      have h1 : BuQ g U (lp l (n + 1)) ⊆ Kf g^[q] X := comp_sub hYo J.ql.isCompact_Kf.isClosed (Kf_subset.trans J.ql.subset) h0 hin
      exact ring_wid J hMd hν cB (connectedComponentIn_subset _ _) ((h1.trans Kf_subset).trans subset_closure) (hYU.trans hΩ) (fun z hz hz' => hback z (hin z hz hz') hz') hw
  by_cases hs : (𝕋).satellite (l (n + 1))
  · -- a satellite level: the disk of the level before
    obtain ⟨X', Y', D'⟩ := hn₁ g U V hQ hM x l hx hl hb n (by omega)
    refine fin D'.jql D'.mod D'.zero D'.sub (fun z hz hz' => ?_) fun z hz hz' => ?_
    · obtain ⟨m, hm⟩ := hLm z hz'
      exact D'.off (n + 1) m z (Nat.lt_succ_self _) hz hm
    · rw [← kg_eq hQ hx (lp_pos l n) D'.jql.ql D'.orb D'.zero D'.conn] at hz
      have h1 : H z ∈ Kn (x : ℂ) (lp l n) := by
        rw [← kg_push hQ hx.1 L (lp_pos _ _) D'.jql.ql D'.orb D'.zero D'.conn, ← D'.eq hQ hx]; exact mem_image_of_mem H hz
      have h2 : H z ∈ Lit x (lp l (n + 1)) := by rw [← lit_push L hK hH]; exact mem_image_of_mem H hz'
      have h3 : H z ∈ Bu x (lp l (n + 1)) := lit_bu Hv n ((hsat (n + 1)).2 hs) h1 h2
      rw [← hBp] at h3
      exact H.injective.mem_set_image.1 h3
  · -- a primitive level: its own disk
    refine fin D.jql D.mod D.zero D.sub (fun z hz hz' => ?_) fun z hz _ => ?_
    · obtain ⟨m, hm⟩ := hLm z hz'
      exact D.own hs m z hz hm
    · refine D.conn.isPreconnected.subset_connectedComponentIn D.zero (fun v hv => ?_) hz
      rw [← hE] at hv
      exact mem_iUnion₂.2 ⟨0, Finset.mem_range.2 (lp_pos _ _), v, hv, rfl⟩

/-- **the renormalizations as maps in their own domains**: from a level `n₁(μ)` on, every renormalization of `g` has a restriction `X → Y` whose bushes of the levels `n ≥ n₂` have width at most `K`; `K` and `n₂` depend on `b` only -/
theorem ren_wid (b : ℕ) : ∃ (K ν : ℝ) (n₂ : ℕ), 0 < ν ∧ ∀ μ > 0, ∃ n₁ : ℕ, ∀ (g : ℂ → ℂ) (U V : Set ℂ), QL g U V → ModGe U V μ → ∀ (x : M) (l : ℕ → (𝕋).P), Cls x g U → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) →
    ∀ k ≥ n₁, ∃ X Y, JQL g^[lp l k] X Y ∧ ModGe X Y ν ∧ (∀ z ∈ Y, ∀ i < lp l k, g^[i] z ∈ U) ∧ ∀ n ≥ n₂, ∀ Ω, X ⊆ Ω →
      (∀ w, WidthAt Ω (LitQ g^[lp l k] X (lp (fun j => l (k + 1 + j)) n)) (BuQ g^[lp l k] X (lp (fun j => l (k + 1 + j)) n)) w → w ≤ K) ∧
      (IsOpen Ω → IsPreconnected Ω → Bornology.IsBounded Ω → ∃ w, WidthAt Ω (LitQ g^[lp l k] X (lp (fun j => l (k + 1 + j)) n)) (BuQ g^[lp l k] X (lp (fun j => l (k + 1 + j)) n)) w) := by
  obtain ⟨ν, hν, hB⟩ := Ar.beau b
  obtain ⟨K, hK⟩ := beau_wid b
  obtain ⟨n₂, hn₂⟩ := hK ν hν
  refine ⟨K, ν, n₂, hν, fun μ hμ => ?_⟩
  obtain ⟨n₁, hn₁⟩ := hB μ hμ
  refine ⟨n₁, fun g U V hQ hM x l hx hl hb k hk => ?_⟩
  obtain ⟨X, Y, d, J, h1, h2, h3, h4⟩ := hn₁ g U V hQ hM x l hx hl hb k hk
  obtain ⟨d', hd1, hd2⟩ := Wr.shift (k + 1) hl
  obtain rfl : d' = d := (𝕋).comp_injective _ (hd1.trans h4.symm)
  exact ⟨X, Y, J, h1, h2, fun n hn Ω hΩ => hn₂ _ X Y J.ql h1 d' _ h3 hd2 (fun j => hb _) n hn Ω hΩ⟩

end MLC.Bw
