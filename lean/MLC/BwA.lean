module

public import MLC.QbD
public import MLC.MxTC
public import MLC.WdK
public import MLC.QbB
public import MLC.ArZM
public import MLC.MxH
public import MLC.ArY

@[expose] public section

/-! # Widths of bushes from quadratic-like restrictions

`notes-review/Unbounded-plan.md`; [DL, Theorem 7.1] for quadratic polynomials.
* **`ring_width`: if the bush of `0` is in `closure X`, and the disk `Y` contains no other point of the little sets of the level, then the width at the bush is at most `1 / mod (Y \ X)`.** Nothing is assumed about the type of the level;
* `flw`: at a satellite level the bush of `0` contains the petals `f^(j n_k)(Kn c n_(k+1))`; the levels before it may be of any type;
* `exists_wid`: the width exists at a level of any type;
* `stay_gr`: the points that stay long near a level have small potential;
* **`bounded_all`: the widths of all little bushes are bounded by a constant that depends on the bound `b` of the relative periods only**; `widLe_all`: with the existence of the widths. `Wd.Bounded` is the case in which all levels are satellite. -/

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Bw
open MLC.HC MLC.Ck MLC.CoverFacts
open MLC.Mx (ModGe jql_cont jql_bdd)
open MLC.Pt (Cont)
open MLC.PBw (Lit Bu Vg WidthAt)
open MLC.Funnel (S IsMod)

/-- the ring between a full continuum in `closure X` and the boundary of `Y` -/
lemma ring_ac {g : ℂ → ℂ} {X Y B : Set ℂ} {μ : ℝ} (J : JQL g X Y) (hM : ModGe X Y μ) (hμ : 0 < μ) (cB : Cont B) (hBX : B ⊆ closure X) : ∃ H Q, AC B (Y \ B) Q H ∧ μ ≤ H := by
  have hQ := J.ql
  have cX := (jql_cont J).1
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, hcX, hXY⟩ := id hQ
  obtain ⟨m, hm, hmod⟩ := hM
  have hG : Funnel.ModGE Y B μ := ((Funnel.modGE_of_isMod (HC.isOpen_unif h2) (jql_bdd J) hXY hcX cX.conn hmod).anti hBX).mono hm
  obtain ⟨H, Q, hH, F⟩ := Mx.fil_of ⟨φ, _, h2⟩ (jql_bdd J) (hBX.trans hXY) cB.cpt cB.conn cB.full cB.ntr hμ hG
  exact ⟨H, Q, F.ac, hH⟩

/-- **the ring bounds the width** -/
theorem ring_width {c : ℂ} {p : ℕ} {g : ℂ → ℂ} {X Y : Set ℂ} {μ w : ℝ} (J : JQL g X Y) (hM : ModGe X Y μ) (hμ : 0 < μ) (cB : Cont (Bu c p)) (hBX : Bu c p ⊆ closure X) (hY : Y ⊆ Vg c)
    (hL : ∀ z ∈ Y, z ∈ Lit c p → z ∈ Bu c p) (hw : WidthAt (Vg c) (Lit c p) (Bu c p) w) : w ≤ 1 / μ := by
  obtain ⟨H, Q, A, hH⟩ := ring_ac J hM hμ cB hBX
  obtain ⟨h, P, A', rfl⟩ := hw
  refine one_div_le_one_div_of_le hμ (hH.trans (Wd.collar_le A' (connectedComponentIn_subset _ _) A.h_pos A.diff (fun z hz => ?_) A.period A.low A.inj A.onto))
  obtain ⟨a1, a2⟩ := A.maps hz
  exact ⟨hY a1, fun h => a2 (hL _ a1 h)⟩

/-! ## 2. The bush of the critical point -/

open MLC.LitRen (SameOrb)
open MLC.Tun (Kn)
open MLC.Wd (Lvm)
open MLC.Ar (Tw Stay no_touch)
open MLC.FinOrb (Gr Gr_iter Gr_le)

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ} {c : ℂ} {L₀ : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- the common point of the petals of a satellite level has the period of the level before -/
lemma per (H : Lvm b c L₀ n t t' ρ y) (k : ℕ) (hs : SameOrb (t (k + 1)) (t' (k + 1))) : Function.minimalPeriod (f c) (y (k + 1)) = n k := by
  obtain ⟨y₂, K₂, L₂, -⟩ := Ar.pet H k
  rcases k with _ | k
  · rw [H.zero]
    exact L₂.per_one hs fun d a a' u h1 h2 P => H.next 0 d a a' u (by rw [H.zero]; exact h1) h2 P
  · obtain ⟨y₁, K₁, L₁, -⟩ := Ar.pet H k
    exact L₁.per_eq L₂ (H.mono (Nat.lt_succ_self _)) hs fun d a a' u h1 h2 P => H.next _ d a a' u h1 h2 P

lemma zero_lit (H : Lvm b c L₀ n t t' ρ y) (k : ℕ) : (0 : ℂ) ∈ Lit c (n (k + 1)) := by
  obtain ⟨y', K, L, T⟩ := Ar.pet H k
  exact H.mem_lit 0 (by simpa using T.zero)

/-- **the petals of a satellite level that lie in the bush of `0`** -/
theorem flw (H : Lvm b c L₀ n t t' ρ y) (k : ℕ) (hs : SameOrb (t (k + 1)) (t' (k + 1))) (j : ℕ) : (f c)^[j * n k] '' Kn c (n (k + 1)) ⊆ Bu c (n (k + 1)) := by
  obtain ⟨y', K, L, T⟩ := Ar.pet H k
  have hn := L.two
  set m := n (k + 1) with hm
  set v := (f c)^[m - 1] (y (k + 1)) with hv
  have hp : (f c)^[n k] (y (k + 1)) = y (k + 1) := by rw [← per H k hs]; exact Function.iterate_minimalPeriod
  have hvp : (f c)^[n k] v = v := by rw [hv, ← iterate_add_apply, add_comm, iterate_add_apply, hp]
  have hvj : ∀ j, (f c)^[j * n k] v = v := fun j => by
    induction j with
    | zero => rw [zero_mul, iterate_zero_apply]
    | succ j ih => rw [add_mul, one_mul, iterate_add_apply, hvp, ih]
  have hvK : v ∈ Kn c m := by rw [L.kn]; exact mem_image_of_mem _ L.I.ymem
  have hc : IsPreconnected (⋃ j, (f c)^[j * n k] '' Kn c m) :=
    isPreconnected_iUnion ⟨v, mem_iInter.2 fun j => ⟨v, hvK, hvj j⟩⟩ fun j => T.conn.isPreconnected.image _ (Pseudo.f_iter_diff c _).continuous.continuousOn
  exact (subset_iUnion (fun j => (f c)^[j * n k] '' Kn c m) j).trans (hc.subset_connectedComponentIn (mem_iUnion.2 ⟨0, by simpa using T.zero⟩)
    (iUnion_subset fun j z hz => H.mem_lit _ hz))

lemma orb_lit (H : Lvm b c L₀ n t t' ρ y) (k i : ℕ) : (f c)^[i] 0 ∈ Lit c (n (k + 1)) := H.lit_inv i (zero_lit H k)

/-- the bushes are full continua, at a level of any type -/
theorem comp_cont {x : M} (H : Lvm b x 0 n t t' ρ y) (k i : ℕ) : Cont (connectedComponentIn (Lit x (n (k + 1))) ((f (x : ℂ))^[i] 0)) := by
  obtain ⟨y', K, L, T⟩ := Ar.pet H k
  have hz := orb_lit H k i
  obtain ⟨h1, h2⟩ := Ar.lit_ful H k
  have hK : (f (x : ℂ))^[i] '' Kn (x : ℂ) (n (k + 1)) ⊆ connectedComponentIn (Lit x (n (k + 1))) ((f (x : ℂ))^[i] 0) :=
    (T.conn.isPreconnected.image _ (Pseudo.f_iter_diff (x : ℂ) _).continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ T.zero) fun z hz => H.mem_lit i hz
  refine ⟨h1.of_isClosed_subset (h1.isClosed.connectedComponentIn) (connectedComponentIn_subset _ _), isConnected_connectedComponentIn_iff.2 hz, Fl.comp_full h1 h2 _,
    (f (x : ℂ))^[i] ((f (x : ℂ))^[n (k + 1)] 0), hK (mem_image_of_mem _ ?_), (f (x : ℂ))^[i] 0, hK (mem_image_of_mem _ T.zero), ?_⟩
  · have := mem_image_of_mem (f (x : ℂ))^[n (k + 1)] T.zero; rwa [T.cyc] at this
  · rw [← iterate_add_apply, add_comm, iterate_add_apply]
    exact Ar.aper H i (H.pos (k + 1))

lemma bu_cont {x : M} (H : Lvm b x 0 n t t' ρ y) (k : ℕ) : Cont (Bu x (n (k + 1))) := comp_cont H k 0

/-- **the width exists**, at a level of any type -/
theorem exists_wid {x : M} (H : Lvm b x 0 n t t' ρ y) (k : ℕ) : ∃ w, WidthAt (Vg x) (Lit x (n (k + 1))) (Bu x (n (k + 1))) w := by
  have h0 := Btt.Gr_M H.mem
  set 𝒞 : Set (Set ℂ) := (fun i => connectedComponentIn (Lit x (n (k + 1))) ((f (x : ℂ))^[i] 0)) '' Iio (n (k + 1)) with h𝒞
  have : Finite 𝒞 := ((finite_Iio _).image _).to_subtype
  have hc : ∀ s : 𝒞, Cont (s : Set ℂ) := by rintro ⟨_, i, -, rfl⟩; exact comp_cont H k i
  have hsub : ∀ s : 𝒞, (s : Set ℂ) ⊆ Lit x (n (k + 1)) := by rintro ⟨_, i, -, rfl⟩; exact connectedComponentIn_subset _ _
  have hLV : Lit (x : ℂ) (n (k + 1)) ⊆ Vg x := fun z hz => by show Gr (x : ℂ) z < 1; rw [H.lit_gr hz]; exact one_pos
  have hu : ⋃ s : 𝒞, (s : Set ℂ) = Lit x (n (k + 1)) := by
    refine Subset.antisymm (iUnion_subset hsub) fun z hz => ?_
    simp only [Lit, mem_iUnion, exists_prop, Finset.mem_range] at hz
    obtain ⟨i, hi, hz⟩ := hz
    obtain ⟨y', K, L, T⟩ := Ar.pet H k
    exact mem_iUnion.2 ⟨⟨_, i, hi, rfl⟩, (T.conn.isPreconnected.image _ (Pseudo.f_iter_diff (x : ℂ) _).continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ T.zero) (fun z hz => H.mem_lit i hz) hz⟩
  have hd : ∀ s s' : 𝒞, s ≠ s' → Disjoint (s : Set ℂ) (s' : Set ℂ) := by
    rintro ⟨_, i, hi, rfl⟩ ⟨_, j, hj, rfl⟩ hij
    exact disjoint_left.2 fun z h1 h2 => hij (Subtype.ext ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm))
  have e : Vg (x : ℂ) = Delay.Om x 0 := Wd.om_zero.symm
  obtain ⟨h, P, A, -⟩ := Pw.exists_annular_family (V := Vg x) (e ▸ Delay.isOpen_Om _ _) (e ▸ ⟨⟨0, by rw [Wd.om_zero]; exact hLV (zero_lit H k)⟩, CoverFacts.Om_conn h0 0⟩) (e ▸ CoverFacts.Om_bdd _ _)
    (K := fun s : 𝒞 => (s : Set ℂ)) (fun s => (hc s).cpt) (fun s => (hc s).conn) (fun s => (hc s).full) (fun s => (hc s).ntr) hd (fun s => (hsub s).trans hLV) ⟨Bu x (n (k + 1)), 0, H.pos _, rfl⟩
  rw [hu] at A
  exact ⟨_, h, P, A, rfl⟩

/-! ## 3. The potential -/

/-- **the points that stay long near a level have small potential** -/
theorem stay_gr {B δ θ : ℝ} (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) {ε : ℝ} (hε : 0 < ε) : ∃ r₀ : ℕ, ∀ (x : M) (l : ℕ → (𝕋).P) (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d →
    ∀ L z, z ∈ Stay (G (S L)) (src (S L)) r₀ → Gr x (z / A ((𝕋).lvlPeriod l (L + 1)) x) < ε := by
  obtain ⟨c, hc, hlow⟩ := Ar.g0_low (B := B) b hδ hθ
  set R : ℝ := max 1 (3 * B / c) with hR
  set Q : ℝ := Real.log R + Real.log 4 with hQ
  obtain ⟨r₀, hr₀⟩ := pow_unbounded_of_one_lt (Q / ε) one_lt_two
  refine ⟨r₀, fun x l S d T L z hz => ?_⟩
  set p := (𝕋).lvlPeriod l (L + 1) with hp
  have hs := T.lv.box L
  have hcl := T.lv.cls L
  have hA : A p x ≠ 0 := T.ne L
  have hp1 : 1 ≤ p := by obtain ⟨t, t', ρ, y, H⟩ := T.lvm; exact H.pos _
  have hit : ∀ k ≤ r₀, (f (x : ℂ))^[p * k] (z / A p x) = (G (S L))^[k] z / A p x := fun k hk => by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := T.lv.eq L (hz k (by omega))
      rw [mul_add, mul_one, add_comm, iterate_add_apply, ih (by omega), iterate_succ_apply', e]
      show _ = HC.Ret p x _ / A p x
      rw [Ret_apply, mul_div_cancel_left₀ _ hA]
  have hx2 : ‖(x : ℂ)‖ ≤ 2 := Btt.M_bdd x.2
  have hB : 0 ≤ B := (norm_nonneg _).trans (Ar.src_bdd hθ hs (hcl.1 0))
  have hAl : c / 3 ≤ ‖A p x‖ := by
    have a1 := hlow _ _ hs ⟨_, T.lv.itin L, fun k => T.bd _⟩ hcl
    have a2 : G (S L) 0 / A p x ∈ Kn (x : ℂ) p := (T.kn L _).1 (Ar.kf_iter hcl.1 1)
    obtain ⟨t, t', ρ, y, H⟩ := T.lvm
    have a3 : ‖G (S L) 0 / A p x‖ ≤ 3 := by
      have h0 : Gr (x : ℂ) (G (S L) 0 / A p x) = 0 := H.lit_gr (k := L) (H.mem_lit (k := L) 0 (by simpa using a2))
      exact TnE.fj_bd x.2 (MLC.Str.FJ_eq (x : ℂ) ▸ h0)
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hA)] at a3
    linarith
  have hb : ‖(f (x : ℂ))^[p * r₀] (z / A p x)‖ ≤ 3 * B / c := by
    rw [hit r₀ le_rfl, norm_div]
    have b2 : ‖(G (S L))^[r₀] z‖ ≤ B := Ar.src_bdd hθ hs (hz r₀ le_rfl)
    rw [div_le_div_iff₀ (by linarith) hc]
    nlinarith
  have hG2 : Gr x ((f (x : ℂ))^[p * r₀] (z / A p x)) ≤ Q :=
    (Gr_le (x : ℂ) _).trans (add_le_add (Real.log_le_log (by positivity) (max_le_max le_rfl hb)) (Real.log_le_log (by positivity) (by linarith)))
  rw [Gr_iter] at hG2
  have hlt : Q < 2 ^ (p * r₀) * ε := by
    rw [div_lt_iff₀ hε] at hr₀
    exact hr₀.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left _ hp1)) hε.le)
  have h2p : (0 : ℝ) < 2 ^ (p * r₀) := by positivity
  exact lt_of_mul_lt_mul_left (hG2.trans_lt hlt) h2p.le

/-! ## 4. All bounded types -/

/-- **the disks**: near each level a quadratic-like restriction, with one modulus, whose range contains no other little sets of the deeper levels -/
theorem disks (b : ℕ) {B δ θ : ℝ} (hδ : 0 < δ) (hθ : θ < 1) : ∃ μ > 0, ∀ (x : M) (l : ℕ → (𝕋).P) (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d → ∀ L, ∃ g X Y, JQL g X Y ∧ ModGe X Y μ ∧ Y ⊆ Vg x ∧
    Kn (x : ℂ) ((𝕋).lvlPeriod l (L + 1)) ⊆ X ∧ ∀ K m z, L + 2 ≤ K → z ∈ Y → z ∈ (f (x : ℂ))^[m] '' Kn x ((𝕋).lvlPeriod l K) → z ∈ Kn (x : ℂ) ((𝕋).lvlPeriod l (L + 1)) := by
  obtain ⟨n₁, h1⟩ := Ar.unbranched (B := B) b hδ hθ
  obtain ⟨r₀, h2⟩ := stay_gr (B := B) b hδ hθ one_pos
  obtain ⟨ε, hε, r₃, μ, hμ, H⟩ := Ar.near_rs (B := B) hδ hθ (max n₁ r₀)
  refine ⟨μ, hμ, fun x l S d T L => ?_⟩
  have hs := T.lv.box L
  have hcl := T.lv.cls L
  have hA : A ((𝕋).lvlPeriod l (L + 1)) x ≠ 0 := T.ne L
  have hQ := ql_G hθ hs
  obtain ⟨U, V, -, hU, -, hV, X, Y, J, hK, hM, hY⟩ := H _ hs _ hcl (G (S L))
    ⟨hQ.diff.mono fun z hz => hz 0 (Nat.zero_le _), fun z _ => by rw [sub_self, norm_zero]; exact hε.le⟩ (nrm_G hδ hs)
  have hst : ∀ z ∈ pre (A ((𝕋).lvlPeriod l (L + 1)) x) Y, A ((𝕋).lvlPeriod l (L + 1)) x * z ∈ Stay (G (S L)) (src (S L)) (max n₁ r₀) := fun z hz => hV (hY hz)
  have hdiv : ∀ z : ℂ, A ((𝕋).lvlPeriod l (L + 1)) x * z / A ((𝕋).lvlPeriod l (L + 1)) x = z := fun z => mul_div_cancel_left₀ _ hA
  refine ⟨_, _, _, Ar.jql_sc hA J, Ar.modGe_pre hA hM, fun z hz => ?_, fun z hz => ?_, fun K m z hK hz hm => ?_⟩
  · have := h2 x l S d T L _ fun k hk => hst z hz k (hk.trans (le_max_right _ _))
    rwa [hdiv] at this
  · have : z ∈ Kf (sc (A ((𝕋).lvlPeriod l (L + 1)) x) (G (S L))) (pre (A ((𝕋).lvlPeriod l (L + 1)) x) X) := by
      rw [Kf_sc hA, hK]
      have h3 := (T.kn L (A ((𝕋).lvlPeriod l (L + 1)) x * z)).2 (by rwa [hdiv])
      exact fun n => hU (Ar.kf_stay r₃ (Ar.kf_iter h3 n))
    exact Kf_subset this
  · have := h1 x l S d T L K _ m hK (fun k hk => hst z hz k (hk.trans (le_max_left _ _))) (by rwa [hdiv])
    rw [T.kn L, hdiv] at this
    exact this

/-- **[DL, Theorem 7.1] for quadratic polynomials of every bounded type**: the widths of the little bushes of all levels are bounded by a constant that depends on `b` only. The levels may be satellite or primitive, in any order. -/
theorem bounded_all (b : ℕ) : ∃ K₁ : ℝ, ∀ c : M, TuningData.FeigType (renPeriods c) b → ∀ p ∈ renPeriods c, ∀ w, WidthAt (Vg c) (Lit c p) (Bu c p) w → w ≤ K₁ := by
  obtain ⟨B, δ, θ, hδ, hθ, hex⟩ := Ar.exists_lv b
  obtain ⟨μ, hμ, hD⟩ := disks (B := B) b hδ hθ
  obtain ⟨W₀, h0⟩ := Mx.prim_width
  obtain ⟨W₁, h1⟩ := Mx.wid_run b
  refine ⟨max (max W₀ W₁) (1 / μ), fun x hF p hp w hw => ?_⟩
  obtain ⟨l, hl⟩ := (Wr.infRen_of (c := x) Ck.out.ren (Ck.infinite_of hF)).exists_itin
  obtain ⟨t, t', ρ, y, H, -⟩ := Wd.lvm_of hl hF
  have hb : ∀ k, (𝕋).period (l k) ≤ b := fun k => by
    have h1 := H.le k
    rw [(𝕋).lvlPeriod_succ, mul_comm] at h1
    exact Nat.le_of_mul_le_mul_right h1 (H.pos k)
  rw [H.per] at hp
  obtain ⟨k, rfl⟩ := hp
  rcases k with _ | k
  · exact (h1 0 x _ t t' ρ y H 0 le_rfl w hw).trans ((le_max_right _ _).trans (le_max_left _ _))
  by_cases hs : SameOrb (t (k + 2)) (t' (k + 2))
  swap
  · obtain ⟨y', K, X⟩ := Rg.exists_lv (H.po (k + 1)) (H.co (k + 1)).1 (H.co (k + 1)).2 (H.land (k + 1)).1
    exact (h0 (H.po (k + 1)) hs (H.co (k + 1)).1 H.mem (Mx.blk_prim (H.po (k + 1)) (H.co (k + 1)).1 (H.co (k + 1)).2 hs X) w hw).trans ((le_max_left _ _).trans (le_max_left _ _))
  -- a satellite level that is not the first one
  obtain ⟨S, d, T⟩ := hex x l hl hb
  obtain ⟨g, X, Y, J, hM, hY, hKX, hL⟩ := hD x l S d T k
  have hXY := J.ql.subset
  set n := (𝕋).lvlPeriod l
  have hin : ∀ z ∈ Y, z ∈ Lit x (n (k + 2)) → z ∈ Kn (x : ℂ) (n (k + 1)) := fun z hz h => by
    simp only [Lit, mem_iUnion, exists_prop] at h
    obtain ⟨m, -, hm⟩ := h
    exact hL (k + 2) m z le_rfl hz hm
  obtain ⟨y₁, K₁, L₁, T₁⟩ := Ar.pet H k
  -- the bush is in the little set of the level before
  have hBK : Bu x (n (k + 2)) ⊆ Kn (x : ℂ) (n (k + 1)) := fun z hz => by
    have hYo : IsOpen Y := HC.isOpen_unif J.ql.1.choose_spec.choose_spec.2.1
    have hKY : Kn (x : ℂ) (n (k + 1)) ⊆ Y := (hKX.trans subset_closure).trans J.ql.2.2
    have h2 : Bu x (n (k + 2)) ⊆ Y := by
      refine ((isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn) Y (Kn (x : ℂ) (n (k + 1)))ᶜ hYo T₁.cpt.isClosed.isOpen_compl (fun u _ => ?_) ?_).resolve_right fun h => ?_
      · by_cases hu : u ∈ Kn (x : ℂ) (n (k + 1))
        exacts [.inl (hKY hu), .inr hu]
      · exact eq_empty_of_forall_notMem fun u hu => hu.2.2 (hin u hu.2.1 (connectedComponentIn_subset _ _ hu.1))
      · exact h (mem_connectedComponentIn (zero_lit H (k + 1))) T₁.zero
    exact hin z (h2 hz) (connectedComponentIn_subset _ _ hz)
  refine (ring_width J hM hμ (bu_cont H (k + 1)) ((hBK.trans hKX).trans subset_closure) hY (fun z hz h => ?_) hw).trans (le_max_right _ _)
  have h3 := hin z hz h
  simp only [Lit, mem_iUnion, exists_prop] at h
  obtain ⟨m, hm, hzm⟩ := h
  have hdvd : m % n (k + 1) = 0 := by
    by_contra hne
    have h4 : z ∈ (f (x : ℂ))^[m] '' Kn x (n (k + 1)) := by
      obtain ⟨y₂, K₂, L₂, -⟩ := Ar.pet H (k + 1)
      rw [← Ar.lit_mod T₁]
      exact Rg.petal_sub L₁ T₁ L₂ (H.mono (Nat.lt_succ_self _)) m hzm
    exact no_touch H k (i := 0) (j := m) (by rw [Nat.zero_mod]; exact fun h => hne h.symm) (by simpa using h3) h4 m hzm
  obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hdvd
  rw [mul_comm] at hzm
  exact flw H (k + 1) hs j hzm

/-- **the widths exist and are bounded**: `PBw.WidLe` with one constant for all parameters whose relative periods are at most `b` -/
theorem widLe_all (b : ℕ) : ∃ K₁ : ℝ, ∀ c : M, TuningData.FeigType (renPeriods c) b → PBw.WidLe c K₁ := by
  obtain ⟨K₁, h⟩ := bounded_all b
  refine ⟨K₁, fun x hF p hp => ?_⟩
  obtain ⟨l, hl⟩ := (Wr.infRen_of (c := x) Ck.out.ren (Ck.infinite_of hF)).exists_itin
  obtain ⟨t, t', ρ, y, H, -⟩ := Wd.lvm_of hl hF
  have hp' := hp
  rw [H.per] at hp'
  obtain ⟨k, rfl⟩ := hp'
  obtain ⟨w, hw⟩ := exists_wid H k
  exact ⟨w, h x hF _ hp w hw, hw⟩

end MLC.Bw
