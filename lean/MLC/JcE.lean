module

public import MLC.JcD
public import MLC.ArZG
public import MLC.ArZJ
public import MLC.ArZH
public import MLC.ArZC
public import MLC.ArZW

@[expose] public section

/-! # The Julia set is locally connected at parameters of bounded type

`notes-review/Julia-lc-plan.md`, section 2, (U).
* `chart_unif`: the filled sets of all maps of a box lie in one fixed smaller disk of a chart of `Stay … n`;
* `levels_of`: the levels of a parameter of bounded type satisfy `Levels`;
* **`julia_lc`: the filled Julia set of an infinitely renormalizable parameter of bounded type is locally connected**, and it is the Julia set (`julia_eq`);
* `julia_locallyConnected`: the same for the Julia set, in the words of Mathlib except for the hypothesis. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Jc
open MLC.HC MLC.LitRen MLC.Ar
open MLC.Prim (fill)

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ} {B δ θ : ℝ}

/-- a compact subset of the image of a chart is in the image of a smaller disk -/
lemma chart_cpt {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1)) {C : Set ℂ} (hC : IsCompact C) (h : C ⊆ ψ '' ball 0 1) : ∃ r, 0 < r ∧ r < 1 ∧ C ⊆ ψ '' ball 0 r := by
  have hs : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 2) ≤ 1 := fun k => sub_le_self _ (by positivity)
  obtain ⟨k, hk⟩ := hC.elim_directed_cover (fun k : ℕ => ψ '' ball 0 (1 - 1 / ((k : ℝ) + 2))) (fun k => Pt.inj_open (hd.mono (ball_subset_ball (hs k))) (hi.mono (ball_subset_ball (hs k))) isOpen_ball)
    (fun z hz => by
      obtain ⟨u, hu, rfl⟩ := h hz
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball_zero_iff.1 hu))
      have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by gcongr; norm_num
      exact mem_iUnion.2 ⟨k, u, mem_ball_zero_iff.2 (by linarith), rfl⟩)
    (directed_of_isDirected_le fun a b hab => image_mono (ball_subset_ball (by gcongr)))
  have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith [k.cast_nonneg (α := ℝ)]
  exact ⟨_, by linarith, sub_lt_self _ (by positivity), hk⟩

/-- **one radius for all maps of a box** -/
theorem chart_unif (hδ : 0 < δ) (hθ : θ < 1) (n : ℕ) : ∃ r < 1, ∀ s ∈ Box B δ θ, ∀ y : M, Cls y (G s) (src s) →
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ InjOn ψ (ball 0 1) ∧ ψ '' ball 0 1 ⊆ Stay (G s) (src s) n ∧ Kf (G s) (src s) ⊆ ψ '' closedBall 0 r := by
  by_contra! hcon
  have hr : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 1) < 1 := fun k => sub_lt_self _ (by positivity)
  choose S hS y hy hbad using fun k : ℕ => hcon _ (hr k)
  obtain ⟨s, hs, φ, hφ, hl⟩ := (box_compact hδ hθ).tendsto_subseq hS
  have hS' : ∀ k, (S ∘ φ) k ∈ Box B δ θ := fun k => hS _
  have h0 : (0 : ℂ) ∈ Kf (G s) (src s) := kf_lim hδ hθ hS' hs hl tendsto_const_nhds (.of_forall fun k => (hy (φ k)).1)
  have hq := ql_G hθ hs
  have hq1 := stay_ql hq h0 n
  have hq2 := stay_ql hq h0 (n + 1)
  obtain ⟨ψ, -, hψ, -, -⟩ := hq1.1
  -- the limit
  obtain ⟨r₁, r0, r1, h1⟩ := chart_cpt hψ.diff hψ.inj hq2.2.1 (by rw [hψ.image]; exact hq2.2.2)
  obtain ⟨r₂, r12, r21⟩ := exists_between r1
  have hr2 : 0 < r₂ := r0.trans r12
  have hO : IsOpen (ψ '' ball 0 r₁) := Pt.inj_open (hψ.diff.mono (ball_subset_ball r1.le)) (hψ.inj.mono (ball_subset_ball r1.le)) isOpen_ball
  obtain ⟨m, hm⟩ := stay_sub hδ hθ hS' hs hl hO ((kf_stay (n + 1 + 1)).trans (subset_closure.trans h1))
  have hC : IsCompact (ψ '' closedBall 0 r₂) := (isCompact_closedBall _ _).image_of_continuousOn (hψ.diff.continuousOn.mono (closedBall_subset_ball r21))
  have hev : ∀ᶠ k in atTop, ∀ z ∈ ψ '' closedBall 0 r₂, z ∈ Stay (G ((S ∘ φ) k)) (src ((S ∘ φ) k)) n := by
    refine tube hC (P := fun k z => z ∈ Stay (G ((S ∘ φ) k)) (src ((S ∘ φ) k)) n) fun z hz => ?_
    have hz' : z ∈ Stay (G s) (src s) n := stay_mono (Nat.le_succ n) (hψ.image ▸ image_mono (closedBall_subset_ball r21) hz)
    exact stay_joint hδ hS' hs hl n hz'
  have hrat : r₁ / r₂ < 1 := (div_lt_one hr2).2 r12
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (sub_pos.2 hrat)
  obtain ⟨k, k1, k2, k3⟩ := (hm.and (hev.and (eventually_ge_atTop k₀))).exists
  have hmaps : MapsTo (fun u : ℂ => (r₂ : ℂ) * u) (ball 0 1) (ball 0 r₂) := fun u hu => by
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr2.le]
    exact mul_lt_of_lt_one_right hr2 hu
  have hb := ball_subset_ball (x := (0 : ℂ)) r21.le
  refine hbad (φ k) (fun u => ψ (r₂ * u)) (hψ.diff.comp (by fun_prop) (hmaps.mono_right hb)) (fun u hu v hv h => ?_) ?_ ?_
  · exact mul_left_cancel₀ (by exact_mod_cast hr2.ne') (hψ.inj (hb (hmaps hu)) (hb (hmaps hv)) h)
  · rintro _ ⟨u, hu, rfl⟩
    exact k2 _ (mem_image_of_mem _ (ball_subset_closedBall (hmaps hu)))
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := k1 (kf_stay m hz)
    refine ⟨u / r₂, ?_, by show ψ (r₂ * (u / r₂)) = ψ u; rw [mul_div_cancel₀ _ (by exact_mod_cast hr2.ne' : (r₂ : ℂ) ≠ 0)]⟩
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr2.le]
    have h2 : ‖u‖ / r₂ ≤ r₁ / r₂ := by gcongr; exact (mem_ball_zero_iff.1 hu).le
    have h3 : k₀ ≤ φ k := k3.trans (hφ.id_le k)
    have h4 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) := by gcongr
    linarith

section
variable {x : M} {l : ℕ → (𝕋).P} {S : ℕ → HC.Co} {d : ℕ → M}

/-- the levels of a parameter of bounded type -/
theorem levels_of (hδ : 0 < δ) (hθ : θ < 1) (T : Tw b B δ θ x l S d) : ∃ (φ : ℕ → ℂ → ℂ) (R r : ℝ), Levels (x : ℂ) (fun L => Tun.Kn x ((𝕋).lvlPeriod l (L + 1))) (fun L => (𝕋).lvlPeriod l (L + 1)) φ R r := by
  obtain ⟨n₁, hn₁⟩ := unbranched (B := B) b hδ hθ
  have unb := hn₁ x l S d T
  obtain ⟨r, hr, hch⟩ := chart_unif (B := B) hδ hθ n₁
  choose ψ p1 p2 p3 p4 using fun L => hch (S L) (T.lv.box L) (d L) (T.lv.cls L)
  obtain ⟨t, t', ρ, y, H⟩ := T.lvm
  set p : ℕ → ℕ := fun L => (𝕋).lvlPeriod l (L + 1)
  set K : ℕ → Set ℂ := fun L => Tun.Kn (x : ℂ) (p L)
  set a : ℕ → ℂ := fun L => A (p L) x
  have ha : ∀ L, a L ≠ 0 := T.ne
  have htop : Tendsto (fun L => ‖a L‖) atTop atTop := scale_top hδ hθ T
  have hpos : ∀ L, 0 < p L := fun L => H.pos (L + 1)
  have pet' : ∀ L, ∃ (v : ℂ) (Q : Set ℂ), Rg.Pet (x : ℂ) (p L) v Q := fun L => by
    obtain ⟨-, Q, -, h⟩ := pet H L; exact ⟨_, Q, h⟩
  have hB : ∀ L, ∀ z ∈ src (S L), ‖z‖ ≤ B := fun L z hz => src_bdd hθ (T.lv.box L) hz
  have mem_iff : ∀ L z, z ∈ K L ↔ z * a L ∈ Kf (G (S L)) (src (S L)) := fun L z => by
    rw [T.kn L, mul_div_cancel_right₀ _ (ha L)]
  -- the scaling factors stay away from zero
  obtain ⟨q, hq, hqa⟩ : ∃ q > 0, ∀ L, q ≤ ‖a L‖ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htop.eventually_ge_atTop 1)
    obtain ⟨j, -, hj⟩ := (Finset.range (N + 1)).exists_min_image (fun L => ‖a L‖) ⟨0, by simp⟩
    refine ⟨min 1 ‖a j‖, lt_min one_pos (norm_pos_iff.2 (ha j)), fun L => ?_⟩
    rcases le_total N L with h | h
    · exact (min_le_left _ _).trans (hN L h)
    · exact (min_le_right _ _).trans (hj L (by simp; omega))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0 ((T.lv.cls 0).1 0))
  -- the orbit of `0`
  have hzero : ∀ L, (0 : ℂ) ∈ K L := fun L => by obtain ⟨v, Q, h⟩ := pet' L; exact h.zero
  have hcyc : ∀ L m, (f (x : ℂ))^[m % p L] '' K L = (f (x : ℂ))^[m] '' K L := fun L m => T.modk L m
  have hsub : ∀ L, Pc (x : ℂ) ⊆ ⋃ i ∈ Finset.range (p L), (f (x : ℂ))^[i] '' K L := fun L => by
    refine closure_minimal ?_ ((Finset.range (p L)).finite_toSet.isClosed_biUnion fun i _ => ?_)
    · rintro _ ⟨m, rfl⟩
      refine mem_iUnion₂.2 ⟨m % p L, Finset.mem_range.2 (Nat.mod_lt _ (hpos L)), ?_⟩
      rw [hcyc]; exact mem_image_of_mem _ (hzero L)
    · obtain ⟨v, Q, h⟩ := pet' L; exact (h.cpt_i i).isClosed
  -- what is near a level and in the closure of the orbit of `0` is in the little set
  have hnear : ∀ L, ∀ z ∈ Pc (x : ℂ), z * a L ∈ Stay (G (S L)) (src (S L)) n₁ → z ∈ K L := fun L z hz h => by
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 (hsub (L + 1) hz)
    refine (mem_iff L z).2 (unb L (L + 2) _ i le_rfl h ?_)
    rw [mul_div_cancel_right₀ _ (ha L)]; exact hi
  have hG : ∀ L z, z * a L ∈ src (S L) → G (S L) (z * a L) = (f (x : ℂ))^[p L] z * a L := fun L z hz => by
    rw [T.lv.eq L hz, Ret_apply, mul_div_cancel_right₀ _ (ha L), mul_comm]
  refine ⟨fun L u => ψ L u / a L, B / q, r, ?_⟩
  have hψb : ∀ L, ∀ z ∈ ball (0 : ℂ) 1, ψ L z ∈ Stay (G (S L)) (src (S L)) n₁ := fun L z hz => p3 L (mem_image_of_mem _ hz)
  exact {
    mem := x.2
    int := Pc.no_interior (itin_frontier T.it) (Pc.deep_of_itin (Tn.sys Tn.dht) Tn.dht T.it)
    lt := hr
    pos := hpos
    cpt := fun L => by obtain ⟨v, Q, h⟩ := pet' L; exact h.cpt
    conn := fun L => by obtain ⟨v, Q, h⟩ := pet' L; exact h.conn.isPreconnected
    anti := fun i j h => T.anti (Nat.succ_le_succ h)
    zero := hzero
    neg := fun L z hz => by obtain ⟨v, Q, h⟩ := pet' L; exact h.neg hz
    img := fun L => by obtain ⟨v, Q, h⟩ := pet' L; exact h.cyc
    point := fun z hz => by
      by_contra hne
      have h1 : Tendsto (fun L => ‖z‖ * ‖a L‖) atTop atTop := htop.const_mul_atTop (norm_pos_iff.2 hne)
      obtain ⟨L, hL⟩ := (h1.eventually_gt_atTop B).exists
      have := hB L _ ((mem_iff L z).1 (hz L) 0)
      rw [iterate_zero, id, norm_mul] at this
      linarith
    diff := fun L => (p1 L).div_const _
    inj := fun L u hu v hv h => p2 L hu hv ((div_left_inj₀ (ha L)).1 h)
    bd := fun L z hz => by
      rw [norm_div]
      exact div_le_div₀ hB0 (hB L _ (hψb L z hz 0 (Nat.zero_le _))) hq (hqa L)
    sub := fun L z hz => by
      obtain ⟨u, hu, e⟩ := p4 L ((mem_iff L z).1 hz)
      exact ⟨u, hu, by show ψ L u / a L = z; rw [e, mul_div_cancel_right₀ _ (ha L)]⟩
    unb := fun L m hm => by
      obtain ⟨u, hu, e⟩ := hm
      have e' : (f (x : ℂ))^[m] 0 * a L = ψ L u := by rw [← e]; exact div_mul_cancel₀ _ (ha L)
      have h1 : (f (x : ℂ))^[m] 0 ∈ K L := hnear L _ (subset_closure ⟨m, rfl⟩) (e' ▸ hψb L u hu)
      by_contra hcon
      refine no_touch H L (i := 0) (j := m) (z := (f (x : ℂ))^[m] 0) ?_ ⟨_, h1, rfl⟩ (mem_image_of_mem _ (hzero L)) m (mem_image_of_mem _ (hzero (L + 1)))
      rw [Nat.zero_mod]
      exact fun h => hcon (Nat.dvd_of_mod_eq_zero h.symm)
    cut := fun L z hz hzK w hw => cut_lvl H L (hz (L + 2)) hzK w hw
    land := fun z hz L => by
      obtain ⟨i, hi, v, hv, e⟩ := mem_iUnion₂.1 (hsub L hz)
      have hi' := Finset.mem_range.1 hi
      refine ⟨p L - i, ?_⟩
      rw [← e, ← iterate_add_apply, Nat.sub_add_cancel hi'.le]
      obtain ⟨v', Q, h⟩ := pet' L
      show _ ∈ Tun.Kn (x : ℂ) (p L)
      rw [← h.cyc]; exact mem_image_of_mem _ hv
    trap := fun L => by
      have hql := ql_G hθ (T.lv.box L)
      have h0 := (T.lv.cls L).1
      have hm : Continuous fun z : ℂ => z * a L := by fun_prop
      refine ⟨(· * a L) ⁻¹' Stay (G (S L)) (src (S L)) (n₁ + 2), (· * a L) ⁻¹' (closure (Stay (G (S L)) (src (S L)) (n₁ + 1)))ᶜ, (stay_dom hql h0 _).1.preimage hm, isClosed_closure.isOpen_compl.preimage hm, fun z hz => ?_, fun z hz => ?_, fun z hz h => ?_, fun z hz => ?_⟩
      · by_cases h : z * a L ∈ closure (Stay (G (S L)) (src (S L)) (n₁ + 1))
        · exact .inl (kf_stay _ ((mem_iff L z).1 (hnear L z hz ((stay_ql hql h0 n₁).2.2 h))))
        · exact .inr h
      · exact kf_stay _ ((mem_iff L z).1 hz)
      · refine h (subset_closure ?_)
        have hz' : z * a L ∈ Stay (G (S L)) (src (S L)) (n₁ + 1 + 1) := hz
        rw [stay_succ] at hz'
        show (f (x : ℂ))^[p L] z * a L ∈ _
        rw [← hG L z (hz 0 (Nat.zero_le _))]
        exact hz'.2
      · rw [mem_iff]
        have key : ∀ m, (G (S L))^[m] (z * a L) = ((f (x : ℂ))^[p L])^[m] z * a L := fun m => by
          induction m with
          | zero => rfl
          | succ m ih => rw [iterate_succ_apply', ih, hG L _ (hz m 0 (Nat.zero_le _)), iterate_succ_apply']
        intro m
        rw [key]; exact hz m 0 (Nat.zero_le _) }

end

/-- **[DL] The filled Julia set of an infinitely renormalizable quadratic polynomial of bounded type is locally connected.** -/
theorem julia_lc {c : ℂ} (hc : c ∈ M) {b : ℕ} (hF : TuningData.FeigType (renPeriods c) b) : LocallyConnectedSpace (fill c) := by
  obtain ⟨l, hl, hb⟩ := feig_itin hc ((Ck.feig_iff c b).1 hF)
  obtain ⟨B, δ, θ, hδ, hθ, h⟩ := exists_lv b
  obtain ⟨S, d, T⟩ := h ⟨c, hc⟩ l hl hb
  obtain ⟨φ, R, r, H⟩ := levels_of hδ hθ T
  exact H.lc

/-- the filled Julia set is its own boundary, so it is the Julia set -/
theorem julia_eq {c : ℂ} (hc : c ∈ M) {b : ℕ} (hF : TuningData.FeigType (renPeriods c) b) : frontier (fill c) = fill c := by
  obtain ⟨l, hl, -⟩ := feig_itin hc ((Ck.feig_iff c b).1 hF)
  rw [(Tn.fill_compact hc).isClosed.frontier_eq, Pc.no_interior (itin_frontier hl) (Pc.deep_of_itin (Tn.sys Tn.dht) Tn.dht hl), sdiff_empty]

/-- the Julia set as a subset of the plane, in the words of Mathlib except for `renPeriods` -/
theorem julia_locallyConnected {c : ℂ} (hc : c ∈ M) {b : ℕ} (hF : TuningData.FeigType (renPeriods c) b) :
    LocallyConnectedSpace (frontier {z : ℂ | Bornology.IsBounded (range fun n : ℕ => (fun w => w ^ 2 + c)^[n] z)}) := by
  have h := julia_lc hc hF
  rw [← julia_eq hc hF] at h
  exact h

end MLC.Jc
