module

public import MLC.MxA
public import MLC.MxH

@[expose] public section

/-! # Theorem A for primitive levels

`prim_ql`: at every primitive level of every parameter there is a quadratic-like restriction between Jordan disks with an absolute modulus ([Jas26a]). **`thmAPrim`: [DL, Theorem A] for all-primitive type**, without a hypothesis.
* `isMod_of`: a separating cylinder of modulus `μ` in a ring bounds its modulus from below (`Surf.Canon.vert`, length and area, for one rectangle);
* `jql_mod`: a quadratic-like map can be restricted to Jordan disks with half the modulus. -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Mx
open MLC.HC MLC.LitRen MLC.Ck MLC.Funnel

/-- the leaves of the ring leave every compact set -/
lemma escapes {Y K : Set ℂ} {m : ℝ} {P : ℂ → ℂ} (A : CoverFacts.AC K (Y \ K) P m) (hi : ∀ z ∈ S m, ∀ w ∈ S m, P z = P w → ∃ n : ℤ, w = z + n) {C : Set ℂ} (hCY : C ⊆ Y) (hC : IsCompact C) :
    ∃ s < m, ∀ z ∈ S m, P z ∈ C → z.im ≤ s := by
  have hm := A.h_pos
  refine hC.induction_on (p := fun T => ∃ s < m, ∀ z ∈ S m, P z ∈ T → z.im ≤ s) ⟨0, hm, fun z _ h => h.elim⟩ (fun T T' h ⟨s, h1, h2⟩ => ⟨s, h1, fun z hz hT => h2 z hz (h hT)⟩) (fun T T' ⟨s, h1, h2⟩ ⟨s', h3, h4⟩ => ?_) fun c hc => ?_
  · exact ⟨max s s', max_lt h1 h3, fun z hz hT => hT.elim (fun h => (h2 z hz h).trans (le_max_left _ _)) fun h => (h4 z hz h).trans (le_max_right _ _)⟩
  by_cases hcK : c ∈ K
  · obtain ⟨O, o1, o2, o3⟩ := A.onto (m / 2) (by linarith)
    refine ⟨O, mem_nhdsWithin_of_mem_nhds (o1.mem_nhds (o2 hcK)), m / 2, by linarith, fun z hz hO => ?_⟩
    obtain ⟨w, w1, w2, w3⟩ := o3 _ hO (A.maps hz).2
    obtain ⟨n, hn⟩ := hi w w1 z hz w3
    rw [hn, add_im, intCast_im, add_zero]; exact w2.le
  · obtain ⟨w, hw, rfl⟩ := A.surj c ⟨hCY hc, hcK⟩
    have hO : IsOpen (P '' {z | 0 < z.im ∧ z.im < (w.im + m) / 2}) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      have hzS : z ∈ S m := ⟨hz.1, by have := hz.2; have := hw.2; linarith⟩
      have h1 : HasStrictDerivAt P (deriv P z) z := (A.diff.analyticAt ((isOpen_S m).mem_nhds hzS)).hasStrictDerivAt
      rw [← h1.map_nhds_eq (A.deriv_ne z hzS)]
      exact image_mem_map (((isOpen_Ioo (a := (0 : ℝ)) (b := (w.im + m) / 2)).preimage continuous_im).mem_nhds hz)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds ⟨w, ⟨hw.1, by have := hw.2; linarith⟩, rfl⟩), (w.im + m) / 2, by have := hw.2; linarith, ?_⟩
    rintro z hz ⟨x, ⟨x1, x2⟩, x3⟩
    obtain ⟨n, hn⟩ := hi x ⟨x1, by have := hw.2; linarith⟩ z hz x3
    rw [hn, add_im, intCast_im, add_zero]; exact x2.le

/-- a separating cylinder of modulus `μ` in the ring `Y ∖ K` gives `mod ≥ μ`, with the uniformization of the ring -/
theorem fil_of {Y K : Set ℂ} (hY : ∃ ψ a, Unif ψ Y a) (hb : Bornology.IsBounded Y) (hKY : K ⊆ Y) (hK : IsCompact K) (hKc : IsConnected K) (hKf : IsPreconnected Kᶜ) (hKn : K.Nontrivial) {μ : ℝ} (hμ : 0 < μ)
    (h : ModGE Y K μ) : ∃ m P, μ ≤ m ∧ Fl.Filled Y K K m P Y K id P := by
  have hYo : IsOpen Y := PlanarPairs.isOpen_of_unif hY
  obtain ⟨ψ, a, hψ⟩ := id hY
  have hYc : IsConnected Y := ⟨hKc.nonempty.mono hKY, hψ.image ▸ ((convex_ball (0 : ℂ) 1).isPreconnected.image ψ hψ.diff.continuousOn)⟩
  obtain ⟨m, P, F⟩ := Fl.filled_self hYo hYc hb (MLC.Pt.hull_of_unif hψ hb) hKY hK hKc hKf hKn
  have hm := F.ac.h_pos
  refine ⟨m, P, ?_, F⟩
  -- one rectangle: the ring, cut open along a leaf
  have hsc : ∀ z ∈ Surf.Bx (1 / m), ((m : ℝ) : ℂ) * z ∈ S m := fun z hz => by
    have h1 : 0 < z.im := hz.2.1
    have h2 : z.im < 1 := hz.2.2
    change 0 < (((m : ℝ) : ℂ) * z).im ∧ (((m : ℝ) : ℂ) * z).im < m
    rw [im_ofReal_mul]; constructor <;> nlinarith
  have him : ∀ x t : ℝ, (((m : ℝ) : ℂ) * (x + t * I)).im = m * t := fun x t => by simp
  have hq : DifferentiableOn ℂ (fun z => P (((m : ℝ) : ℂ) * z)) (Surf.Bx (1 / m)) := F.ac.diff.comp (by fun_prop) hsc
  have hinj : InjOn (fun z => P (((m : ℝ) : ℂ) * z)) (Surf.Bx (1 / m)) := fun z hz w hw e => by
    obtain ⟨n, hn⟩ := F.e_inj _ (hsc z hz) _ (hsc w hw) e
    have h1 := congrArg Complex.re hn
    rw [add_re, intCast_re, re_ofReal_mul, re_ofReal_mul] at h1
    have hz1 : 0 < z.re ∧ z.re < 1 / m := hz.1
    have hw1 : 0 < w.re ∧ w.re < 1 / m := hw.1
    have a1 : m * z.re < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hm).1 hz1.2
    have a2 : m * w.re < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hm).1 hw1.2
    have a3 : 0 < m * z.re := mul_pos hm hz1.1
    have a4 : 0 < m * w.re := mul_pos hm hw1.1
    have b1 : (n : ℝ) < 1 := by linarith
    have b2 : (-1 : ℝ) < n := by linarith
    have b3 : n = 0 := by
      have c1 : n < 1 := by exact_mod_cast b1
      have c2 : -1 < n := by exact_mod_cast b2
      omega
    rw [b3, Int.cast_zero, add_zero] at hn
    exact (mul_left_cancel₀ (by exact_mod_cast hm.ne') hn).symm
  let D : Surf.Canon Y (fun _ : ZMod 1 => K) (fun _ => 1 / m) 0 :=
    { m := 0, n := 1, XH := fun _ => 0, XV := fun _ => 1 / m, qh := fun _ z => z, qv := fun _ z => P (((m : ℝ) : ℂ) * z)
      rh := ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
      rv := ⟨fun _ => by positivity, fun _ => hq, fun _ => hinj, fun _ z hz => by rw [iUnion_const]; exact F.ac.maps (hsc z hz), fun a b h => absurd (Subsingleton.elim a b) h⟩
      hv := fun a => a.elim0, hs := fun _ => 0, ht := fun _ => 0, vs := fun _ => 0
      h_start := fun a => a.elim0, h_end := fun a => a.elim0
      v_start := fun _ x hx O hO hKO => by
        obtain ⟨ε, hε, h1⟩ := F.ac.low O hO hKO
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (ε / m) by positivity)] with t ht
        have h2 := ht.2.trans_le (min_le_right _ _)
        refine h1 _ (hsc _ ⟨by simpa using hx, by simpa using ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩) ?_
        rw [him, mul_comm]; exact (lt_div_iff₀ hm).1 h2
      v_end := fun _ x hx C hCY hC => by
        obtain ⟨s, h1, h2⟩ := escapes F.ac F.e_inj hCY hC
        filter_upwards [Ioo_mem_nhdsLT (show max 0 (s / m) < 1 from max_lt one_pos ((div_lt_one hm).2 h1))] with t ht hc
        have h3 := h2 _ (hsc _ ⟨by simpa using hx, by simpa using ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩⟩) hc
        rw [him] at h3
        have h4 := (le_max_right _ _).trans_lt ht.1
        rw [div_lt_iff₀ hm] at h4
        linarith
      card := by norm_num, inc := fun i => by simp [Subsingleton.elim (0 : ZMod 1) i], err := by
        simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty, zero_add]
        rw [Finset.filter_true_of_mem fun a _ => Subsingleton.elim _ _]; simp }
  have h1 := D.vert hY hμ (by rw [iUnion_const]; exact h)
  have h2 : 1 / m ≤ 1 / μ := by simpa [D] using h1
  exact (one_div_le_one_div hm hμ).1 h2

/-- the ring of a filled disk has the modulus `m` -/
lemma _root_.MLC.Fl.Filled.isMod {Y K : Set ℂ} {m : ℝ} {P : ℂ → ℂ} (F : Fl.Filled Y K K m P Y K id P) : IsMod (Y \ K) m :=
  ⟨F.ac.h_pos, P, ⟨F.ac.diff, F.ac.period, F.e_inj, F.ac.maps⟩, F.e_img⟩

/-- a separating cylinder of modulus `μ` in the ring `Y ∖ K` gives `mod ≥ μ` -/
theorem isMod_of {Y K : Set ℂ} (hY : ∃ ψ a, Unif ψ Y a) (hb : Bornology.IsBounded Y) (hKY : K ⊆ Y) (hK : IsCompact K) (hKc : IsConnected K) (hKf : IsPreconnected Kᶜ) (hKn : K.Nontrivial) {μ : ℝ} (hμ : 0 < μ)
    (h : ModGE Y K μ) : ∃ m, μ ≤ m ∧ IsMod (Y \ K) m := by
  obtain ⟨m, P, h1, F⟩ := fil_of hY hb hKY hK hKc hKf hKn hμ h
  exact ⟨m, h1, F.isMod⟩

/-- as `QLAt`, with the range of the restriction in `V` -/
def QLIn (c : ℂ) (p : ℕ) (μ : ℝ) (V : Set ℂ) : Prop :=
  ∃ X Y, JQL (f c)^[p] X Y ∧ (0 : ℂ) ∈ Kf (f c)^[p] X ∧ IsConnected (Kf (f c)^[p] X) ∧ ModGe X Y μ ∧ Y ⊆ V

lemma QLIn.at {c : ℂ} {p : ℕ} {μ : ℝ} {V : Set ℂ} (h : QLIn c p μ V) : QLAt c p μ := by
  obtain ⟨X, Y, h1, h2, h3, h4, -⟩ := h
  exact ⟨X, Y, h1, h2, h3, h4⟩

lemma QLAt.in {c : ℂ} {p : ℕ} {μ : ℝ} (h : QLAt c p μ) : QLIn c p μ univ := by
  obtain ⟨X, Y, h1, h2, h3, h4⟩ := h
  exact ⟨X, Y, h1, h2, h3, h4, subset_univ _⟩

lemma QLIn.mono {c : ℂ} {p : ℕ} {μ μ' : ℝ} {V V' : Set ℂ} (h : QLIn c p μ V) (hμ : μ' ≤ μ) (hV : V ⊆ V') : QLIn c p μ' V' := by
  obtain ⟨X, Y, h1, h2, h3, h4, h5⟩ := h
  exact ⟨X, Y, h1, h2, h3, h4.mono hμ, h5.trans hV⟩

/-- the closure of the smaller Jordan disk is a full continuum -/
lemma jql_cont {g : ℂ → ℂ} {X Y : Set ℂ} (h : JQL g X Y) : MLC.Pt.Cont (closure X) ∧ ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧ E '' closedBall 0 1 = closure X := by
  obtain ⟨ψ, φ, r, r0, r1, a1, a2, -, -, -, -, rfl, -, hc, -⟩ := h
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball r1
  have sk : MapsTo (fun t : ℂ => (r : ℂ) * t) (closedBall 0 1) (closedBall 0 r) := fun t ht => by
    rw [mem_closedBall_zero_iff] at ht ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg r0.le]; nlinarith
  have e : (fun t : ℂ => (r : ℂ) * t) '' closedBall 0 1 = closedBall 0 r := by
    have := smul_unitClosedBall_of_nonneg (E := ℂ) r0.le
    simpa [← image_smul] using this
  have eX : (fun t : ℂ => ψ (r * t)) '' closedBall 0 1 = closure (ψ '' ball 0 r) := by
    rw [← image_image ψ (fun t : ℂ => (r : ℂ) * t), e]
    refine Subset.antisymm ?_ (closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall _ _).image_of_continuousOn (a1.continuousOn.mono hsub)).isClosed)
    rw [← closure_ball (0 : ℂ) r0.ne']
    exact (a1.continuousOn.mono (by rwa [closure_ball (0 : ℂ) r0.ne'])).image_closure
  have c1 : ContinuousOn (fun t : ℂ => ψ (r * t)) (closedBall 0 1) := (a1.continuousOn.mono hsub).comp (by fun_prop) sk
  have i1 : InjOn (fun t : ℂ => ψ (r * t)) (closedBall 0 1) := fun x hx y hy exy => mul_left_cancel₀ (by exact_mod_cast r0.ne' : (r : ℂ) ≠ 0) (a2 (hsub (sk hx)) (hsub (sk hy)) exy)
  refine ⟨⟨hc, ?_, ?_, ?_⟩, _, c1, i1, eX⟩
  · rw [← eX]; exact ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩).image _ c1
  · rw [← eX]; exact ParamFacts.disk_compl c1 i1
  · rw [← eX]
    refine ⟨_, mem_image_of_mem _ (show (0 : ℂ) ∈ closedBall 0 1 by simp), _, mem_image_of_mem _ (show (1 : ℂ) ∈ closedBall 0 1 by simp), fun h => ?_⟩
    exact zero_ne_one (i1 (by simp) (by simp) h)

/-- **shrinking a quadratic-like map to Jordan disks keeps half of the modulus** -/
theorem jql_mod {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) (hb : Bornology.IsBounded V) {μ : ℝ} (hμ : 0 < μ) (hm : ModGE V (closure U) μ) :
    ∃ X Y, JQL g X Y ∧ Kf g X = Kf g U ∧ ModGe X Y (μ / 2) ∧ Y ⊆ V := by
  obtain ⟨E, hE, hsep⟩ := hm
  have hz := h.zero_mem
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, h4, h5⟩ := h
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h2.exists_inv
  have hEc := hE.diff.continuousOn
  -- the middle half of the cylinder, modulo the period
  set R : Set ℂ := E '' (Icc (0 : ℝ) 1 ×ℂ Icc (μ / 4) (3 * μ / 4)) with hR
  have hRS : (Icc (0 : ℝ) 1 ×ℂ Icc (μ / 4) (3 * μ / 4)) ⊆ S μ := fun z hz => by
    have h6 : μ / 4 ≤ z.im ∧ z.im ≤ 3 * μ / 4 := hz.2
    exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
  have hRc : IsCompact R := (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (hEc.mono hRS)
  have hRV : R ⊆ V := by rintro _ ⟨z, hz, rfl⟩; exact (hE.maps (hRS hz)).1
  have hper : ∀ z ∈ S μ, ∀ n : ℤ, E (z + n) = E z := fun z hz n => by
    rw [per_int (f := E) (c := 0) (fun z hz => by rw [hE.period z hz, add_zero]) hz, mul_zero, add_zero]
  have hmid : ∀ z : ℂ, μ / 4 ≤ z.im → z.im ≤ 3 * μ / 4 → E z ∈ R := fun z a1 a2 => by
    have hzS : z ∈ S μ := ⟨by linarith, by linarith⟩
    refine ⟨z + ((-⌊z.re⌋ : ℤ) : ℂ), ⟨?_, ?_⟩, hper z hzS _⟩
    · have b1 := Int.floor_le z.re
      have b2 := Int.lt_floor_add_one z.re
      have e : (z + ((-⌊z.re⌋ : ℤ) : ℂ)).re = z.re - ⌊z.re⌋ := by rw [add_re, intCast_re, Int.cast_neg]; ring
      rw [mem_preimage, e]; constructor <;> linarith
    · simp only [mem_preimage, add_im, intCast_im, add_zero, mem_Icc]; exact ⟨a1, a2⟩
  -- a smaller disk that contains `closure U` and the middle half
  obtain ⟨s, hs0, hs1, s₀, k0, k1, hk⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < s ∧ closure U ∪ R ⊆ φ '' closedBall 0 s₀ := by
    have hc : ContinuousOn (fun z => ‖χ z‖) (closure U ∪ R) := (hχ.continuousOn.mono (union_subset h5 hRV)).norm
    obtain ⟨z₀, hz₀, hmax⟩ := (h4.union hRc).exists_isMaxOn ⟨0, .inl (subset_closure hz)⟩ hc
    have h6 : ‖χ z₀‖ < 1 := mem_ball_zero_iff.1 (hm (union_subset h5 hRV hz₀))
    refine ⟨(‖χ z₀‖ + 3) / 4, by positivity, by linarith, (‖χ z₀‖ + 1) / 2, by positivity, by linarith, fun z hz' => ⟨χ z, mem_closedBall_zero_iff.2 ?_, hr z (union_subset h5 hRV hz')⟩⟩
    have : ‖χ z‖ ≤ ‖χ z₀‖ := hmax hz'
    linarith
  have hs : closure U ∪ R ⊆ φ '' ball 0 s := hk.trans (image_mono (closedBall_subset_ball k1))
  have r0 : 0 < √s := Real.sqrt_pos.2 hs0
  have r1 : √s < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hs1
  have r2 : √s ^ 2 = s := Real.sq_sqrt hs0.le
  have hsub : ψ '' ball 0 √s ⊆ U := by rw [← h1.image]; exact image_mono (ball_subset_ball r1.le)
  have hcl : closure (ψ '' ball 0 √s) ⊆ closure U := closure_mono hsub
  have hXc : IsCompact (closure (ψ '' ball 0 √s)) := h4.of_isClosed_subset isClosed_closure hcl
  have hYV : φ '' ball 0 s ⊆ V := by rw [← h2.image]; exact image_mono (ball_subset_ball hs1.le)
  have hs2 : closure U ⊆ φ '' ball 0 s := subset_union_left.trans hs
  refine ⟨ψ '' ball 0 √s, φ '' ball 0 (√s ^ 2), ⟨ψ, φ, √s, r0, r1, h1.diff, h1.inj, h2.diff, h2.inj, h1.zero, h3, rfl, rfl, hXc, by rw [r2]; exact hcl.trans hs2⟩, ?_, ?_, by rw [r2]; exact hYV⟩
  · refine Subset.antisymm (fun z hz n => hsub (hz n)) fun z hz n => ?_
    obtain ⟨t, ht, e⟩ : g^[n] z ∈ ψ '' ball 0 1 := by rw [h1.image]; exact hz n
    have h7 : g (g^[n] z) ∈ φ '' ball 0 s := by have := hz (n + 1); rw [Function.iterate_succ_apply'] at this; exact hs2 (subset_closure this)
    obtain ⟨u, hu, e'⟩ := h7
    rw [← e, h3 t ht] at e'
    have h8 := h2.inj (ball_subset_ball hs1.le hu) (sq_mem_ball ht) e'
    refine ⟨t, mem_ball_zero_iff.2 ?_, e⟩
    rw [h8, mem_ball_zero_iff, norm_pow] at hu
    exact Real.lt_sqrt_of_sq_lt hu
  · rw [r2]
    -- `closure X` is a closed disk
    have hbc : closedBall (0 : ℂ) √s ⊆ ball 0 1 := closedBall_subset_ball r1
    have hXe : closure (ψ '' ball 0 √s) = ψ '' closedBall 0 √s := by
      refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall _ _).image_of_continuousOn (h1.diff.continuousOn.mono hbc)).isClosed) ?_
      rw [← closure_ball (0 : ℂ) r0.ne']
      exact ((h1.diff.continuousOn.mono (by rw [closure_ball (0 : ℂ) r0.ne']; exact hbc))).image_closure
    have sc : MapsTo (fun t : ℂ => (√s : ℂ) * t) (closedBall 0 1) (closedBall 0 √s) := fun t ht => by
      rw [mem_closedBall_zero_iff] at ht ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg r0.le]; nlinarith
    have hXi : ψ '' closedBall 0 √s = (fun t => ψ ((√s : ℂ) * t)) '' closedBall 0 1 := by
      have e : (fun t : ℂ => (√s : ℂ) * t) '' closedBall 0 1 = closedBall 0 √s := by
        have := smul_unitClosedBall_of_nonneg (E := ℂ) r0.le
        simpa [← image_smul] using this
      rw [← e, image_image]
    have hfull : IsPreconnected (closure (ψ '' ball 0 √s))ᶜ := by
      rw [hXe, hXi]
      refine ParamFacts.disk_compl ((h1.diff.continuousOn.mono hbc).comp (by fun_prop) sc) fun x hx y hy e => ?_
      exact mul_left_cancel₀ (by exact_mod_cast r0.ne' : (√s : ℂ) ≠ 0) (h1.inj (hbc (sc hx)) (hbc (sc hy)) e)
    have hconn : IsConnected (closure (ψ '' ball 0 √s)) :=
      (((convex_ball (0 : ℂ) √s).isConnected (nonempty_ball.2 r0)).image ψ (h1.diff.continuousOn.mono (ball_subset_ball r1.le))).closure
    have hnt : (closure (ψ '' ball 0 √s)).Nontrivial := by
      have a0 : (0 : ℂ) ∈ ball (0 : ℂ) √s := mem_ball_self r0
      have a1 : ((√s / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) √s := by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
      refine ⟨_, subset_closure (mem_image_of_mem ψ a0), _, subset_closure (mem_image_of_mem ψ a1), fun e => ?_⟩
      have := h1.inj (ball_subset_ball r1.le a0) (ball_subset_ball r1.le a1) e
      have h9 : (√s / 2 : ℝ) = 0 := by exact_mod_cast this.symm
      linarith
    have hYu : Unif (fun t => φ ((s : ℂ) * t)) (φ '' ball 0 s) (φ 0) := by
      have sm : MapsTo (fun t : ℂ => (s : ℂ) * t) (ball 0 1) (ball 0 1) := fun t ht => by
        rw [mem_ball_zero_iff] at ht ⊢
        rw [norm_mul, norm_real, Real.norm_of_nonneg hs0.le]; nlinarith [norm_nonneg t]
      have e : (fun t : ℂ => (s : ℂ) * t) '' ball 0 1 = ball 0 s := by
        have := smul_unitBall (𝕜 := ℂ) (E := ℂ) (c := (s : ℂ)) (by exact_mod_cast hs0.ne')
        simpa [← image_smul, abs_of_pos hs0] using this
      refine ⟨h2.diff.comp (by fun_prop) sm, fun x hx y hy e' => mul_left_cancel₀ (by exact_mod_cast hs0.ne' : (s : ℂ) ≠ 0) (h2.inj (sm hx) (sm hy) e'), by rw [← e, image_image], by simp⟩
    refine isMod_of ⟨_, _, hYu⟩ (hb.subset hYV) (hcl.trans hs2) hXc hconn hfull hnt (by positivity) ⟨fun z => E (z + ((μ / 4 : ℝ) : ℂ) * I), ?_, ?_⟩
    · have im1 : ∀ z : ℂ, (z + ((μ / 4 : ℝ) : ℂ) * I).im = z.im + μ / 4 := fun z => by simp
      have sh : ∀ z ∈ S (μ / 2), z + ((μ / 4 : ℝ) : ℂ) * I ∈ S μ := fun z hz => by
        change 0 < _ ∧ _ < μ; rw [im1]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      refine ⟨hE.diff.comp (by fun_prop) sh, fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_⟩
      · rw [← hE.period _ (sh z hz)]; congr 1; ring
      · obtain ⟨n, hn⟩ := hE.inj _ (sh z hz) _ (sh w hw) e
        exact ⟨n, by linear_combination hn⟩
      · refine ⟨hs (.inr (hmid _ (by rw [im1]; linarith [hz.1]) (by rw [im1]; linarith [hz.2]))), fun h' => (hE.maps (sh z hz)).2 (hcl h')⟩
    · intro y hy a ha b hbY hmem
      have im1 : ∀ z : ℂ, (z + ((μ / 4 : ℝ) : ℂ) * I).im = z.im + μ / 4 := fun z => by simp
      have hy' : y + μ / 4 ∈ Ioo 0 μ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have el : lvl (fun z => E (z + ((μ / 4 : ℝ) : ℂ) * I)) y = lvl E (y + μ / 4) := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨z, hz, rfl⟩
          exact ⟨_, by rw [mem_ofPred_eq, im1, show z.im = y from hz], rfl⟩
        · rintro _ ⟨z, hz, rfl⟩
          have hz' : z.im = y + μ / 4 := hz
          exact ⟨z - ((μ / 4 : ℝ) : ℂ) * I, by rw [mem_ofPred_eq, sub_im, hz']; simp, by simp⟩
      rw [el] at hmem
      -- the complement of `Y` is connected and misses the level
      have hlY : lvl E (y + μ / 4) ⊆ φ '' closedBall 0 s₀ := by
        rintro _ ⟨z, hz, rfl⟩
        have hz' : z.im = y + μ / 4 := hz
        exact hk (.inr (hmid z (by rw [hz']; linarith [hy.1]) (by rw [hz']; linarith [hy.2])))
      have hfull' : IsPreconnected (φ '' closedBall 0 s₀)ᶜ := by
        have sk : MapsTo (fun t : ℂ => (s₀ : ℂ) * t) (closedBall 0 1) (closedBall 0 s₀) := fun t ht => by
          rw [mem_closedBall_zero_iff] at ht ⊢
          rw [norm_mul, norm_real, Real.norm_of_nonneg k0.le]; nlinarith
        have e : (fun t : ℂ => (s₀ : ℂ) * t) '' closedBall 0 1 = closedBall 0 s₀ := by
          have := smul_unitClosedBall_of_nonneg (E := ℂ) k0.le
          simpa [← image_smul] using this
        have hb1 : closedBall (0 : ℂ) s₀ ⊆ ball 0 1 := closedBall_subset_ball (k1.trans hs1)
        rw [← e, image_image]
        refine ParamFacts.disk_compl ((h2.diff.continuousOn.mono hb1).comp (by fun_prop) sk) fun x hx y hy e' => ?_
        exact mul_left_cancel₀ (by exact_mod_cast k0.ne' : (s₀ : ℂ) ≠ 0) (h2.inj (hb1 (sk hx)) (hb1 (sk hy)) e')
      obtain ⟨b', hb'⟩ : ∃ b', b' ∉ V := by
        by_contra! hno
        exact NormedSpace.unbounded_univ ℝ ℂ (hb.subset fun x _ => hno x)
      have hsV : φ '' closedBall 0 s₀ ⊆ V := (image_mono (closedBall_subset_ball k1)).trans hYV
      have g1 : b ∈ (φ '' closedBall 0 s₀)ᶜ := fun h' => hbY (image_mono (closedBall_subset_ball k1) h')
      have g2 := hfull'.subset_connectedComponentIn g1 (compl_subset_compl.2 hlY)
      rw [← connectedComponentIn_eq hmem] at g2
      exact hsep _ hy' a (hcl ha) b' hb' (g2 fun h' => hb' (hsV h'))

/-- **[Jas26a]: at a primitive level there is a quadratic-like restriction with an absolute modulus** -/
theorem prim_ql : ∃ μ > 0, ∀ {n : ℕ} {t t' : ℝ} {r c : ℂ}, Tun.Po n t t' r → ¬ SameOrb t t' → c ∈ Tun.Co n t t' r → c ≠ r → QLAt c n μ := by
  obtain ⟨m₀, h1, b, h2, D, -, h3⟩ := prim_rec
  refine ⟨m₀ / 2, by positivity, fun {n t t' r c} P hs hc hr => ?_⟩
  obtain ⟨V, V', R⟩ := h3 P hs hc
  have hn : 0 < n := by have := P.two_le; omega
  obtain ⟨U, W, β, hQ, h0, hK, -⟩ := Tn.resOff n t t' r P c hc hr
  have e : Tun.Kn c n = Kf (f c)^[n] U := Tn.kn_of hn hQ h0 hK
  have h0' : (0 : ℂ) ∈ Tun.Kn c n := e ▸ h0
  have A := Primitive.adm_pseudo Fbr.base.riemann (by omega) (Pseudo.adm_of_recovered hn h2.le R h0' (by rw [e]; exact HC.Kf_maps h0))
  have hk : ∀ k : ℕ, ((f c)^[n])^[k] 0 ∈ Tun.Kn c n := fun k => by
    rw [e]; exact fun j => by rw [← Function.iterate_add_apply]; exact h0 (j + k)
  have h0K : (0 : ℂ) ∈ Kf (f c)^[n] V' := fun k => R.nbhd (by
    change infDist _ _ ≤ _
    rw [infDist_zero_of_mem (hk k)]; exact mul_nonneg h2.le diam_nonneg)
  have hKc : IsConnected (Kf (f c)^[n] V') := ⟨⟨0, h0K⟩, McL.QE.conn A.ql (Pseudo.f_iter_diff c n).continuous (Pseudo.isOpenMap_iter c n) h0K⟩
  obtain ⟨X, Y, a1, a2, a3, -⟩ := jql_mod A.ql (isBounded_ball.subset A.sub) h1 R.mod_ge
  exact ⟨X, Y, a1, by rwa [a2], by rwa [a2], a3⟩

/-- **[DL, Theorem A] for all-primitive type**, with an absolute modulus -/
theorem thmAPrim : ThmAPrim := fun b => by
  obtain ⟨μ, h1, h2⟩ := prim_ql
  refine ⟨μ, h1, fun c _ hp hF p hD => ?_⟩
  have hinf := Ck.infinite_of ((Ck.feig_iff c b).2 hF)
  obtain ⟨t, t', r, P, hc⟩ := (Ck.mem_iff_copy hinf p).1 hD.renorm
  exact h2 P (hp p t t' r P hc) hc (Ck.not_root P (Fbr.mcM81 hinf).1)

end MLC.Mx
