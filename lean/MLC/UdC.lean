module

public import MLC.UdB
public import MLC.SdH

@[expose] public section

/-! # Parameter disks of definite size at primitive copies, II: the disk at one point

`notes-review/Unbounded-plan.md`, section 5, step 1.

* `Nor`: on a disk of parameters the normalized returns are bounded by `L` on `|z| ≤ ρ`;
* `charts_ex`: `One.charts` with the open sets and the equations named (the same proof);
* **`disk_at`**: at each `y` there are `ρ` and for each primitive copy a radius `r` with `Nor` on the disk around the point of class `y`, such that the points of the
  copy with class near `y` are at distance `≤ r / N`, uniformly in the copy.

The disk lies in the component of the set where the returns are bounded; `B` has no zeros there, so `R_c` depends holomorphically on `c`, and this component is simply connected. -/

open Set Filter Topology Metric Function Polynomial

noncomputable section
namespace MLC.HC.One

variable {T : TuningData} {b D θ L : ℝ} {y : M}

/-- the normalized `p`-th iterates are bounded by `L` on `|z| ≤ ρ`, for the parameters in the disk of radius `r` around `x` -/
def Nor (p : ℕ) (x : ℂ) (r ρ L : ℝ) : Prop := ∀ c ∈ ball x r, A p c ≠ 0 ∧ ∀ z ∈ closedBall (0 : ℂ) ρ, ‖Ret p c z‖ ≤ L

/-- `One.charts`, with the open sets and the equations named -/
theorem charts_ex (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (hL : 2 * (D ^ 2 / b ^ 2) < L) (A8 : Lit8At T y) (N8 : New8 T b D θ) (hy : (y : ℂ) ≠ 0) :
    ∃ (a : ℕ) (X : Fin a → Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) (m : Fin a → ℕ) (S δ K : ℝ), 0 < δ ∧
      Charts T (Omega T L) y (n := fun j => Fin (m j)) (fun w i j => OO (X j) L (per T w i) (cen T w i)) (fun w i j c => (X j).Ψ (hR (per T w i) (X j).U c))
        (fun w i j k c => lam (m j) * rc (per T w i) k c) (fun j k => lam (m j) * tc (X j).h₀ k) S 4 δ K := by
  have hL0 : 0 < L := lt_of_le_of_lt (by positivity) hL
  obtain ⟨a, X, m, ε, hε, hbd, hclose, hcov⟩ := family (L := L) hb hD hθ hL A8 N8 hy
  choose n hn using transfer_lemma hb hD hθ hL A8 N8 hε hcov
  have hρ : ∀ j, ∃ ρ : ℝ, 0 < ρ ∧ closedBall 0 ρ ⊆ (X j).U := fun j =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((X j).E.openU.mem_nhds (X j).zeroU)
  choose ρ hρ hρU using hρ
  set N : ℕ := ∑ j, n j with hN
  have hnN : ∀ j, n j ≤ N := fun j => Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  let S₁ : Fin a → ℝ := fun j => ∑ l, ∑ k : Fin (m l), (2 * ((m l : ℝ) + 1) * (L / 2 / ρ j ^ (k : ℕ))) ^ 2
  let S₂ : Fin a → ℝ := fun j => ∑ k : Fin (m j), (2 * ((m j : ℝ) + 1) * (L / 2 / ρ j ^ (k : ℕ) + ‖tc (X j).h₀ k‖)) ^ 2
  have hS₁ : ∀ j, 0 ≤ S₁ j := fun j => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hS₂ : ∀ j, 0 ≤ S₂ j := fun j => Finset.sum_nonneg fun _ _ => by positivity
  have hSj : ∀ j, S₁ j + S₂ j ≤ ∑ j, (S₁ j + S₂ j) := fun j =>
    Finset.single_le_sum (f := fun j => S₁ j + S₂ j) (fun j _ => add_nonneg (hS₁ j) (hS₂ j)) (Finset.mem_univ j)
  have hp3 : ∀ w i, ¬ T.satellite i → 3 ≤ per T w i := fun w i hi => A8.three_le hi
  have hp1 : ∀ w i, ¬ T.satellite i → 1 ≤ per T w i := fun w i hi => by have := hp3 w i hi; omega
  have hW := fun w i (hi : ¬ T.satellite i) j c (hc : c ∈ closure (OO (X j) L (per T w i) (cen T w i))) =>
    weak_of_closure (X j) (hp3 w i hi) hc
  have hrc : ∀ w i, ¬ T.satellite i → ∀ j, ∀ c ∈ closure (OO (X j) L (per T w i) (cen T w i)), ∀ k,
      ‖rc (per T w i) k c‖ ≤ L / 2 / ρ j ^ k := fun w i hi j c hc k =>
    tc_bound (hp1 w i hi) (X j).E.openU (X j).E.bdd (hρ j) (hρU j) (hW w i hi j c hc).A0
      (fun z hz => (hW w i hi j c hc).bd z ((X j).UUp' hz)) k
  refine ⟨a, X, m, ∑ j, (S₁ j + S₂ j), 1 / ((N : ℝ) + 1), N, by positivity, ?_⟩
  constructor
  · exact fun w i _ j => OO_open (X j) _ _
  · intro w i hi j
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((isBounded_ball (x := (0 : ℂ)) (r := 4)).subset fun c hc => mem_ball_zero_iff.2 (hW w i hi j c hc.1).lt)
    refine closed_inter (P := fun c => (Bpoly (per T w i)).eval c) hL0 isClosed_closure (fun c hc => ?_) _
    rw [← Ret_zero]
    exact (hW w i hi j c hc).bd 0 ((X j).UUp' (X j).zeroU)
  · exact fun w i hi j c hc => OO_diff (X j) (hW w i hi j c hc.1).A0
      ((X j).ballW (mem_closedBall_iff_norm.2 (hW w i hi j c hc.1).near))
  · exact fun w i hi j c hc l k => (rc_diff _ _ (hW w i hi j c hc.1).A0).const_mul _
  · exact fun w i hi j c hc h0 => zero_lemma A8 N8 (X j) hi hc.1 h0
  · exact fun w i hi j c hc => (hW w i hi j c hc.1).lt.le
  · intro w i hi j c hc
    have hr := hrc w i hi j c hc.1
    refine ⟨le_trans ?_ ((le_add_of_nonneg_right (hS₂ j)).trans (hSj j)),
      le_trans ?_ ((le_add_of_nonneg_left (hS₁ j)).trans (hSj j))⟩
    · refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_lam]
      have := hr k
      gcongr
    · refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_sub, norm_mul, norm_lam]
      have := (norm_sub_le (rc (per T w i) k c) (tc (X j).h₀ k)).trans (add_le_add_left (hr k) _)
      gcongr
  · exact fun w i hi j c hc => hbd j w i hi c hc.1
  · intro w i hi j c hc hsm
    have h1 : (n j : ℝ) ≤ N := by exact_mod_cast hnN j
    obtain ⟨l, h2, h3, q, h4, h5, h6⟩ := hn j w i hi c hc.1 (hsm.trans_le (by gcongr))
    refine ⟨l, h2, ?_, q, h4, h5.trans h1, h6⟩
    have h7 := hclose l _ h3
    have hA := (hW w i hi l c (subset_closure h2)).A0
    simpa only [tc_hR (hp1 w i hi) (X l).E.openU (X l).E.bdd (X l).zeroU hA] using h7
  · exact fun η hη => small_lemma hb hD hθ hL A8 N8 hε hcov hη


/-- the critical value of the normalized return at the points of class `y` is bounded below -/
lemma value_ge (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (A8 : Lit8At T y) (N8 : New8 T b D θ) (hy : (y : ℂ) ≠ 0) :
    ∃ b₀ > 0, ∀ w i, ¬ T.satellite i → b₀ ≤ ‖Ret (per T w i) (pt T w i y) 0‖ := by
  have hδ : 0 < b ^ 2 / D ^ 2 := by positivity
  have hc := compact_cls A8.lyu413 (M' := D ^ 2 / b ^ 2) hδ hθ y
  have hcont : Continuous fun s : Co => ‖s.2 0‖ := ((continuous_apply 0).comp continuous_snd).norm
  have key : ∀ w i, ¬ T.satellite i → ∃ s ∈ {s | s ∈ BoxD b D θ ∧ Cls y (G s) (src s)}, ‖s.2 0‖ = ‖Ret (per T w i) (pt T w i y) 0‖ := fun w i hi => by
    obtain ⟨s, hs, ⟨-, -, -, -, -, -, h5⟩, hcl⟩ := pair_a hb A8.period N8 (w := w) hi y
    exact ⟨s, ⟨hs, hcl⟩, by rw [← h5 (zero_mem_src hs), G_zero hs]⟩
  rcases Set.eq_empty_or_nonempty {s | s ∈ BoxD b D θ ∧ Cls y (G s) (src s)} with h0 | h0
  · refine ⟨1, one_pos, fun w i hi => ?_⟩
    obtain ⟨s, hs, -⟩ := key w i hi
    rw [h0] at hs; exact hs.elim
  · obtain ⟨s, hs, hm⟩ := hc.exists_isMinOn h0 hcont.continuousOn
    refine ⟨‖s.2 0‖, norm_pos_iff.2 fun h => ?_, fun w i hi => ?_⟩
    · exact hs.2.ne_zero (ql_G hθ hs.1) hy (by rw [G_zero hs.1, h])
    · obtain ⟨s', hs', e⟩ := key w i hi
      rw [← e]; exact hm hs'

/-- the set of parameters in the disk `|g| < r₀` of `Ω` where the returns are bounded by `L` -/
def bdS (Ω : Set ℂ) (g : ℂ → ℂ) (r₀ ρ L : ℝ) (p : ℕ) : Set ℂ := {c ∈ Ω | ‖g c‖ < r₀ ∧ ∀ z ∈ closedBall (0 : ℂ) ρ, ‖Ret p c z‖ < L}

lemma Ret_diff {p : ℕ} {c : ℂ} (hA : A p c ≠ 0) (z : ℂ) : DifferentiableAt ℂ (fun c => Ret p c z) c := by
  have h1 : (fun c => Ret p c z) = fun c => A p c * (f c)^[p] (z / A p c) := funext fun c => Ret_apply p c z
  rw [h1]
  have h2 : Differentiable ℂ fun q : ℂ × ℂ => (f q.1)^[p] q.2 := (contDiff_iterate p).differentiable (by norm_num)
  refine (A_diff p c).mul ?_
  exact (h2.differentiableAt (x := (c, z / A p c))).comp c (differentiableAt_id.prodMk ((differentiableAt_const z).div (A_diff p c) hA))

section
variable {p : ℕ} {g : ℂ → ℂ} {x : ℂ} {r₁ ρ₁ : ℝ}

lemma bdS_open (hg : ∀ c ∈ connectedComponentIn {c | ‖(Bpoly p).eval c‖ < L} x, DifferentiableAt ℂ g c) (hA : ∀ c ∈ connectedComponentIn {c | ‖(Bpoly p).eval c‖ < L} x, ‖g c‖ < r₁ → A p c ≠ 0) :
    IsOpen (bdS (connectedComponentIn {c | ‖(Bpoly p).eval c‖ < L} x) g r₁ ρ₁ L p) := by
  have hO : IsOpen (connectedComponentIn {c | ‖(Bpoly p).eval c‖ < L} x) := (isOpen_lt (Bpoly p).continuous.norm continuous_const).connectedComponentIn
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨h1, h2, h3⟩
  have e : ∀ᶠ c' in 𝓝 c, ∀ z ∈ closedBall (0 : ℂ) ρ₁, ‖Ret p c' z‖ < L :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z hz => (cont_Ret (hA c h1 h2) z).norm.eventually_lt_const (h3 z hz)
  filter_upwards [hO.mem_nhds h1, (hg c h1).continuousAt.norm.eventually_lt_const h2, e] with c' k1 k2 k3
  exact ⟨k1, k2, k3⟩

/-- **the components of the set are simply connected** -/
lemma bdS_hull (hg : ∀ c ∈ connectedComponentIn {c | ‖(Bpoly p).eval c‖ < L} x, DifferentiableAt ℂ g c) (hA : ∀ c ∈ connectedComponentIn {c | ‖(Bpoly p).eval c‖ < L} x, ‖g c‖ < r₁ → A p c ≠ 0) (u₀ : ℂ) :
    ∀ K ⊆ connectedComponentIn (bdS (connectedComponentIn {c | ‖(Bpoly p).eval c‖ < L} x) g r₁ ρ₁ L p) u₀, IsCompact K → ∀ u ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ u) →
      u ∈ connectedComponentIn (bdS (connectedComponentIn {c | ‖(Bpoly p).eval c‖ < L} x) g r₁ ρ₁ L p) u₀ := by
  set Ω := connectedComponentIn {c | ‖(Bpoly p).eval c‖ < L} x with hΩ
  set S := bdS Ω g r₁ ρ₁ L p with hS
  intro K hKU hK u hu hb
  have hKS : K ⊆ S := hKU.trans (connectedComponentIn_subset _ _)
  set D := connectedComponentIn Kᶜ u with hD
  have huD : u ∈ D := mem_connectedComponentIn hu
  have hfr : frontier D ⊆ K := frontier_comp_subset hK.isClosed u
  have hDn : D ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)
  obtain ⟨v, hv⟩ : (frontier D).Nonempty := nonempty_frontier_iff.2 ⟨⟨u, huD⟩, hDn⟩
  have hcD : IsPreconnected (closure D) := isPreconnected_connectedComponentIn.closure
  -- the maximum principle
  have mx : ∀ {F : ℂ → ℂ} {B : ℝ}, DifferentiableOn ℂ F (closure D) → ContinuousOn F K → (∀ c ∈ K, ‖F c‖ < B) → ∀ c ∈ closure D, ‖F c‖ < B := fun {F B} hF hFc hB c hc => by
    obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn ⟨v, hfr hv⟩ hFc.norm
    exact (Complex.norm_le_of_forall_mem_frontier_norm_le hb hF.diffContOnCl (fun w hw => hmax (hfr hw)) hc).trans_lt (hB m hm)
  have h1 : closure D ⊆ Ω := by
    have h2 : closure D ⊆ {c | ‖(Bpoly p).eval c‖ < L} := fun c hc => mx (Bpoly p).differentiable.differentiableOn (Bpoly p).continuous.continuousOn
      (fun c hc => connectedComponentIn_subset _ _ (hKS hc).1) c hc
    have h3 := hcD.subset_connectedComponentIn (frontier_subset_closure hv) h2
    rwa [← connectedComponentIn_eq (hKS (hfr hv)).1] at h3
  have h2 : ∀ c ∈ closure D, ‖g c‖ < r₁ := mx (fun c hc => (hg c (h1 hc)).differentiableWithinAt) (fun c hc => (hg c (hKS hc).1).continuousAt.continuousWithinAt) fun c hc => (hKS hc).2.1
  have h3 : closure D ⊆ S := fun c hc => ⟨h1 hc, h2 c hc, fun z hz => mx (F := fun c => Ret p c z) (fun c hc => (Ret_diff (hA c (h1 hc) (h2 c hc)) z).differentiableWithinAt)
    (fun c hc => (Ret_diff (hA c (hKS hc).1 (hKS hc).2.1) z).continuousAt.continuousWithinAt) (fun c hc => (hKS hc).2.2 z hz) c hc⟩
  have h4 := hcD.subset_connectedComponentIn (frontier_subset_closure hv) h3
  rw [← connectedComponentIn_eq (hKU (hfr hv))] at h4
  exact h4 (subset_closure huD)

end

/-- **A disk of parameters around each point of a primitive copy on which the returns are bounded, and which is large compared with the part of the copy near the point.** -/
theorem disk_at (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (hL : 2 * (D ^ 2 / b ^ 2) < L) (A8 : Lit8At T y) (N8 : New8 T b D θ) (hy : (y : ℂ) ≠ 0)
    (I : SizeBase T (Omega T L) (fun w i c => (Bpoly (T.wordPeriod (w ++ [i]))).eval c) L) (hRM : Ident.RiemannMapping) :
    ∃ ρ > 0, ∃ r : List T.P → T.P → ℝ, (∀ w i, ¬ T.satellite i → 0 < r w i ∧ Nor (per T w i) (pt T w i y) (r w i) ρ L) ∧
      ∀ N : ℝ, 1 ≤ N → ∃ V ∈ 𝓝 y, ∀ w i, ¬ T.satellite i → ∀ y' ∈ V, ‖pt T w i y' - pt T w i y‖ ≤ r w i / N := by
  have := mlc_unconditional
  have hL0 : 0 < L := lt_of_le_of_lt (by positivity) hL
  obtain ⟨a, X, m, S, δ, K, hδ, H⟩ := charts_ex hb hD hθ hL A8 N8 hy
  set O : List T.P → T.P → Fin a → Set ℂ := fun w i j => OO (X j) L (per T w i) (cen T w i) with hO
  set Ψ : List T.P → T.P → Fin a → ℂ → ℂ := fun w i j c => (X j).Ψ (hR (per T w i) (X j).U c) with hΨ
  obtain ⟨b₀, hb₀, hval⟩ := value_ge hb hD hθ A8 N8 hy
  obtain ⟨C₀, hC₀, hc₀⟩ := Charts.comp_bound hδ H I.isOpen one_pos
  -- radii
  set r₁ : ℝ := min (1 / 2) (b₀ / (4 * L)) with hr₁
  have hr₁0 : 0 < r₁ := lt_min (by norm_num) (by positivity)
  set e : ℝ := min 1 (r₁ / (2 * C₀)) with he
  have he0 : 0 < e := lt_min one_pos (by positivity)
  obtain ⟨C₁, hC₁, hc₁⟩ := Charts.comp_bound hδ H I.isOpen he0
  obtain ⟨ρ, hρ, hρU⟩ : ∃ ρ > 0, ∀ j, closedBall (0 : ℂ) ρ ⊆ (X j).U := by
    have : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ j, closedBall (0 : ℂ) ρ ⊆ (X j).U := eventually_all.2 fun j => by
      obtain ⟨ρ₀, h1, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((X j).E.openU.mem_nhds (X j).zeroU)
      filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds h1)] with ρ hρ using (closedBall_subset_closedBall hρ).trans h2
    obtain ⟨ρ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h2, h1⟩
  have hsmall : ∀ ε > 0, ε ≤ e → ∃ V ∈ 𝓝 y, ∀ w i, ¬ T.satellite i → ∀ y' ∈ V, pt T w i y' ∈ Charts.lvl (Omega T L) O Ψ y e w i ∧ ∃ j, pt T w i y' ∈ O w i j ∧ ‖Ψ w i j (pt T w i y')‖ < ε := fun ε h1 h2 => by
    obtain ⟨V, hV, hVs⟩ := H.small ε h1
    refine ⟨connectedComponentIn V y, connectedComponentIn_mem_nhds hV, fun w i hi y' hy' => ⟨?_, hVs w i hi y' (connectedComponentIn_subset _ _ hy')⟩⟩
    have hc : IsPreconnected ((fun z : M => pt T w i z) '' connectedComponentIn V y) :=
      isPreconnected_connectedComponentIn.image _ (continuous_subtype_val.comp (T.continuous_comp _)).continuousOn
    refine hc.subset_connectedComponentIn ⟨y, mem_connectedComponentIn (mem_of_mem_nhds hV), rfl⟩ ?_ ⟨y', hy', rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, h3, h4⟩ := hVs w i hi z (connectedComponentIn_subset _ _ hz)
    exact ⟨I.copy_sub w i hi z, j, h3, h4.trans_le h2⟩
  -- the domain at one copy
  have key : ∀ w i, ¬ T.satellite i → ∃ φ U, Unif φ U (pt T w i y) ∧ Charts.lvl (Omega T L) O Ψ y e w i ⊆ U ∧ ∀ c ∈ U, A (per T w i) c ≠ 0 ∧ ∀ z ∈ closedBall (0 : ℂ) ρ, ‖Ret (per T w i) c z‖ ≤ L := fun w i hi => by
    set x := pt T w i y with hx
    have hxΩ : x ∈ Omega T L w i := I.copy_sub w i hi y
    obtain ⟨ω, hω⟩ := I.riemann w i hi x hxΩ
    obtain ⟨g, hgd, hgm, hgl, hgr⟩ := hω.exists_inv
    have hgx : g x = 0 := by rw [← hω.zero]; exact hgl 0 (mem_ball_self one_pos)
    have hΩo := I.isOpen w i hi
    have hBA : ∀ c, (Bpoly (per T w i)).eval c ≠ 0 → A (per T w i) c ≠ 0 := fun c h h' => h (by rw [← Ret_zero, Ret_apply, h', zero_mul])
    have hA : ∀ c ∈ Omega T L w i, ‖g c‖ < r₁ → A (per T w i) c ≠ 0 := fun c hc hgc => hBA c fun h0 => by
      have h1 : DifferentiableOn ℂ ((fun c => (Bpoly (per T w i)).eval c) ∘ ω) (ball 0 1) := (I.diff w i hi).comp hω.diff fun t ht => hω.image ▸ mem_image_of_mem _ ht
      have h2 : MapsTo ((fun c => (Bpoly (per T w i)).eval c) ∘ ω) (ball 0 1) (closedBall (((fun c => (Bpoly (per T w i)).eval c) ∘ ω) 0) (2 * L)) := fun t ht => by
        rw [mem_closedBall, dist_eq_norm]
        have k1 := I.bound w i hi _ (hω.image ▸ mem_image_of_mem ω ht)
        have k2 := I.bound w i hi _ (hω.image ▸ mem_image_of_mem ω (mem_ball_self one_pos))
        exact (norm_sub_le _ _).trans (by simp only [comp_apply]; exact (add_le_add k1 k2).trans (by linarith))
      have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball h1 h2 (hgm hc)
      have h4 := hval w i hi
      rw [Ret_zero] at h4
      simp only [comp_apply, hgr c hc, hω.zero, h0, dist_zero_left, dist_zero_right, div_one] at h3
      have h5 : ‖g c‖ < b₀ / (4 * L) := hgc.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h5
      linarith
    have hgd' : ∀ c ∈ Omega T L w i, DifferentiableAt ℂ g c := fun c hc => hgd.differentiableAt (hΩo.mem_nhds hc)
    set Sg := bdS (Omega T L w i) g r₁ ρ L (per T w i) with hSg
    have hlv : Charts.lvl (Omega T L) O Ψ y e w i ⊆ Sg := fun c hc => by
      have h1 := connectedComponentIn_subset _ _ hc
      obtain ⟨h2, l, h3, h4⟩ := h1
      have h5 : Charts.lvl (Omega T L) O Ψ y e w i ⊆ Charts.lvl (Omega T L) O Ψ y 1 w i :=
        connectedComponentIn_mono _ fun c hc => ⟨hc.1, hc.2.imp fun l h => ⟨h.1, h.2.trans_le (min_le_left _ _)⟩⟩
      have h6 : Charts.lvl (Omega T L) O Ψ y 1 w i ⊆ Omega T L w i := fun c hc => (connectedComponentIn_subset _ _ hc).1
      have h7 := hc₀ w i hi g (hgd.mono h6) (fun c hc => (mem_ball_zero_iff.1 (hgm (h6 hc))).le) hgx l c (h5 hc) (subset_closure h3)
      refine ⟨h2, h7.trans_lt ?_, fun z hz => (h3.2.2.2.1 z ((X l).UUp' (hρU l hz))).trans (half_lt_self hL0)⟩
      calc C₀ * ‖Ψ w i l c‖ ≤ C₀ * (r₁ / (2 * C₀)) := by gcongr; exact h4.le.trans (min_le_right _ _)
        _ = r₁ / 2 := by field_simp
        _ < r₁ := half_lt_self hr₁0
    have hxl : x ∈ Charts.lvl (Omega T L) O Ψ y e w i := by
      obtain ⟨V, hV, h1⟩ := hsmall e he0 le_rfl
      exact (h1 w i hi y (mem_of_mem_nhds hV)).1
    have hSo : IsOpen Sg := bdS_open (p := per T w i) (L := L) hgd' hA
    have hSb : Bornology.IsBounded Sg := by
      have h1 : IsCompact (ω '' closedBall 0 (1 / 2)) := (isCompact_closedBall _ _).image_of_continuousOn (hω.diff.continuousOn.mono (closedBall_subset_ball (by norm_num)))
      refine h1.isBounded.subset fun c hc => ⟨g c, mem_closedBall_zero_iff.2 (hc.2.1.le.trans (min_le_left _ _)), hgr c hc.1⟩
    obtain ⟨ψ, χ, h1, h2, -, h4, h5, h6, h7⟩ := hRM _ (hSo.connectedComponentIn (x := x)) isPreconnected_connectedComponentIn
      (fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hSb.subset (connectedComponentIn_subset _ _))) (bdS_hull (p := per T w i) (L := L) hgd' hA x) x (mem_connectedComponentIn (hlv hxl))
    refine ⟨ψ, connectedComponentIn Sg x, ⟨h1, fun a ha b hb h => by rw [← h5 a ha, h, h5 b hb], Subset.antisymm (image_subset_iff.2 h2) fun z hz => ⟨χ z, h4 hz, h6 z hz⟩, h7⟩,
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hxl hlv, fun c hc => ?_⟩
    have h8 := connectedComponentIn_subset _ _ hc
    exact ⟨hA c h8.1 h8.2.1, fun z hz => (h8.2.2 z hz).le⟩
  choose! φ U hφ hlU hU using key
  have hr0 : ∀ w i, ¬ T.satellite i → 0 < ‖deriv (φ w i) 0‖ := fun w i hi => norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball (hφ w i hi).diff (hφ w i hi).inj (mem_ball_self one_pos))
  refine ⟨ρ, hρ, fun w i => ‖deriv (φ w i) 0‖ / 4, fun w i hi => ⟨by have := hr0 w i hi; positivity, fun c hc => hU w i hi c ?_⟩, fun N hN => ?_⟩
  · rw [← (hφ w i hi).image]
    exact Cusp.quarter (hφ w i hi).diff (hφ w i hi).inj (by rw [(hφ w i hi).zero]; exact hc)
  · set t : ℝ := 1 / (16 * N) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 / 2 := by rw [ht]; exact div_le_div_of_nonneg_left zero_le_one two_pos (by linarith)
    obtain ⟨V, hV, hVs⟩ := hsmall (min e (t / C₁)) (lt_min he0 (by positivity)) (min_le_left _ _)
    refine ⟨V, hV, fun w i hi y' hy' => ?_⟩
    obtain ⟨h1, j, h2, h3⟩ := hVs w i hi y' hy'
    obtain ⟨g, hgd, hgm, hgl, hgr⟩ := (hφ w i hi).exists_inv
    have hgx : g (pt T w i y) = 0 := by rw [← (hφ w i hi).zero]; exact hgl 0 (mem_ball_self one_pos)
    have h4 := hc₁ w i hi g (hgd.mono (hlU w i hi)) (fun c hc => (mem_ball_zero_iff.1 (hgm (hlU w i hi hc))).le) hgx j _ h1 (subset_closure h2)
    have h5 : ‖g (pt T w i y')‖ ≤ t := by
      refine h4.trans ?_
      calc C₁ * ‖Ψ w i j (pt T w i y')‖ ≤ C₁ * (t / C₁) := by gcongr; exact h3.le.trans (min_le_right _ _)
        _ = t := by field_simp
    have h6 := Koebe.growth (hφ w i hi).diff (hφ w i hi).inj (z := g (pt T w i y')) (h5.trans_lt (by linarith))
    rw [hgr _ (hlU w i hi h1), (hφ w i hi).zero] at h6
    refine h6.trans ?_
    have h7 : (1 / 4 : ℝ) ≤ (1 - ‖g (pt T w i y')‖) ^ 2 := by nlinarith
    have h8 := hr0 w i hi
    calc ‖deriv (φ w i) 0‖ * ‖g (pt T w i y')‖ / (1 - ‖g (pt T w i y')‖) ^ 2 ≤ ‖deriv (φ w i) 0‖ * t / (1 / 4) := by gcongr
      _ = ‖deriv (φ w i) 0‖ / 4 / N := by rw [ht]; field_simp; norm_num

end MLC.HC.One
