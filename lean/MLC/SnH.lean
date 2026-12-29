module

public import MLC.SnG

@[expose] public section

/-! # Escaping maps, V: chains along curves of quadratic-like maps

`Sys`: a sequence of curves of quadratic-like maps near a map `h₀`, with coordinates `C k` in the parameter plane, along which the critical orbits move fast near all points off the filled set of `h₀`.

* `Sys.br`: inverse branches of `t ↦ (critical orbit of the curve at the time S)`, on disks of a fixed size;
* **`Sys.reach`: if the critical point escapes for the parameters `t k → 0`, then a chain with a bounded number of steps leads from `C k (t k)` to a parameter with the critical orbit at a given place.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

variable {U Q T : Set ℂ} {h₀ : Tan U}

/-! ## 1. Points near the filled set -/

lemma cs_open {h : Tan U} (hG : Good U Q T h) : IsOpen (cs (fn h) U Q) := hG.ql.isOpen

/-- the sources contain neighborhoods of the points of the source of `k` -/
lemma cs_near (hU : IsOpen U) (hQ : IsOpen Q) {k : Tan U} (hG : ∀ᶠ h in 𝓝 k, Good U Q T h) {z : ℂ} (hz : z ∈ cs (fn k) U Q) : ∀ᶠ p : Tan U × ℂ in 𝓝 (k, z), p.2 ∈ cs (fn p.1) U Q := by
  have G₀ := hG.self_of_nhds
  have h1 : Tendsto (fun p : Tan U × ℂ => fn p.1 p.2) (𝓝 (k, z)) (𝓝 (fn k z)) := (joint hU k (csU _ hz)).continuousAt
  rw [nhds_prod_eq] at h1 ⊢
  filter_upwards [hG.prod_inl _, (show ∀ᶠ y in 𝓝 z, y ∈ cs (fn k) U Q from (cs_open G₀).mem_nhds hz).prod_inr _, h1.eventually_mem (hQ.mem_nhds (cs_subset _ _ _ hz).2)] with p p1 p2 p3
  exact p1.full _ ((subset_closure.trans G₀.sub) p2) p3

/-- points off the source leave it, or leave it at the next step, for all maps near `k` -/
lemma cs_off (hU : IsOpen U) (hQU : Q ⊆ U) (hT : IsCompact T) (hTQ : T ⊆ Q) {k : Tan U} (hG : ∀ᶠ h in 𝓝 k, Good U Q T h) {z : ℂ} (hz : z ∉ cs (fn k) U Q) :
    ∀ᶠ p : Tan U × ℂ in 𝓝 (k, z), p.2 ∉ Kf (fn p.1) (cs (fn p.1) U Q) := by
  have G₀ := hG.self_of_nhds
  by_cases h1 : z ∈ T
  · have h2 : Tendsto (fun p : Tan U × ℂ => fn p.1 p.2) (𝓝 (k, z)) (𝓝 (fn k z)) := (joint hU k (hQU (hTQ h1))).continuousAt
    rw [nhds_prod_eq] at h2 ⊢
    filter_upwards [hG.prod_inl _, h2.eventually_mem (hT.isClosed.isOpen_compl.mem_nhds fun h3 => hz (G₀.full _ h1 (hTQ h3)))] with p p1 p2 p3
    exact p2 (p1.sub (subset_closure (p3 1)))
  · rw [nhds_prod_eq]
    filter_upwards [hG.prod_inl _, (show ∀ᶠ y in 𝓝 z, y ∈ Tᶜ from hT.isClosed.isOpen_compl.mem_nhds h1).prod_inr _] with p p1 p2 p3
    exact p2 (p1.sub (subset_closure (p3 0)))

/-- the filled sets are upper semicontinuous -/
lemma kf_off (b : Bse U Q T h₀) {z : ℂ} (hz : z ∉ Kf (fn h₀) (cs (fn h₀) U Q)) : ∀ᶠ p : Tan U × ℂ in 𝓝 (h₀, z), p.2 ∉ Kf (fn p.1) (cs (fn p.1) U Q) := by
  by_contra hcon
  refine hz fun n => ?_
  have key : (fn h₀)^[n] z ∈ cs (fn h₀) U Q ∧ ∃ᶠ p : Tan U × ℂ in 𝓝 (h₀, (fn h₀)^[n] z), p.2 ∈ Kf (fn p.1) (cs (fn p.1) U Q) := by
    have h5 : ∀ w, (∃ᶠ p : Tan U × ℂ in 𝓝 (h₀, w), p.2 ∈ Kf (fn p.1) (cs (fn p.1) U Q)) → w ∈ cs (fn h₀) U Q := fun w hw => by
      by_contra h6
      exact hw (cs_off b.oU b.sub b.cT b.TQ b.good h6)
    induction n with
    | zero =>
      have h6 : ∃ᶠ p : Tan U × ℂ in 𝓝 (h₀, z), p.2 ∈ Kf (fn p.1) (cs (fn p.1) U Q) := (not_eventually.1 hcon).mono fun p hp => not_not.1 hp
      exact ⟨h5 _ h6, h6⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h6 : Tendsto (fun p : Tan U × ℂ => (p.1, fn p.1 p.2)) (𝓝 (h₀, (fn h₀)^[n] z)) (𝓝 (h₀, fn h₀ ((fn h₀)^[n] z))) :=
        continuousAt_fst.prodMk (joint b.oU h₀ (csU _ ih.1)).continuousAt
      have h7 := h6.frequently (p := fun p => p.2 ∈ Kf (fn p.1) (cs (fn p.1) U Q)) (ih.2.mono fun p hp => Kf_maps hp)
      exact ⟨h5 _ h7, h7⟩
  exact key.1

/-- a point near the time of escape -/
lemma last_pt (b : Bse U Q T h₀) : ∃ P, IsCompact P ∧ P ⊆ Q \ Kf (fn h₀) (cs (fn h₀) U Q) ∧ ∀ᶠ h in 𝓝 h₀, 0 ∉ Kf (fn h) (cs (fn h) U Q) → ∃ S, (∀ j < S, orb h j ∈ cs (fn h) U Q) ∧ orb h S ∈ P := by
  have G₀ := b.good.self_of_nhds
  set K := Kf (fn h₀) (cs (fn h₀) U Q) with hK
  have hKc : IsCompact K := G₀.ql.isCompact_Kf
  have h1 : ∀ z ∈ K, ∀ᶠ p : Tan U × ℂ in 𝓝 h₀ ×ˢ 𝓝 z, p.2 ∈ cs (fn p.1) U Q ∧ fn p.1 p.2 ∈ cs (fn p.1) U Q := fun z hz => by
    rw [← nhds_prod_eq]
    have h6 : Tendsto (fun p : Tan U × ℂ => (p.1, fn p.1 p.2)) (𝓝 (h₀, z)) (𝓝 (h₀, fn h₀ z)) := continuousAt_fst.prodMk (joint b.oU h₀ (csU _ (hz 0))).continuousAt
    exact (cs_near b.oU b.oQ b.good (hz 0)).and (h6.eventually (cs_near b.oU b.oQ b.good (hz 1)))
  obtain ⟨A, hA, N, hN, h2⟩ := eventually_prod_iff.1 (hKc.mem_prod_nhdsSet_of_forall h1)
  obtain ⟨O, o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 hN
  refine ⟨T \ O, b.cT.diff o1, fun z hz => ⟨b.TQ hz.1, fun h => hz.2 (o2 h)⟩, ?_⟩
  filter_upwards [b.good, hA] with h g1 g2 h0
  have g3 : (0 : ℂ) ∈ cs (fn h) U Q ∧ fn h 0 ∈ cs (fn h) U Q := h2 g2 (o3 (o2 b.zer))
  have g4 : ∃ S, orb h S ∉ cs (fn h) U Q := by
    by_contra! g5
    exact h0 fun n => by
      cases n with
      | zero => exact g3.1
      | succ n => exact g5 n
  classical
  have g5 := Nat.find_spec g4
  obtain ⟨m, hm⟩ : ∃ m, Nat.find g4 = m + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by rw [e] at g5; exact g5 g3.2
  have g6 : ∀ j < m + 1, orb h j ∈ cs (fn h) U Q := fun j hj => not_not.1 (Nat.find_min g4 (by rw [hm]; exact hj))
  refine ⟨m, fun j hj => g6 j (by omega), g1.sub (subset_closure (g6 m (by omega))), fun g7 => ?_⟩
  rw [hm, orb_succ] at g5
  exact g5 (h2 g2 (o3 g7)).2

/-! ## 2. Systems of curves -/

/-- the critical orbit stays in the source before the time `S` -/
def Up (Q : Set ℂ) (h : Tan U) (S : ℕ) : Prop := ∀ j < S, orb h j ∈ cs (fn h) U Q

structure Sys (l : Filter ℕ) (Q T : Set ℂ) (h₀ : Tan U) (κ : ℝ) (γ : ℕ → ℂ → Tan U) (C : ℕ → ℂ → ℂ) (E : ℕ → Set ℂ) : Prop where
  bs : Bse U Q T h₀
  hκ : 0 < κ
  /-- the base points -/
  zero : ∀ᶠ k in l, 0 ∈ Kf (fn (γ k 0)) (cs (fn (γ k 0)) U Q)
  conn : IsPreconnected (Q \ Kf (fn h₀) (cs (fn h₀) U Q))
  dγ : ∀ᶠ k in l, DifferentiableOn ℂ (γ k) (ball 0 κ)
  dC : ∀ᶠ k in l, DifferentiableOn ℂ (C k) (ball 0 κ)
  iC : ∀ᶠ k in l, InjOn (C k) (ball 0 κ)
  lim : Tendsto (fun p : ℕ × ℂ => γ p.1 p.2) (l ×ˢ 𝓝 0) (𝓝 h₀)
  esc : ∀ᶠ p : ℕ × ℂ in l ×ˢ 𝓝 0, C p.1 p.2 ∈ E p.1 → 0 ∈ Kf (fn (γ p.1 p.2)) (cs (fn (γ p.1 p.2)) U Q)
  spd : ∀ P, IsCompact P → P ⊆ Q \ Kf (fn h₀) (cs (fn h₀) U Q) → ∀ᶠ p : ℕ × ℂ in l ×ˢ 𝓝 0, ∀ S, Up Q (γ p.1 p.2) S → orb (γ p.1 p.2) S ∈ P → 1 ≤ ‖deriv (fun s => orb (γ p.1 s) S) p.2‖

/-- uniform form of an eventual property -/
lemma prod_ev {l : Filter ℕ} {p : ℕ × ℂ → Prop} (h : ∀ᶠ q in l ×ˢ 𝓝 (0 : ℂ), p q) {η : ℝ} (hη : 0 < η) : ∃ η' > 0, η' ≤ η ∧ ∀ᶠ k in l, ∀ t ∈ ball (0 : ℂ) η', p (k, t) := by
  obtain ⟨A, hA, B, hB, h1⟩ := eventually_prod_iff.1 h
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 hB
  exact ⟨min r η, lt_min hr hη, min_le_right _ _, hA.mono fun k hk t ht => h1 hk (h2 t (ball_subset_ball (min_le_left _ _) ht))⟩

variable {l : Filter ℕ} {κ : ℝ} {γ : ℕ → ℂ → Tan U} {C : ℕ → ℂ → ℂ} {E : ℕ → Set ℂ}

/-- **inverse branches of the critical orbit** as a function of the parameter: they are defined on disks of a fixed size, and near the center of the disk they do not increase the distance to the base point much -/
theorem Sys.br (A : Sys l Q T h₀ κ γ C E) {P : Set ℂ} (hP : IsCompact P) (hPQ : P ⊆ Q \ Kf (fn h₀) (cs (fn h₀) U Q)) {r : ℝ} (hr : 0 < r) :
    ∃ r₁ > 0, ∃ η > 0, ∀ᶠ k in l, ∀ t ∈ ball (0 : ℂ) η, ∀ S, Up Q (γ k t) S → closedBall (orb (γ k t) S) r ⊆ P → ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball (orb (γ k t) S) r₁) ∧ ψ (orb (γ k t) S) = t ∧
      (∀ u ∈ ball (orb (γ k t) S) r₁, ψ u ∈ ball 0 κ ∧ Up Q (γ k (ψ u)) S ∧ orb (γ k (ψ u)) S = u ∧ C k (ψ u) ∉ E k) ∧ ∀ u, ‖u - orb (γ k t) S‖ ≤ r₁ / 10 → ‖ψ u‖ ≤ 2 * ‖t‖ := by
  have b := A.bs
  have e1 : ∀ᶠ p : ℕ × ℂ in l ×ˢ 𝓝 0, ∀ᶠ h in 𝓝 (γ p.1 p.2), Good U Q T h := A.lim.eventually b.good.eventually_nhds
  have e2 : ∀ᶠ p : ℕ × ℂ in l ×ˢ 𝓝 0, ∀ z ∈ P, z ∉ Kf (fn (γ p.1 p.2)) (cs (fn (γ p.1 p.2)) U Q) := by
    refine A.lim.eventually (p := fun h => ∀ z ∈ P, z ∉ Kf (fn h) (cs (fn h) U Q)) ?_
    obtain ⟨X, hX, N, hN, h2⟩ := eventually_prod_iff.1 (hP.mem_prod_nhdsSet_of_forall (l := 𝓝 h₀) (s := {p : Tan U × ℂ | p.2 ∉ Kf (fn p.1) (cs (fn p.1) U Q)}) fun z hz => by
      rw [← nhds_prod_eq]; exact kf_off b (hPQ hz).2)
    exact hX.mono fun h hh z hz => h2 hh (subset_of_mem_nhdsSet hN hz)
  obtain ⟨η, hη, hηκ, h1⟩ := prod_ev ((e1.and e2).and ((A.spd P hP hPQ).and A.esc)) A.hκ
  set r₁ := min r (η / 4) with hr₁
  have r0 : 0 < r₁ := lt_min hr (by positivity)
  have hrr : r₁ ≤ r := min_le_left _ _
  have hrη : r₁ ≤ η / 4 := min_le_right _ _
  refine ⟨r₁, r0, η / 2, by positivity, ?_⟩
  filter_upwards [h1, A.dγ, A.zero] with k k1 k2 k3 t ht S hS hPt
  have hUT : ∀ s ∈ ball (0 : ℂ) η, cs (fn (γ k s)) U Q ⊆ T := fun s hs => subset_closure.trans (k1 s hs).1.1.self_of_nhds.sub
  have hγd : ∀ s ∈ ball (0 : ℂ) η, DifferentiableAt ℂ (γ k) s := fun s hs => k2.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hηκ hs))
  have h0U : (0 : ℂ) ∈ U := csU _ (b.zer 0)
  have hod : ∀ s ∈ ball (0 : ℂ) η, ∀ j, (∀ i < j, orb (γ k s) i ∈ U) → DifferentiableAt ℂ (fun s => orb (γ k s) j) s := fun s hs j h => (orb_der b.oU h0U (hγd s hs) h).differentiableAt
  set Ω : Set ℂ := {s | s ∈ ball (0 : ℂ) η ∧ Up Q (γ k s) S} with hΩ
  set w := orb (γ k t) S with hw
  have hΩo : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨s1, s2⟩
    have h2 : ∀ j ∈ Finset.range S, ∀ᶠ s' in 𝓝 s, orb (γ k s') j ∈ cs (fn (γ k s')) U Q := fun j hj => by
      have hj' := Finset.mem_range.1 hj
      have c1 := (hod s s1 j fun i hi => csU _ (s2 i (hi.trans hj'))).continuousAt
      exact ((hγd s s1).continuousAt.prodMk c1).eventually (cs_near b.oU b.oQ (k1 s s1).1.1 (s2 j hj'))
    filter_upwards [isOpen_ball.mem_nhds s1, (Filter.eventually_all_finset _).2 h2] with s' s3 s4 using ⟨s3, fun j hj => s4 j (Finset.mem_range.2 hj)⟩
  have hF : DifferentiableOn ℂ (fun s => orb (γ k s) S) Ω := fun s hs => (hod s hs.1 S fun i hi => csU _ (hs.2 i hi)).differentiableWithinAt
  have ht' : t ∈ ball (0 : ℂ) η := ball_subset_ball (by linarith) ht
  have hbP : closedBall w r₁ ⊆ P := (closedBall_subset_closedBall hrr).trans hPt
  have hcl : ∀ s ∈ ball (0 : ℂ) η, s ∈ closure (Ω ∩ (fun s => orb (γ k s) S) ⁻¹' ball w r₁) → s ∈ Ω := fun s hs hsc => by
    have key : ∀ j ≤ S, (∀ i < j, orb (γ k s) i ∈ cs (fn (γ k s)) U Q) ∧ (j < S → orb (γ k s) j ∈ T) ∧ (j = S → orb (γ k s) j ∈ closedBall w r₁) := fun j => by
      induction j with
      | zero =>
        intro _
        have c1 := (hod s hs 0 fun i hi => absurd hi (Nat.not_lt_zero _)).continuousAt.continuousWithinAt (s := Ω ∩ (fun s => orb (γ k s) S) ⁻¹' ball w r₁)
        refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun h => ?_, fun h => ?_⟩
        · exact b.cT.isClosed.closure_subset (c1.mem_closure hsc fun s' hs' => hUT s' hs'.1.1 (hs'.1.2 0 h))
        · exact isClosed_closedBall.closure_subset (c1.mem_closure hsc fun s' hs' => by have := ball_subset_closedBall hs'.2; rwa [← h] at this)
      | succ j ih =>
        intro hj
        obtain ⟨i1, i2, -⟩ := ih (by omega)
        have i3 := i2 (by omega)
        have i4 : ∀ i < j + 1, orb (γ k s) i ∈ U := fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          · exact csU _ (i1 i h)
          · exact b.sub (b.TQ i3)
        have c1 := (hod s hs (j + 1) i4).continuousAt.continuousWithinAt (s := Ω ∩ (fun s => orb (γ k s) S) ⁻¹' ball w r₁)
        have i5 : j + 1 < S → orb (γ k s) (j + 1) ∈ T := fun h => b.cT.isClosed.closure_subset (c1.mem_closure hsc fun s' hs' => hUT s' hs'.1.1 (hs'.1.2 _ h))
        have i6 : j + 1 = S → orb (γ k s) (j + 1) ∈ closedBall w r₁ := fun h => isClosed_closedBall.closure_subset (c1.mem_closure hsc fun s' hs' => by have := ball_subset_closedBall hs'.2; rwa [← h] at this)
        refine ⟨fun i hi => ?_, i5, i6⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact i1 i h
        · refine (k1 s hs).1.1.self_of_nhds.full _ i3 ?_
          rw [← orb_succ]
          rcases hj.lt_or_eq with h | h
          · exact b.TQ (i5 h)
          · exact (hPQ (hbP (i6 h))).1
    exact ⟨hs, (key S le_rfl).1⟩
  obtain ⟨ψ, p1, p2, p3⟩ := inv_br hΩo hF (d := t) (w := w) ⟨ht', hS⟩ rfl r0 one_pos (fun u hu hur => (k1 u hu.1).2.1 S hu.2 (hbP (ball_subset_closedBall hur))) fun u hu huc => by
    refine hcl u ?_ huc
    rw [mem_closedBall, dist_eq_norm, div_one] at hu
    rw [mem_ball_zero_iff] at ht ⊢
    have := norm_sub_norm_le u t
    linarith
  have p4 : ∀ u ∈ ball w r₁, u ∉ Kf (fn (γ k (ψ u))) (cs (fn (γ k (ψ u))) U Q) := fun u hu => (k1 _ (p3 u hu).1.1).1.2 u (hbP (ball_subset_closedBall hu))
  have p5 : ∀ u ∈ ball w r₁, 0 ∉ Kf (fn (γ k (ψ u))) (cs (fn (γ k (ψ u))) U Q) := fun u hu h => by
    refine p4 u hu ?_
    have h2 : ∀ j, (fn (γ k (ψ u)))^[j] 0 ∈ Kf (fn (γ k (ψ u))) (cs (fn (γ k (ψ u))) U Q) := fun j m => by rw [← iterate_add_apply]; exact h _
    have h3 : orb (γ k (ψ u)) S ∈ Kf (fn (γ k (ψ u))) (cs (fn (γ k (ψ u))) U Q) := h2 (S + 1)
    rwa [show orb (γ k (ψ u)) S = u from (p3 u hu).2.2] at h3
  refine ⟨ψ, p1, p2, fun u hu => ⟨ball_subset_ball hηκ (p3 u hu).1.1, (p3 u hu).1.2, (p3 u hu).2.2, fun h => p5 u hu ((k1 _ (p3 u hu).1.1).2.2 h)⟩, fun u hu => ?_⟩
  have pi : InjOn ψ (ball w r₁) := fun u hu v hv e => by rw [← (p3 u hu).2.2, ← (p3 v hv).2.2]; simp only [e]
  obtain ⟨q1, q2⟩ := Two.koebe_disk r0 p1 pi
  have q3 := q2 (1 / 10) (by norm_num) u (by linarith)
  rw [p2] at q1 q3
  have q4 : r₁ * ‖deriv ψ w‖ / 4 ≤ ‖t‖ := by
    by_contra! h
    obtain ⟨v, hv, h2⟩ := q1 (show (0 : ℂ) ∈ ball t _ by rw [mem_ball, dist_eq_norm, zero_sub, norm_neg]; exact h)
    refine p5 v hv ?_
    rw [h2]; exact k3
  have q5 : r₁ * ‖deriv ψ w‖ * (1 / 10) / (1 - 1 / 10) ^ 2 ≤ ‖t‖ := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [norm_nonneg t]
  have := norm_sub_norm_le (ψ u) t
  linarith

/-! ## 3. Moving the point of the critical orbit -/

/-- chains with `J` steps lead from `a k` to parameters near `0` whose critical orbits come near `q` -/
def St (l : Filter ℕ) (Q : Set ℂ) (γ : ℕ → ℂ → Tan U) (C : ℕ → ℂ → ℂ) (E : ℕ → Set ℂ) (a : ℕ → ℂ) (J : ℕ) (q : ℂ) : Prop :=
  ∀ ρ > 0, ∀ η > 0, ∀ᶠ k in l, ∃ t ∈ ball (0 : ℂ) η, ∃ S, Up Q (γ k t) S ∧ orb (γ k t) S ∈ ball q ρ ∧ Hops (E k) J (a k) (C k t)

lemma Sys.oQK (A : Sys l Q T h₀ κ γ C E) : IsOpen (Q \ Kf (fn h₀) (cs (fn h₀) U Q)) := A.bs.oQ.sdiff A.bs.good.self_of_nhds.ql.isCompact_Kf.isClosed

/-- **one step of the chain** -/
lemma Sys.st (A : Sys l Q T h₀ κ γ C E) {a : ℕ → ℂ} {p : ℂ} (hp : p ∈ Q \ Kf (fn h₀) (cs (fn h₀) U Q)) : ∃ s > 0, ∀ q ∈ ball p s, ∀ q' ∈ ball p s, ∀ J, St l Q γ C E a J q → St l Q γ C E a (J + 1) q' := by
  obtain ⟨R, hR, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (A.oQK.mem_nhds hp)
  obtain ⟨r₁, r0, η₁, hη₁, h2⟩ := A.br (isCompact_closedBall p R) h1 (r := R / 3) (by positivity)
  refine ⟨min (R / 3) (r₁ / 40), by positivity, fun q hq q' hq' J H ρ hρ η hη => ?_⟩
  have s1 := min_le_left (R / 3) (r₁ / 40)
  have s2 := min_le_right (R / 3) (r₁ / 40)
  rw [mem_ball_iff_norm] at hq hq'
  filter_upwards [h2, A.dC, A.iC, H (min (R / 3) (r₁ / 40)) (by positivity) (min η₁ (η / 2)) (by positivity)] with k k1 k2 k3 ⟨t, ht, S, hS, ho, hc⟩
  rw [mem_ball_iff_norm] at ho
  have ht1 := ball_subset_ball (min_le_left _ _) ht
  have ht2 := mem_ball_zero_iff.1 (ball_subset_ball (min_le_right _ _) ht)
  have n1 := norm_sub_le_norm_sub_add_norm_sub (orb (γ k t) S) q p
  obtain ⟨ψ, p1, p2, p3, p4⟩ := k1 t ht1 S hS (closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith))
  set w := orb (γ k t) S with hw
  have n2 : ‖q' - w‖ ≤ r₁ / 10 := by
    have n3 := norm_sub_le_norm_sub_add_norm_sub q' p w
    rw [norm_sub_rev p w] at n3
    linarith
  have n4 : q' ∈ ball w r₁ := by rw [mem_ball_iff_norm]; linarith
  have pi : InjOn ψ (ball w r₁) := fun u hu v hv e => by rw [← (p3 u hu).2.2.1, ← (p3 v hv).2.2.1]; simp only [e]
  have pm : MapsTo ψ (ball w r₁) (ball 0 κ) := fun u hu => (p3 u hu).1
  obtain ⟨σ, hσ, c1, c2⟩ := koebe_step (φ := fun u => C k (ψ u)) r0 (k2.comp p1 pm) (k3.comp pi pm) (fun u hu => (p3 u hu).2.2.2) n2
  simp only [p2] at c1 c2
  refine ⟨ψ q', by rw [mem_ball_zero_iff]; linarith [p4 q' n2], S, (p3 q' n4).2.1, ?_, hc.step hσ c1 c2⟩
  rw [(p3 q' n4).2.2.1]; exact mem_ball_self hρ

/-- **chains to all places** -/
theorem Sys.go (A : Sys l Q T h₀ κ γ C E) {a : ℕ → ℂ} {q q' : ℂ} (hq : q ∈ Q \ Kf (fn h₀) (cs (fn h₀) U Q)) (hq' : q' ∈ Q \ Kf (fn h₀) (cs (fn h₀) U Q)) {J : ℕ} (H : St l Q γ C E a J q) : ∃ J', St l Q γ C E a J' q' := by
  refine A.conn.induction₂' (fun x y => ∀ J, St l Q γ C E a J x → ∃ J', St l Q γ C E a J' y) (fun x hx => ?_) (fun x y z _ _ _ h1 h2 J h => ?_) hq hq' J H
  · obtain ⟨s, hs, h⟩ := A.st (a := a) hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hs)] with y hy
    exact ⟨fun J h1 => ⟨_, h x (mem_ball_self hs) y hy J h1⟩, fun J h1 => ⟨_, h y hy x (mem_ball_self hs) J h1⟩⟩
  · obtain ⟨J', h'⟩ := h1 J h
    exact h2 J' h'

lemma ev_choice {α β : Type*} [Nonempty β] {F : Filter α} {p : α → β → Prop} (h : ∀ᶠ x in F, ∃ y, p x y) : ∃ f : α → β, ∀ᶠ x in F, p x (f x) := by
  classical
  exact ⟨fun x => if hx : ∃ y, p x y then hx.choose else Classical.arbitrary β, h.mono fun x hx => by simp only [dif_pos hx]; exact hx.choose_spec⟩

/-- **parameters with an escaping critical orbit are joined by chains of bounded length to parameters whose critical orbits hit the zeros of a family of functions**, for example the preimages of `0` of another map -/
theorem Sys.reach [l.NeBot] {l' : Ultrafilter ℕ} (hl : l = l') (A : Sys l Q T h₀ κ γ C E) {t : ℕ → ℂ} (ht : Tendsto t l (𝓝 0)) (h0 : ∀ᶠ k in l, 0 ∉ Kf (fn (γ k (t k))) (cs (fn (γ k (t k))) U Q))
    {r₀ : ℂ} (hr₀ : r₀ ∈ Q \ Kf (fn h₀) (cs (fn h₀) U Q)) {Z : ℕ → ℂ → ℂ → ℂ} {Z₀ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (z1 : DifferentiableOn ℂ Z₀ (ball r₀ ρ))
    (z2 : ∀ w ∈ ball r₀ ρ, Tendsto (fun q : (ℕ × ℂ) × ℂ => Z q.1.1 q.1.2 q.2) ((l ×ˢ 𝓝 0) ×ˢ 𝓝 w) (𝓝 (Z₀ w))) (z3 : ∃ η > 0, ∀ᶠ k in l, DifferentiableOn ℂ (fun p : ℂ × ℂ => Z k p.1 p.2) (ball 0 η ×ˢ ball r₀ ρ))
    (z4 : Z₀ r₀ = 0) (z5 : ¬ ∀ᶠ w in 𝓝 r₀, Z₀ w = 0) :
    ∃ J, ∀ ρ' > 0, ∀ η > 0, ∀ᶠ k in l, ∃ t' ∈ ball (0 : ℂ) η, ∃ S, Up Q (γ k t') S ∧ orb (γ k t') S ∈ ball r₀ ρ' ∧ Z k t' (orb (γ k t') S) = 0 ∧ Hops (E k) J (C k (t k)) (C k t') := by
  -- the first state
  obtain ⟨P, hP, hPQ, h1⟩ := last_pt A.bs
  have hγ : Tendsto (fun k => γ k (t k)) l (𝓝 h₀) := A.lim.comp (tendsto_id.prodMk ht)
  have h2 : ∀ᶠ k in l, ∃ S, Up Q (γ k (t k)) S ∧ orb (γ k (t k)) S ∈ P := by filter_upwards [hγ.eventually h1, h0] with k k1 k2 using k1 k2
  obtain ⟨S, hS⟩ := h2.choice
  obtain ⟨q, hq, h3⟩ : ∃ q ∈ P, Tendsto (fun k => orb (γ k (t k)) (S k)) l (𝓝 q) := by
    subst hl
    exact hP.ultrafilter_le_nhds (l'.map fun k => orb (γ k (t k)) (S k)) (le_principal_iff.2 (hS.mono fun k hk => hk.2))
  have h4 : St l Q γ C E (fun k => C k (t k)) 0 q := fun ρ hρ η hη => by
    filter_upwards [hS, h3.eventually_mem (ball_mem_nhds q hρ), ht.eventually_mem (ball_mem_nhds 0 hη)] with k k1 k2 k3 using ⟨t k, k3, S k, k1.1, k2, .refl _⟩
  obtain ⟨J, h5⟩ := A.go (hPQ hq) hr₀ h4
  refine ⟨J + 1, fun ρ' hρ' η hη => ?_⟩
  -- the last step
  obtain ⟨R, hR, g1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (A.oQK.mem_nhds hr₀)
  obtain ⟨r₁, r0, η₁, hη₁, g2⟩ := A.br (isCompact_closedBall r₀ R) g1 (r := R / 3) (by positivity)
  obtain ⟨η₂, hη₂, z3⟩ := z3
  set s := min (min (R / 3) (r₁ / 40)) ρ with hs
  have s0 : 0 < s := by positivity
  have s1 : s ≤ R / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have s2 : s ≤ r₁ / 40 := (min_le_left _ _).trans (min_le_right _ _)
  have s3 : s ≤ ρ := min_le_right _ _
  set X : Set (ℕ × ℂ × ℕ) := {x | Up Q (γ x.1 x.2.1) x.2.2 ∧ orb (γ x.1 x.2.1) x.2.2 ∈ ball r₀ s} with hX
  set 𝓕 : Filter (ℕ × ℂ × ℕ) := (l ×ˢ 𝓝 (0 : ℂ) ×ˢ (⊤ : Filter ℕ)) ⊓ 𝓟 X with h𝓕
  have f1 : Tendsto (fun x : ℕ × ℂ × ℕ => x.1) 𝓕 l := tendsto_fst.mono_left inf_le_left
  have f2 : Tendsto (fun x : ℕ × ℂ × ℕ => x.2.1) 𝓕 (𝓝 0) := (tendsto_fst.comp tendsto_snd).mono_left inf_le_left
  have f3 : ∀ᶠ x in 𝓕, x ∈ X := mem_inf_of_right (mem_principal_self X)
  have f4 : ∀ᶠ x in 𝓕, ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball (orb (γ x.1 x.2.1) x.2.2) r₁) ∧ ψ (orb (γ x.1 x.2.1) x.2.2) = x.2.1 ∧
      (∀ u ∈ ball (orb (γ x.1 x.2.1) x.2.2) r₁, ψ u ∈ ball 0 κ ∧ Up Q (γ x.1 (ψ u)) x.2.2 ∧ orb (γ x.1 (ψ u)) x.2.2 = u ∧ C x.1 (ψ u) ∉ E x.1) ∧ ∀ u, ‖u - orb (γ x.1 x.2.1) x.2.2‖ ≤ r₁ / 10 → ‖ψ u‖ ≤ 2 * ‖x.2.1‖ := by
    filter_upwards [f1.eventually g2, f2.eventually_mem (ball_mem_nhds 0 hη₁), f3] with x x1 x2 x3
    refine x1 _ x2 _ x3.1 (closedBall_subset_closedBall' ?_)
    have := mem_ball.1 x3.2; linarith
  obtain ⟨ψ, f5⟩ := ev_choice f4
  have f6 : ∀ᶠ x in 𝓕, ∀ u ∈ ball r₀ s, ‖u - orb (γ x.1 x.2.1) x.2.2‖ ≤ r₁ / 10 := f3.mono fun x hx u hu => by
    have n1 := norm_sub_le_norm_sub_add_norm_sub u r₀ (orb (γ x.1 x.2.1) x.2.2)
    have n2 := mem_ball_iff_norm.1 hx.2
    rw [norm_sub_rev] at n2
    have n3 := mem_ball_iff_norm.1 hu
    linarith
  have f7 : ∀ w ∈ ball r₀ s, Tendsto (fun x : (ℕ × ℂ × ℕ) × ℂ => ψ x.1 x.2) (𝓕 ×ˢ 𝓝 w) (𝓝 0) := fun w hw => by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun x : (ℕ × ℂ × ℕ) × ℂ => 2 * ‖x.1.2.1‖) (𝓕 ×ˢ 𝓝 w) (𝓝 0) by simpa using ((f2.comp tendsto_fst).norm.const_mul 2))
    filter_upwards [(f5.and f6).prod_inl _, (show ∀ᶠ u in 𝓝 w, u ∈ ball r₀ s from isOpen_ball.mem_nhds hw).prod_inr _] with x x1 x2
    exact x1.1.2.2.2 _ (x1.2 _ x2)
  have f8 : ∀ᶠ x in 𝓕, ∀ u ∈ ball r₀ s, u ∈ ball (orb (γ x.1 x.2.1) x.2.2) r₁ := f6.mono fun x hx u hu => by rw [mem_ball_iff_norm]; linarith [hx u hu]
  have f9 : ∀ᶠ x in 𝓕, ∀ u ∈ ball r₀ s, ‖ψ x u‖ < min η η₂ := by
    filter_upwards [f5, f6, f2.eventually_mem (ball_mem_nhds 0 (show 0 < min η η₂ / 2 by positivity))] with x x1 x2 x3 u hu
    have := x1.2.2.2 _ (x2 u hu)
    rw [mem_ball_zero_iff] at x3
    linarith
  have key := hurwitz (l := 𝓕) (F := fun x w => Z x.1 (ψ x w) w) (g := Z₀) (t₀ := r₀) s0 (by
    filter_upwards [f5, f8, f9, f1.eventually z3] with x x1 x2 x3 x4
    have x5 : DifferentiableOn ℂ (fun w => (ψ x w, w)) (ball r₀ s) := (x1.1.mono x2).prodMk differentiableOn_id
    exact x4.comp x5 fun u hu => ⟨mem_ball_zero_iff.2 ((x3 u hu).trans_le (min_le_right _ _)), ball_subset_ball s3 hu⟩) (fun w hw =>
    (z2 w (ball_subset_ball s3 hw)).comp (((f1.comp tendsto_fst).prodMk (f7 w hw)).prodMk tendsto_snd)) (z1.mono (ball_subset_ball s3)) z4 z5 (ε := min s ρ') (by positivity)
  have k0 : ∀ᶠ x in 𝓕, (∃ w ∈ ball r₀ (min s ρ'), Z x.1 (ψ x w) w = 0) ∧ (∀ u ∈ ball r₀ s, u ∈ ball (orb (γ x.1 x.2.1) x.2.2) r₁ ∧ ‖ψ x u‖ < min η η₂ ∧ ‖u - orb (γ x.1 x.2.1) x.2.2‖ ≤ r₁ / 10) ∧ DifferentiableOn ℂ (ψ x) (ball (orb (γ x.1 x.2.1) x.2.2) r₁) ∧
      ψ x (orb (γ x.1 x.2.1) x.2.2) = x.2.1 ∧ ∀ u ∈ ball (orb (γ x.1 x.2.1) x.2.2) r₁, ψ x u ∈ ball 0 κ ∧ Up Q (γ x.1 (ψ x u)) x.2.2 ∧ orb (γ x.1 (ψ x u)) x.2.2 = u ∧ C x.1 (ψ x u) ∉ E x.1 := by
    filter_upwards [key, f8, f9, f6, f5] with x x1 x2 x3 x4 x5 using ⟨x1, fun u hu => ⟨x2 u hu, x3 u hu, x4 u hu⟩, x5.1, x5.2.1, x5.2.2.1⟩
  rw [h𝓕, eventually_inf_principal, eventually_prod_iff] at k0
  obtain ⟨X₁, m1, X₂, m2, m3⟩ := k0
  obtain ⟨X₃, m4, X₄, m5, m6⟩ := eventually_prod_iff.1 m2
  obtain ⟨η₃, hη₃, m7⟩ := Metric.eventually_nhds_iff_ball.1 m4
  rw [eventually_top] at m5
  filter_upwards [m1, A.dC, A.iC, h5 s s0 η₃ hη₃] with k k1 k2 k3 ⟨t', ht', S', hS', ho, hc⟩
  obtain ⟨⟨w, w1, w2⟩, w3, w4, w5, w6⟩ := m3 k1 (m6 (m7 t' ht') (m5 S')) ⟨hS', ho⟩
  dsimp only at w2 w3 w4 w5 w6
  obtain ⟨v1, v2, v3⟩ := w3 w (ball_subset_ball (min_le_left _ _) w1)
  obtain ⟨u1, u2, u3, u4⟩ := w6 w v1
  have pi : InjOn (ψ (k, t', S')) (ball (orb (γ k t') S') r₁) := fun u hu v hv e => by rw [← (w6 u hu).2.2.1, ← (w6 v hv).2.2.1]; simp only [e]
  have pm : MapsTo (ψ (k, t', S')) (ball (orb (γ k t') S') r₁) (ball 0 κ) := fun u hu => (w6 u hu).1
  obtain ⟨σ, hσ, c1, c2⟩ := koebe_step (φ := fun u => C k (ψ (k, t', S') u)) r0 (k2.comp w4 pm) (k3.comp pi pm) (fun u hu => (w6 u hu).2.2.2) v3
  simp only [w5] at c1 c2
  exact ⟨ψ (k, t', S') w, mem_ball_zero_iff.2 (v2.trans_le (min_le_left _ _)), S', u2, by rw [u3]; exact ball_subset_ball (min_le_right _ _) w1, by rw [u3]; exact w2, hc.step hσ c1 c2⟩

end MLC.Ar
