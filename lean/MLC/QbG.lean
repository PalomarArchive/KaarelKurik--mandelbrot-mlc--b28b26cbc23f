module

public import MLC.QbE

@[expose] public section

/-! # Injectivity on the horseshoe, I: a quadratic-like map that is a root of an iterate

* `nest_sub`: if `g^P` and `e^P'` have the same germ at `0` and the source of `g` lies in the range of `e`, then the filled set of `g` lies in that of `e`, and the iterates agree near it (iterates of quadratic-like maps are proper);
* `exists_rt`: **if `g^P = e^P'` near the filled set of `g`, then `g` itself is an iterate of `e`.** Proof: `g(0) = e^r(0)` for a critical point of `g^P`; so `g` and `e^r`, which commute with the iterate, agree on the orbit of `0` under it, and this orbit accumulates;
* `renorm_tr`: **if `f` lies between `g` and `e`, and `g` is a simple renormalization of `e`, then `g` is a simple renormalization of `f`.** This excludes the renormalizations whose little sets cross. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lit MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Germs along a connected set -/

lemma germ_conn {K : Set ℂ} {f g : ℂ → ℂ} (hK : IsPreconnected K) (hf : ∀ z ∈ K, AnalyticAt ℂ f z) (hg : ∀ z ∈ K, AnalyticAt ℂ g z) {z₀ : ℂ} (h0 : z₀ ∈ K) (h : f =ᶠ[𝓝 z₀] g) : ∀ z ∈ K, f =ᶠ[𝓝 z] g := by
  have o1 : IsOpen {z | f =ᶠ[𝓝 z] g} := isOpen_iff_mem_nhds.2 fun z hz => eventually_eventually_nhds.2 hz
  have o2 : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ f =ᶠ[𝓝 w] g} := isOpen_iff_mem_nhds.2 fun z hz => eventually_eventually_nhds.2 hz
  refine hK.subset_left_of_subset_union o1 o2 (disjoint_left.2 fun z h1 h2 => h2.self_of_nhds h1) (fun z hz => ?_) ⟨z₀, h0, h⟩
  by_cases h1 : f =ᶠ[𝓝 z] g
  · exact .inl h1
  · right
    have h2 : ∀ᶠ w in 𝓝[≠] z, f w ≠ g w := not_frequently.1 fun h3 => h1 (((hf z hz).frequently_eq_iff_eventually_eq (hg z hz)).1 h3)
    filter_upwards [eventually_nhdsWithin_iff.1 h2] with w hw h3
    by_cases h4 : w = z
    · rw [h4] at h3; exact h1 h3
    · exact hw h4 h3.self_of_nhds

/-- analytic maps that agree on an injective convergent sequence have the same germ -/
lemma germ_seq {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 z)) (hi : ∃ᶠ n in atTop, u n ≠ z) (h : ∀ n, f (u n) = g (u n)) : f =ᶠ[𝓝 z] g := by
  refine (hf.frequently_eq_iff_eventually_eq hg).1 fun h1 => ?_
  obtain ⟨n, h2, h3⟩ := (hi.and_eventually (hu.eventually (eventually_nhdsWithin_iff.1 h1))).exists
  exact h3 h2 (h n)

/-! ## 2. Quadratic-like maps -/

lemma an_iter {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) {z : ℂ} : ∀ n, (∀ k < n, g^[k] z ∈ U) → AnalyticAt ℂ g^[n] z
  | 0, _ => analyticAt_id
  | n + 1, h => by
    rw [iterate_succ']
    exact ((hg.analyticOnNhd hU) _ (h n n.lt_succ_self)).comp (an_iter hU hg n fun k hk => h k (hk.trans n.lt_succ_self))

/-- `0` is the only critical point -/
lemma ql_crit {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) {z : ℂ} (hz : z ∈ U) (hd : deriv g z = 0) : z = 0 := by
  have hUo := h.isOpen
  have hg := h.diff
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ ball (0 : ℂ) 1, ψ t = z := by rwa [← h1.image] at hz
  have d1 := (h1.diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  have d2 : HasDerivAt (fun s => g (ψ s)) (deriv g (ψ t) * deriv ψ t) t := (hg.differentiableAt (hUo.mem_nhds hz)).hasDerivAt.comp t d1
  have d3 : HasDerivAt (fun s => φ (s ^ 2)) (deriv φ (t ^ 2) * (2 * t)) t := by
    have h6 : HasDerivAt (fun s : ℂ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact HasDerivAt.comp (h := fun s : ℂ => s ^ 2) t (h2.diff.differentiableAt (isOpen_ball.mem_nhds (sq_mem_ball ht))).hasDerivAt h6
  have d4 := (d2.congr_of_eventuallyEq (f₁ := fun s => φ (s ^ 2)) (by filter_upwards [isOpen_ball.mem_nhds ht] with s hs using (h3 s hs).symm)).unique d3
  rw [hd, zero_mul] at d4
  have h7 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h2.diff h2.inj (sq_mem_ball ht)
  have h8 : t = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 d4.symm).resolve_left h7)).resolve_left two_ne_zero
  rw [h8, h1.zero]

/-- a critical point of an iterate comes to `0` -/
lemma iter_crit {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) {z : ℂ} : ∀ n, (∀ k < n, g^[k] z ∈ U) → deriv g^[n] z = 0 → ∃ k < n, g^[k] z = 0
  | 0, _, hd => by rw [iterate_zero, deriv_id] at hd; exact (one_ne_zero hd).elim
  | n + 1, hk, hd => by
    have h1 := (h.diff.differentiableAt (h.isOpen.mem_nhds (hk n n.lt_succ_self))).hasDerivAt
    have h2 := (an_iter h.isOpen h.diff n fun k hk' => hk k (hk'.trans n.lt_succ_self)).differentiableAt.hasDerivAt
    rw [iterate_succ', (h1.comp z h2).deriv] at hd
    rcases mul_eq_zero.1 hd with h3 | h3
    · exact ⟨n, n.lt_succ_self, ql_crit h (hk n n.lt_succ_self) h3⟩
    · obtain ⟨k, a, b⟩ := iter_crit h n (fun k hk' => hk k (hk'.trans n.lt_succ_self)) h3
      exact ⟨k, a.trans n.lt_succ_self, b⟩

lemma ql_surj {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) {v : ℂ} (hv : v ∈ Kf g U) : ∃ u ∈ Kf g U, g u = v := by
  obtain ⟨u, -, h1, -, h2, -⟩ := ql_roots h (h.subset (hv 0))
  refine ⟨u, fun n => ?_, h2⟩
  rcases n with _ | n
  · exact h1
  · rw [iterate_succ_apply, h2]; exact hv n

lemma ql_surj' {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) {v : ℂ} (hv : v ∈ Kf g U) (n : ℕ) : ∃ u ∈ Kf g U, g^[n] u = v := by
  induction n with
  | zero => exact ⟨v, hv, rfl⟩
  | succ n ih =>
    obtain ⟨u, hu, e⟩ := ih
    obtain ⟨w, hw, e'⟩ := ql_surj h hu
    exact ⟨w, hw, by rw [iterate_succ_apply, e', e]⟩

/-- **iterates of quadratic-like maps are proper** -/
lemma ql_lim {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) (P : ℕ) : ∀ {u : ℕ → ℂ} {z v : ℂ}, Tendsto u atTop (𝓝 z) → (∀ n, ∀ k < P, g^[k] (u n) ∈ U) → Tendsto (fun n => g^[P] (u n)) atTop (𝓝 v) → v ∈ V → ∀ k < P, g^[k] z ∈ U := by
  induction P with
  | zero => intro u z v _ _ _ _ k hk; omega
  | succ P ih =>
    intro u z v hu hs hl hv
    have hVo : IsOpen V := McL.QE.opV (e := 0) h
    obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds hv)
    have hc := McM.proper h (isCompact_closedBall v r) hrV
    have hev : ∀ᶠ n in atTop, g^[P] (u n) ∈ {z | z ∈ U ∧ g z ∈ closedBall v r} := by
      filter_upwards [hl.eventually (closedBall_mem_nhds v hr)] with n hn
      exact ⟨hs n P P.lt_succ_self, by rwa [iterate_succ_apply'] at hn⟩
    obtain ⟨w, hw, φ, hφ, hw'⟩ := hc.tendsto_subseq' hev.frequently
    have h1 := ih (hu.comp hφ.tendsto_atTop) (fun n k hk => hs (φ n) k (hk.trans P.lt_succ_self)) hw' (h.subset hw.1)
    have h2 : g^[P] z = w := tendsto_nhds_unique (((an_iter h.isOpen h.diff P h1).continuousAt.tendsto.comp hu).comp hφ.tendsto_atTop) hw'
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h3 | rfl
    · exact h1 k h3
    · rw [h2]; exact hw.1

/-! ## 3. Roots of iterates -/

/-- **nesting**: the iterates agree on the whole filled set -/
theorem nest_sub {g e : ℂ → ℂ} {U V U' V' : Set ℂ} (h : QL g U V) (h' : QL e U' V') (h0 : 0 ∈ Kf g U) (hK : IsPreconnected (Kf g U)) (h0' : 0 ∈ Kf e U') {P P' : ℕ} (hP' : 1 ≤ P') (he : g^[P] =ᶠ[𝓝 0] e^[P']) (hs : U ⊆ V') :
    Kf g U ⊆ Kf e U' ∧ ∀ w ∈ Kf g U, g^[P] =ᶠ[𝓝 w] e^[P'] := by
  set S : Set ℂ := {z | (∀ k ∈ Finset.range P', e^[k] z ∈ U') ∧ g^[P] =ᶠ[𝓝 z] e^[P']} with hS
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun z hz => by
    refine Filter.Eventually.and ((Finset.eventually_all _).2 fun k hk => ?_) (eventually_eventually_nhds.2 hz.2)
    exact (cts_iter h'.isOpen h'.diff.continuousOn k fun j hj => hz.1 j (Finset.mem_range.2 (hj.trans (Finset.mem_range.1 hk)))).eventually_mem (h'.isOpen.mem_nhds (hz.1 k hk))
  have key : Kf g U ⊆ S := by
    refine hK.subset_of_closure_inter_subset hSo ⟨0, h0, fun k _ => h0' k, he⟩ fun z hz => ?_
    obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 hz.1
    have a1 := an_iter h.isOpen h.diff P fun k _ => hz.2 k
    have h1 : ∀ k < P', e^[k] z ∈ U' := ql_lim h' P' hl (fun n k hk => (hu n).1 k (Finset.mem_range.2 hk)) ((a1.continuousAt.tendsto.comp hl).congr fun n => (hu n).2.self_of_nhds) (hs (hz.2 P))
    by_contra hcon
    refine hcon ⟨fun k hk => h1 k (Finset.mem_range.1 hk), germ_seq a1 (an_iter h'.isOpen h'.diff P' h1) hl (.of_forall fun n hn => hcon (hn ▸ hu n)) fun n => (hu n).2.self_of_nhds⟩
  have it : ∀ z ∈ Kf g U, ∀ j, e^[P' * j] z = g^[P * j] z := fun z hz j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.add_comm, Nat.add_comm (P * j), iterate_add_apply, iterate_add_apply, ih, (key (kf_iter hz _)).2.self_of_nhds]
  refine ⟨fun z hz n => ?_, fun w hw => (key hw).2⟩
  rw [← Nat.mod_add_div n P', iterate_add_apply, it z hz]
  exact (key (kf_iter hz _)).1 _ (Finset.mem_range.2 (Nat.mod_lt _ hP'))

/-- a quadratic-like map of an infinitely renormalizable class -/
structure Qc (g : ℂ → ℂ) (U : Set ℂ) (y : M) : Prop where
  ql : ∃ V, QL g U V
  cls : Cls y g U
  inf : (renPeriods (y : ℂ)).Infinite

/-- `g` is the `r`-th iterate of `e`, near its filled set -/
def Rt (r : ℕ) (g : ℂ → ℂ) (U : Set ℂ) (e : ℂ → ℂ) (W : Set ℂ) : Prop := Kf g U ⊆ Kf e W ∧ ∀ w ∈ Kf g U, g =ᶠ[𝓝 w] e^[r]

section
variable {f₁ g e : ℂ → ℂ} {U U₁ W : Set ℂ} {x x' y : M} {r n : ℕ}

lemma Qc.op (Q : Qc g U y) : IsOpen U := let ⟨_, h⟩ := Q.ql; h.isOpen
lemma Qc.diff (Q : Qc g U y) : DifferentiableOn ℂ g U := let ⟨_, h⟩ := Q.ql; h.diff
lemma Qc.cpt (Q : Qc g U y) : IsCompact (Kf g U) := let ⟨_, h⟩ := Q.ql; h.isCompact_Kf
lemma Qc.an (Q : Qc g U y) {z : ℂ} (hz : z ∈ Kf g U) (n : ℕ) : AnalyticAt ℂ g^[n] z := an_iter Q.op Q.diff n fun k _ => hz k

lemma Qc.gl (Q : Qc g U y) : ∃ (H : ℂ ≃ₜ ℂ) (O : Set ℂ), Ly.Gl g U y H O := let ⟨_, h⟩ := Q.ql; Ly.glob h Q.cls

lemma gl_orb {H : ℂ ≃ₜ ℂ} {O : Set ℂ} (L : Ly.Gl g U y H O) {z : ℂ} (hz : z ∈ Kf g U) (n : ℕ) : H (g^[n] z) = (f (y : ℂ))^[n] (H z) := push_iter L.dyn n fun i _ => L.sub (kf_iter hz i)

/-- **the critical orbit is injective** -/
lemma Qc.aper (Q : Qc g U y) {m n : ℕ} (h : g^[m] 0 = g^[n] 0) : m = n := by
  obtain ⟨H, O, L⟩ := Q.gl
  have h1 : (f (y : ℂ))^[m] 0 = (f (y : ℂ))^[n] 0 := by
    have := congrArg H h
    rwa [gl_orb L Q.cls.1, gl_orb L Q.cls.1, L.zero] at this
  have key : ∀ m n : ℕ, m < n → (f (y : ℂ))^[m] 0 ≠ (f (y : ℂ))^[n] 0 := fun m n hmn h => by
    refine (Fbr.mcM81 Q.inf).2 m (n - m) (by omega) ?_
    change (f (y : ℂ))^[n - m] ((f (y : ℂ))^[m] 0) = (f (y : ℂ))^[m] 0
    rw [← iterate_add_apply, Nat.sub_add_cancel hmn.le, h]
  rcases lt_trichotomy m n with h2 | h2 | h2
  exacts [(key _ _ h2 h1).elim, h2, (key _ _ h2 h1.symm).elim]

lemma Rt.iter (Q : Qc g U y) (R : Rt r g U e W) (j : ℕ) : ∀ w ∈ Kf g U, g^[j] =ᶠ[𝓝 w] e^[r * j] := by
  induction j with
  | zero => exact fun w _ => EventuallyEq.rfl
  | succ j ih =>
    intro w hw
    filter_upwards [ih w hw, (Q.an hw j).continuousAt.eventually (R.2 _ (kf_iter hw j))] with z z1 z2
    rw [iterate_succ_apply', z2, z1, Nat.mul_succ, Nat.add_comm, iterate_add_apply]

lemma Rt.pt (Q : Qc g U y) (R : Rt r g U e W) (j : ℕ) {w : ℂ} (hw : w ∈ Kf g U) : g^[j] w = e^[r * j] w := (R.iter Q j w hw).self_of_nhds

lemma Rt.trans (Q₁ : Qc f₁ U₁ x) (R : Rt r g U f₁ U₁) (R' : Rt n f₁ U₁ e W) : Rt (n * r) g U e W :=
  ⟨R.1.trans R'.1, fun w hw => (R.2 w hw).trans (R'.iter Q₁ r w (R.1 hw))⟩

lemma Rt.refl (g : ℂ → ℂ) (U : Set ℂ) : Rt 1 g U g U := ⟨subset_rfl, fun _ _ => EventuallyEq.rfl⟩

/-- **A map with an iterate in common is an iterate.** -/
theorem exists_rt (Q : Qc g U y) (Q' : Qc e W x) {P P' : ℕ} (hP : 1 ≤ P) (hK : Kf g U ⊆ Kf e W) (he : ∀ w ∈ Kf g U, g^[P] =ᶠ[𝓝 w] e^[P']) : ∃ r, 1 ≤ r ∧ r * P = P' ∧ Rt r g U e W := by
  obtain ⟨V, hQ⟩ := Q.ql
  obtain ⟨V', hQ'⟩ := Q'.ql
  have h0 := Q.cls.1
  -- the critical value of `g` is in the critical orbit of `e`
  obtain ⟨u, hu, e1⟩ := ql_surj' hQ h0 (P - 1)
  have hd : deriv g^[P] u = 0 := by
    have h1 := (hQ.diff.differentiableAt (hQ.isOpen.mem_nhds (h0 0))).hasDerivAt
    rw [iterate_zero_apply, ← e1] at h1
    have h2 := h1.comp u (Q.an hu (P - 1)).differentiableAt.hasDerivAt
    rw [← iterate_succ', show (P - 1).succ = P by omega] at h2
    rw [h2.deriv, e1, TnE.deriv_ql hQ, zero_mul]
  rw [(he u hu).deriv_eq] at hd
  obtain ⟨k, hk, e2⟩ := iter_crit hQ' P' (fun k _ => hK hu k) hd
  have hv : g 0 = e^[P' - k] 0 := by
    have h1 := (he u hu).self_of_nhds
    rw [show P = (P - 1) + 1 by omega, iterate_succ_apply', e1, show P' = (P' - k) + k by omega, iterate_add_apply, e2] at h1
    exact h1
  set r := P' - k
  -- the iterates on the filled set
  have it : ∀ w ∈ Kf g U, ∀ n, g^[P * n] w = e^[P' * n] w := fun w hw n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.add_comm, Nat.add_comm (P' * n), iterate_add_apply, iterate_add_apply, ← ih, (he _ (kf_iter hw _)).self_of_nhds]
  have hc : ∀ n, g (g^[P * n] 0) = e^[r] (g^[P * n] 0) := fun n => by
    rw [← iterate_succ_apply' g, iterate_succ_apply, it _ (Kf_maps h0), hv, it 0 h0, ← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
  obtain ⟨z, hz, φ, hφ, hl⟩ := Q.cpt.tendsto_subseq (x := fun n => g^[P * n] 0) fun n => kf_iter h0 _
  have hinj : ∀ {i j : ℕ}, g^[P * i] 0 = g^[P * j] 0 → i = j := fun h => Nat.eq_of_mul_eq_mul_left hP (Q.aper h)
  have hg : g =ᶠ[𝓝 z] e^[r] := by
    refine germ_seq (Q.an hz 1) (Q'.an (hK hz) r) hl (frequently_atTop.2 fun N => ?_) fun n => hc (φ n)
    by_contra! hcon
    exact (hφ.injective.ne (Nat.succ_ne_self N)) (hinj ((hcon (N + 1) (Nat.le_succ N)).trans (hcon N le_rfl).symm))
  have R : Rt r g U e W := ⟨hK, germ_conn Q.cls.2.1.isPreconnected (fun w hw => Q.an hw 1) (fun w hw => Q'.an (hK hw) r) hz hg⟩
  exact ⟨r, by omega, Q'.aper ((R.pt Q P h0).symm.trans (he 0 h0).self_of_nhds), R⟩

/-! ## 4. The polynomial -/

/-- the conjugacy carries the filled set of a root to a little set of the polynomial -/
theorem Rt.push (Q : Qc g U y) (Q' : Qc e W x) (R : Rt r g U e W) (hr : 1 ≤ r) {H : ℂ ≃ₜ ℂ} {O : Set ℂ} (L : Ly.Gl e W x H O) :
    Tun.Kn (x : ℂ) r = H '' Kf g U ∧ ∃ E F, QL (f (x : ℂ))^[r] E F ∧ Kf (f (x : ℂ))^[r] E = H '' Kf g U := by
  set N : Set ℂ := {z | (∀ i ∈ Finset.range r, e^[i] z ∈ O) ∧ g z = e^[r] z}
  have hN : Kf g U ⊆ interior N := fun w hw => by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.Eventually.and ((Finset.eventually_all _).2 fun i _ => ?_) (R.2 w hw)
    exact (Q'.an (R.1 hw) i).continuousAt.eventually_mem (L.openO.mem_nhds (L.sub (kf_iter (R.1 hw) i)))
  obtain ⟨V, hQ⟩ := Q.ql
  obtain ⟨E, F, h1, h2, h3, h4⟩ := ql_small hQ Q.cls.1 isOpen_interior hN
  have he : EqOn g e^[r] E := fun z hz => (interior_subset (h3 hz)).2
  obtain ⟨p1, p2⟩ := ql_push isOpen_univ H.continuous.continuousOn H.injective.injOn L.zero L.dyn hr (h1.congr he) (subset_univ _) fun z hz i hi => (interior_subset (h3 hz)).1 i (Finset.mem_range.2 hi)
  rw [← Kf_congr he, h4] at p2
  refine ⟨?_, _, _, p1, p2⟩
  rw [← p2]
  refine Tn.kn_of hr p1 ?_ ?_
  · rw [p2]; exact ⟨0, Q.cls.1, L.zero⟩
  · rw [p2]; exact Q.cls.2.1.image H H.continuous.continuousOn

/-- **A simple renormalization of `e` is one of each map between.** -/
theorem renorm_tr (Q : Qc g U y) (Q₁ : Qc f₁ U₁ x) (Q' : Qc e W x') (R : Rt r g U f₁ U₁) (R' : Rt n f₁ U₁ e W) (hr : 1 < r) (hn : 1 ≤ n) (hR : Renorm (x' : ℂ) (n * r)) : Renorm (x : ℂ) r := by
  obtain ⟨H, O, L⟩ := Q₁.gl
  obtain ⟨H', O', L'⟩ := Q'.gl
  have hnr : 1 ≤ n * r := Nat.mul_pos hn (by omega)
  obtain ⟨-, A, B, β, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5⟩ := hR
  have q : TopQL (x' : ℂ) (n * r) A B := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  have hAK : Kf (f (x' : ℂ))^[n * r] A = H' '' Kf g U := by
    rw [← Tn.kn_of hnr (ql_of_top ParaJ.riemann hnr q) (zero_mem_Kf ParaJ.riemann hnr q b1) b1]
    exact ((R.trans Q₁ R').push Q Q' hnr L').1
  change IsConnected (Kf (f (x' : ℂ))^[n * r] A) at b1
  change β ∈ Kf (f (x' : ℂ))^[n * r] A at b2
  change IsConnected (Kf (f (x' : ℂ))^[n * r] A \ {β}) at b4
  change ∀ i k, i < k → k < n * r → ∀ z ∈ (f (x' : ℂ))^[i] '' Kf (f (x' : ℂ))^[n * r] A ∩ (f (x' : ℂ))^[k] '' Kf (f (x' : ℂ))^[n * r] A, z = (f (x' : ℂ))^[i] β ∧ z = (f (x' : ℂ))^[k] β at b5
  rw [hAK] at b1 b2 b4 b5
  obtain ⟨β₀, hβ, rfl⟩ := b2
  obtain ⟨-, E, F, p1, p2⟩ := R.push Q Q₁ (by omega) L
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := topQL p1
  have hβ₁ := R.1 hβ
  -- orbits of points of the filled set in the three planes
  have o1 : ∀ w ∈ Kf g U, ∀ i, (f (x : ℂ))^[i] (H w) = H (f₁^[i] w) := fun w hw i => (gl_orb L (R.1 hw) i).symm
  have o2 : ∀ w ∈ Kf g U, ∀ i, (f (x' : ℂ))^[n * i] (H' w) = H' (f₁^[i] w) := fun w hw i => by rw [R'.pt Q₁ i (R.1 hw), gl_orb L' (R'.1 (R.1 hw))]
  refine ⟨hr, E, F, H β₀, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ?_⟩
  change IsConnected (Kf (f (x : ℂ))^[r] E) ∧ H β₀ ∈ Kf (f (x : ℂ))^[r] E ∧ (f (x : ℂ))^[r] (H β₀) = H β₀ ∧ IsConnected (Kf (f (x : ℂ))^[r] E \ {H β₀}) ∧
    ∀ i k, i < k → k < r → ∀ z ∈ (f (x : ℂ))^[i] '' Kf (f (x : ℂ))^[r] E ∩ (f (x : ℂ))^[k] '' Kf (f (x : ℂ))^[r] E, z = (f (x : ℂ))^[i] (H β₀) ∧ z = (f (x : ℂ))^[k] (H β₀)
  rw [p2]
  refine ⟨Q.cls.2.1.image H H.continuous.continuousOn, mem_image_of_mem H hβ, ?_, ?_, ?_⟩
  · rw [o1 _ hβ, H'.injective ((o2 _ hβ r).symm.trans b3)]
  · have h1 := b4.image H'.symm H'.symm.continuous.continuousOn
    rw [← image_singleton (f := H'), ← image_sdiff H'.injective, ← image_comp] at h1
    have h2 := h1.image H H.continuous.continuousOn
    rwa [show H'.symm ∘ H' = id from funext H'.symm_apply_apply, image_id, image_sdiff H.injective, image_singleton] at h2
  · rintro i k hik hk z ⟨⟨_, ⟨w, hw, rfl⟩, e1⟩, ⟨_, ⟨w', hw', rfl⟩, e2⟩⟩
    rw [o1 _ hw] at e1
    rw [o1 _ hw'] at e2
    have e3 : f₁^[i] w = f₁^[k] w' := H.injective (e1.trans e2.symm)
    obtain ⟨h1, h2⟩ := b5 (n * i) (n * k) (Nat.mul_lt_mul_of_pos_left hik hn) (Nat.mul_lt_mul_of_pos_left hk hn) (H' (f₁^[i] w))
      ⟨⟨_, mem_image_of_mem H' hw, o2 w hw i⟩, ⟨_, mem_image_of_mem H' hw', by rw [o2 w' hw' k, e3]⟩⟩
    rw [o2 _ hβ] at h1 h2
    rw [o1 _ hβ, o1 _ hβ, ← H'.injective h1, ← H'.injective h2]
    exact ⟨e1.symm, e1.symm⟩

end

end MLC.Ar
