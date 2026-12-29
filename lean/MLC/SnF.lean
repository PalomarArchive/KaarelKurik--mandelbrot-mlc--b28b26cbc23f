module

public import MLC.SnE
public import MLC.ArL

@[expose] public section

/-! # Escaping maps, III: the critical orbit moves fast

Let `h₀` be a map of a slice, of class `y₀ ∈ ∂M`.
* `dir_no`: there is a direction for which the first order equation has no solution; `tan_fo`: it has a solution for the directions tangent to the class; so (**`no_fo`**) it has none for the directions `u` transverse to the class;
* `orb h j`, `vel h e j`: the critical orbit of `fn h` and its velocity in the direction `e`; `orb_der`: the derivative along a curve;
* **`fast`**: for maps `h n → h₀` and directions `e n → u` transverse to the class, the velocities of the points of the critical orbits that come out near a point `w` off the filled Julia set are not bounded. -/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lg MLC.Ly NoWanderingDomains

variable {U Q T V V' N : Set ℂ} {h₀ e : Tan U} {y₀ : M} {g : ℂ → ℂ}

/-! ## 1. The first order equation is linear -/

lemma vel_add (e e' : Tan U) {z : ℂ} (hz : z ∈ closure U) : fn (e + e') z - z ^ 2 = (fn e z - z ^ 2) + (fn e' z - z ^ 2) := by
  rw [fn_of _ hz, fn_of _ hz, fn_of _ hz]
  change e.1 ⟨z, hz⟩ + e'.1 ⟨z, hz⟩ + z ^ 2 - z ^ 2 = _
  ring

lemma vel_smul (a : ℂ) (e : Tan U) {z : ℂ} (hz : z ∈ closure U) : fn (a • e) z - z ^ 2 = a * (fn e z - z ^ 2) := by
  rw [fn_of _ hz, fn_of _ hz]
  change a * e.1 ⟨z, hz⟩ + z ^ 2 - z ^ 2 = _
  ring

lemma Fo.mono {N' : Set ℂ} (h : Fo h₀ e N) (hN : N' ⊆ N) : Fo h₀ e N' := by
  obtain ⟨ω, B, R, h1, h2, h3, h4, h5⟩ := h
  exact ⟨ω, B, R, h1, h2, h3, h4.mono fun z hz h => hz (hN h), fun z hz => h5 z (hN hz)⟩

lemma Fo.add {e' : Tan U} (h : Fo h₀ e N) (h' : Fo h₀ e' N) (hN : N ⊆ U) : Fo h₀ (e + e') N := by
  obtain ⟨ω, B, R, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ω', B', R', h1', h2', h3', h4', h5'⟩ := h'
  have hc := cau_add (C := max B B') (R := max R R') h1 (fun z => (h2 z).trans (le_max_left _ _)) (fun z hz => h3 z ((le_max_left _ _).trans_lt hz)) h1' (fun z => (h2' z).trans (le_max_right _ _)) fun z hz => h3' z ((le_max_right _ _).trans_lt hz)
  refine ⟨fun z => ω z + ω' z, B + B', max R R', h1.add h1', fun z => (norm_add_le _ _).trans (add_le_add (h2 z) (h2' z)), fun z hz => by show ω z + ω' z = 0; rw [h3 z ((le_max_left _ _).trans_lt hz), h3' z ((le_max_right _ _).trans_lt hz), add_zero], ?_, fun z hz => ?_⟩
  · filter_upwards [h4, h4'] with z a1 a2 hz
    linear_combination a1 hz + a2 hz
  · rw [hc, hc, h5 z hz, h5' z hz, vel_add _ _ (subset_closure (hN hz))]; ring

lemma Fo.smul (a : ℂ) (h : Fo h₀ e N) (hN : N ⊆ U) : Fo h₀ (a • e) N := by
  obtain ⟨ω, B, R, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun z => a * ω z, ‖a‖ * B, R, h1.const_mul a, fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h2 z) (norm_nonneg _), fun z hz => by show a * ω z = 0; rw [h3 z hz, mul_zero], ?_, fun z hz => ?_⟩
  · filter_upwards [h4] with z a1 hz
    linear_combination a * a1 hz
  · rw [cau_mul, cau_mul, h5 z hz, vel_smul _ _ (subset_closure (hN hz))]; ring

/-! ## 2. Directions -/

/-- **a direction without a solution** -/
theorem dir_no (hy : (y₀ : ℂ) ∈ frontier M) (hQ : QL g V' V) (hn : Nrm g) (hC : Cls y₀ g V') : ∃ N₀ : Set ℂ, IsOpen N₀ ∧ Kf g V' ⊆ N₀ ∧ ∀ (U : Set ℂ) (h₀ : Tan U), IsOpen U → U ⊆ N₀ ∩ V' → Kf g V' ⊆ U → EqOn (fn h₀) g U →
    ∃ e : Tan U, ∀ N, IsOpen N → Kf g V' ⊆ N → N ⊆ U → ¬ Fo h₀ e N := by
  obtain ⟨N₀, hN₀, hKN₀, hdir⟩ := direction hy hQ hn hC
  refine ⟨N₀, hN₀, hKN₀, fun U h₀ hUo hU hKU he => ?_⟩
  obtain ⟨e, α, hα, ⟨Cα, hαg⟩, ⟨zα, hzα, hαz⟩, heq⟩ := hdir U hU hUo (hKU hC.1)
  have hUV : U ⊆ V' := hU.trans inter_subset_right
  refine ⟨e, fun N hN hKN hNU ⟨ω, B, R, h1, h2, h3, h4, h5⟩ => ?_⟩
  have hd : ∀ z ∈ N, deriv (fn h₀) z = deriv g z := fun z hz => Filter.EventuallyEq.deriv_eq (by filter_upwards [hUo.mem_nhds (hNU hz)] with w hw using he hw)
  obtain ⟨a, b, hab⟩ := fo_aff hy hQ hC hN hKN hNU (hNU.trans hUV) hα hαg heq h1 h2 h3 (h4.mono fun z hz hzN => by have := hz hzN; rwa [he (hNU hzN), hd z hzN] at this) fun z hz => by
    have := h5 z hz; rwa [he (hNU hz), hd z hz] at this
  obtain ⟨k1, k2⟩ := fin_aff hQ hn hC.1 hUo hUV hKU heq hab
  exact hαz (by rw [hab zα hzα, k1, k2]; ring)

lemma graph_self {ρ r : ℝ} {Λ : M → Tan U → ℂ} (hy : (y₀ : ℂ) ∈ frontier M) (G : Graph y₀ Q T h₀ e ρ r Λ) :
    AnalyticOnNhd ℂ (Λ y₀) (ball h₀ ρ) ∧ ∀ h ∈ ball h₀ ρ, ‖Λ y₀ h‖ < r ∧ ∀ l : ℂ, ‖l‖ ≤ r → (Cls y₀ (fn (h + l • e)) (cs (fn (h + l • e)) U Q) ↔ l = Λ y₀ h) := G.graph.self_of_nhdsWithin (.inl hy)

/-- **the directions tangent to the class have solutions** -/
theorem tan_fo {ρ r : ℝ} {Λ : M → Tan U → ℂ} (hy : (y₀ : ℂ) ∈ frontier M) (S : Slice y₀ U Q h₀) (G : Graph y₀ Q T h₀ e ρ r Λ) :
    ∃ N, IsOpen N ∧ Kf (fn h₀) (cs (fn h₀) U Q) ⊆ N ∧ N ⊆ U ∧ ∀ u : Tan U, Fo h₀ (u + (fderiv ℂ (Λ y₀) h₀ u) • e) N := by
  obtain ⟨N, R, C, d₀, hNo, hKN, hNU, hd₀, hcl⟩ := Dh.lyClose y₀ U Q h₀ S
  refine ⟨N, hNo, hKN, hNU, fun u => ?_⟩
  obtain ⟨W, hW⟩ := S.src
  obtain ⟨G1, G2⟩ := graph_self hy G
  have hb₀ : h₀ ∈ ball h₀ ρ := mem_ball_self G.hρ
  set F : ℂ → ℂ := fun s => Λ y₀ (h₀ + s • u) with hF
  have hF0 : F 0 = 0 := by
    have h1 := ((G2 h₀ hb₀).2 0 (by simpa using G.hr.le)).1 (by simpa using S.cls)
    simp only [hF, zero_smul, add_zero]; exact h1.symm
  have hline : HasDerivAt (fun s : ℂ => h₀ + s • u) u 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add h₀
  have hFd : HasDerivAt F (fderiv ℂ (Λ y₀) h₀ u) 0 := by
    have h1 : HasFDerivAt (Λ y₀) (fderiv ℂ (Λ y₀) h₀) (h₀ + (0 : ℂ) • u) := by rw [zero_smul, add_zero]; exact (G1 h₀ hb₀).differentiableAt.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℂ) hline
  set k : ℂ → Tan U := fun s => u + (F s / s) • e with hk
  have hkl : Tendsto k (𝓝[≠] 0) (𝓝 (u + (fderiv ℂ (Λ y₀) h₀ u) • e)) := by
    refine tendsto_const_nhds.add (Tendsto.smul_const ?_ e)
    refine (hasDerivAt_iff_tendsto_slope.1 hFd).congr fun s => ?_
    rw [slope_def_field, hF0, sub_zero, sub_zero]
  have hks : ∀ s : ℂ, s ≠ 0 → h₀ + s • k s = h₀ + s • u + F s • e := fun s hs => by
    rw [hk]; simp only; rw [smul_add, smul_smul, mul_div_cancel₀ _ hs, add_assoc]
  have hh : Tendsto (fun s : ℂ => h₀ + s • k s) (𝓝[≠] 0) (𝓝 h₀) := by
    have h1 : Tendsto (fun s : ℂ => s) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (h1.smul hkl)
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ h₀ + s • k s ∈ ball h₀ d₀ ∧ Cls y₀ (fn (h₀ + s • k s)) (cs (fn (h₀ + s • k s)) U Q) ∧ ‖k s‖ ≤ ‖u + (fderiv ℂ (Λ y₀) h₀ u) • e‖ + 1 := by
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), h₀ + s • u ∈ ball h₀ ρ := by
      have : Tendsto (fun s : ℂ => h₀ + s • u) (𝓝[≠] 0) (𝓝 h₀) := by simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact this.eventually_mem (ball_mem_nhds _ G.hρ)
    filter_upwards [self_mem_nhdsWithin, h1, hh.eventually_mem (ball_mem_nhds _ hd₀), hkl.norm.eventually_le_const (lt_add_one _)] with s a1 a2 a3 a4
    refine ⟨a1, a3, ?_, a4⟩
    rw [hks s a1]
    exact ((G2 _ a2).2 _ (G2 _ a2).1.le).2 rfl
  obtain ⟨s, hs, hp⟩ := exists_seq_forall_of_frequently hev.frequently
  have hs0 : Tendsto s atTop (𝓝 0) := hs.mono_right nhdsWithin_le_nhds
  choose b φ hφp hbb hbs hbi hbK hφd using fun n => hcl h₀ (mem_ball_self hd₀) (h₀ + s n • k (s n)) (hp n).2.1 y₀ S.cls (hp n).2.2.1
  have hB : ∀ n z, ‖(b n).μ z‖ ≤ |C| * (‖u + (fderiv ℂ (Λ y₀) h₀ u) • e‖ + 1) * ‖s n‖ := fun n z => by
    refine (hbb n z).trans ?_
    rw [add_sub_cancel_left, norm_smul]
    calc C * (‖s n‖ * ‖k (s n)‖) ≤ |C| * (‖s n‖ * ‖k (s n)‖) := by gcongr; exact le_abs_self C
      _ ≤ |C| * (‖s n‖ * (‖u + (fderiv ℂ (Λ y₀) h₀ u) • e‖ + 1)) := by gcongr; exact (hp n).2.2.2
      _ = _ := by ring
  obtain ⟨ω, ω1, ω2, ω3, ω4, ω5⟩ := seq_fo (g := fn h₀) (h := fun _ => h₀) (e := fun n => k (s n)) hW.isOpen subset_rfl hW hNo hNU (fun _ _ => rfl) tendsto_const_nhds (hkl.comp hs) (fun n => (hp n).1) hs0 hφp hB hbs hbi hφd
  exact ⟨ω, _, R, ω1, ω2, ω3, ω4, ω5⟩

lemma lin1 {E : Type*} [AddCommGroup E] [Module ℂ E] (u v : E) : u + v + (-1 : ℂ) • u = v := by rw [neg_one_smul]; abel

lemma lin2 {E : Type*} [AddCommGroup E] [Module ℂ E] (u v : E) (a : ℂ) : u + a • v + (-a) • v = u := by rw [neg_smul]; abel

/-- **the directions transverse to the class are not infinitesimally trivial** -/
theorem no_fo {V : Set ℂ} (hy : (y₀ : ℂ) ∈ frontier M) (hg : QL g V' V) (hn : Nrm g) (hc : Cls y₀ g V') : ∃ N₀ : Set ℂ, IsOpen N₀ ∧ Kf g V' ⊆ N₀ ∧ ∀ (U Q T : Set ℂ) (h₀ e : Tan U) (ρ r : ℝ) (Λ : M → Tan U → ℂ), Slice y₀ U Q h₀ → U ⊆ N₀ ∩ V' → EqOn (fn h₀) g U →
    Graph y₀ Q T h₀ e ρ r Λ → ∀ u, fderiv ℂ (Λ y₀) h₀ u ≠ 0 → ∀ N, IsOpen N → Kf (fn h₀) (cs (fn h₀) U Q) ⊆ N → N ⊆ U → ¬ Fo h₀ u N := by
  obtain ⟨N₁, a1, a2, a3⟩ := dir_no hy hg hn hc
  refine ⟨N₁, a1, a2, fun U Q T h₀ e ρ r Λ S hU he G u hu N hN hKN hNU h => ?_⟩
  obtain ⟨W, hW⟩ := S.src
  have hcU : cs (fn h₀) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have hK : Kf (fn h₀) (cs (fn h₀) U Q) = Kf g V' := by
    rw [Kf_congr (he.mono hcU)]
    exact McM.mcm511 _ _ _ _ _ hg (S.ql.congr (he.mono hcU)) fun z hz => (hU (hcU hz)).2
  rw [hK] at hKN
  obtain ⟨v, hv⟩ := a3 U h₀ hW.isOpen hU (hKN.trans hNU) he
  obtain ⟨N', n1, n2, n3, n4⟩ := tan_fo hy S G
  rw [hK] at n2
  have hN' : N ∩ N' ⊆ U := inter_subset_left.trans hNU
  obtain ⟨a, ha⟩ : ∃ a, fderiv ℂ (Λ y₀) h₀ u = a := ⟨_, rfl⟩
  -- the direction `e` has a solution
  have h1 : Fo h₀ e (N ∩ N') := by
    have h2 := ((n4 u).mono inter_subset_right).add ((h.mono inter_subset_left).smul (-1) hN') hN'
    rw [ha, lin1] at h2
    have h3 := h2.smul a⁻¹ hN'
    rwa [smul_smul, inv_mul_cancel₀ (ha ▸ hu), one_smul] at h3
  refine hv _ (hN.inter n1) (subset_inter hKN n2) hN' ?_
  obtain ⟨c, hc⟩ : ∃ c : ℂ, Fo h₀ (v + c • e) N' := ⟨_, n4 v⟩
  have h2 := (hc.mono inter_subset_right).add (h1.smul (-c) hN') hN'
  have h3 : v + c • e + (-c) • e = v := lin2 v e c
  exact h3 ▸ h2

/-! ## 3. The critical orbit and its velocity -/

/-- the critical orbit of the map `fn h`, from the critical value on -/
def orb (h : Tan U) (j : ℕ) : ℂ := (fn h)^[j + 1] 0

lemma orb_succ (h : Tan U) (j : ℕ) : orb h (j + 1) = fn h (orb h j) := Function.iterate_succ_apply' _ _ _

/-- its velocity in the direction `e` -/
def vel (h e : Tan U) : ℕ → ℂ
  | 0 => fn e 0 - 0 ^ 2
  | j + 1 => fn e (orb h j) - orb h j ^ 2 + deriv (fn h) (orb h j) * vel h e j

lemma eo_of {h : Tan U} (e : Tan U) {S : ℕ} (H : ∀ j < S, orb h j ∈ cs (fn h) U Q) : Eo Q h e S (orb h) (vel h e) :=
  ⟨rfl, fun j _ => orb_succ h j, H, rfl, fun _ _ => rfl⟩

/-- the derivative of the evaluation along a curve -/
lemma ev_curve (hU : IsOpen U) {γ : ℂ → Tan U} {t : ℂ} {z : ℂ → ℂ} (hγ : DifferentiableAt ℂ γ t) (hz : DifferentiableAt ℂ z t) (hzU : z t ∈ U) :
    HasDerivAt (fun s => fn (γ s) (z s)) (deriv (fn (γ t)) (z t) * deriv z t + (fn (deriv γ t) (z t) - z t ^ 2)) t := by
  have h1 := (joint hU (γ t) hzU).differentiableAt.hasFDerivAt
  have h2 := h1.comp_hasDerivAt (f := fun s => (γ s, z s)) t (hγ.hasDerivAt.prodMk hz.hasDerivAt)
  set L := fderiv ℂ (fun p : Tan U × ℂ => fn p.1 p.2) (γ t, z t)
  have h3 : L (0, deriv z t) = deriv (fn (γ t)) (z t) * deriv z t := by
    have a1 : HasDerivAt (fun u : ℂ => fn (γ t) u) (L (0, 1)) (z t) := h1.comp_hasDerivAt (f := fun u : ℂ => (γ t, u)) (z t) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    rw [show ((0 : Tan U), deriv z t) = deriv z t • ((0 : Tan U), (1 : ℂ)) by simp, L.map_smul, ← a1.deriv, smul_eq_mul, mul_comm]
  have h4 : L (deriv γ t, 0) = fn (deriv γ t) (z t) - z t ^ 2 := by
    have a0 : HasDerivAt (fun u : ℂ => γ t + u • deriv γ t) (deriv γ t) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (deriv γ t)).const_add (γ t)
    have h1' : HasFDerivAt (fun p : Tan U × ℂ => fn p.1 p.2) L (γ t + (0 : ℂ) • deriv γ t, z t) := by rw [zero_smul, add_zero]; exact h1
    have a1 := h1'.comp_hasDerivAt (f := fun u : ℂ => (γ t + u • deriv γ t, z t)) (0 : ℂ) (a0.prodMk (hasDerivAt_const _ _))
    have a2 : HasDerivAt (fun u : ℂ => fn (γ t) (z t) + u * (fn (deriv γ t) (z t) - z t ^ 2)) (fn (deriv γ t) (z t) - z t ^ 2) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (fn (deriv γ t) (z t) - z t ^ 2)).const_add (fn (γ t) (z t))
    refine a1.unique (a2.congr_of_eventuallyEq (.of_forall fun u => ?_))
    show fn (γ t + u • deriv γ t) (z t) = _
    rw [Ly.fn_line _ _ _ (subset_closure hzU)]
  have h5 : L (deriv γ t, deriv z t) = deriv (fn (γ t)) (z t) * deriv z t + (fn (deriv γ t) (z t) - z t ^ 2) := by
    rw [← h3, ← h4, ← L.map_add]; simp
  rw [← h5]; exact h2

/-- **the velocity is the derivative along a curve** -/
lemma orb_der (hU : IsOpen U) (h0 : 0 ∈ U) {γ : ℂ → Tan U} {t : ℂ} (hγ : DifferentiableAt ℂ γ t) : ∀ {j : ℕ}, (∀ i < j, orb (γ t) i ∈ U) → HasDerivAt (fun s => orb (γ s) j) (vel (γ t) (deriv γ t) j) t := fun {j} => by
  induction j with
  | zero => intro _; simpa [orb, vel] using ev_curve (z := fun _ => 0) hU hγ (differentiableAt_const _) h0
  | succ j ih =>
    intro h
    have h1 := ih fun i hi => h i (by omega)
    have h2 := ev_curve hU hγ h1.differentiableAt (h j (by omega))
    rw [h1.deriv, add_comm] at h2
    exact h2.congr_of_eventuallyEq (.of_forall fun s => orb_succ _ j)

/-- the derivative of the maps is continuous in both variables -/
lemma der_lim (hU : IsOpen U) {ι : Type*} {l : Filter ι} {h : ι → Tan U} {k : Tan U} {z : ι → ℂ} {a : ℂ} (hh : Tendsto h l (𝓝 k)) (hz : Tendsto z l (𝓝 a)) (ha : a ∈ U) :
    Tendsto (fun i => deriv (fn (h i)) (z i)) l (𝓝 (deriv (fn k) a)) := by
  have key : ∀ (k : Tan U) (a : ℂ), a ∈ U → deriv (fn k) a = fderiv ℂ (fun p : Tan U × ℂ => fn p.1 p.2) (k, a) (0, 1) := fun k a ha =>
    (HasFDerivAt.comp_hasDerivAt (f := fun u : ℂ => (k, u)) a (joint hU k ha).differentiableAt.hasFDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  have h1 : ContinuousAt (fun p : Tan U × ℂ => fderiv ℂ (fun p : Tan U × ℂ => fn p.1 p.2) p (0, 1)) (k, a) :=
    ((joint hU k ha).fderiv.continuousAt).clm_apply continuousAt_const
  rw [key k a ha]
  refine (h1.tendsto.comp (hh.prodMk_nhds hz)).congr' ?_
  filter_upwards [hz.eventually_mem (hU.mem_nhds ha)] with i hi
  exact (key _ _ hi).symm

/-! ## 4. Bounded velocities are impossible -/

/-- a map of a slice, whose critical point does not escape -/
structure Bse (U Q T : Set ℂ) (h₀ : Tan U) : Prop where
  oU : IsOpen U
  oQ : IsOpen Q
  sub : Q ⊆ U
  cT : IsCompact T
  TQ : T ⊆ Q
  good : ∀ᶠ h in 𝓝 h₀, Good U Q T h
  zer : 0 ∈ Kf (fn h₀) (cs (fn h₀) U Q)

lemma csU (h : Tan U) : cs (fn h) U Q ⊆ U := fun _ hz => (cs_subset _ _ _ hz).1

/-- there are maps near `h₀` and directions near `u` for which the critical orbit comes to points near `w` with bounded velocities -/
def Bq (Q : Set ℂ) (h₀ u : Tan U) (w : ℂ) : Prop := ∃ (B : ℝ) (h e : ℕ → Tan U) (S : ℕ → ℕ), Tendsto h atTop (𝓝 h₀) ∧ Tendsto e atTop (𝓝 u) ∧ (∀ n, ∀ j < S n, orb (h n) j ∈ cs (fn (h n)) U Q) ∧
  Tendsto (fun n => orb (h n) (S n)) atTop (𝓝 w) ∧ ∀ n, ‖vel (h n) (e n) (S n)‖ ≤ B

variable {u : Tan U}

lemma Bq.step (b : Bse U Q T h₀) {w : ℂ} (hw : w ∈ cs (fn h₀) U Q) (H : Bq Q h₀ u w) : Bq Q h₀ u (fn h₀ w) := by
  obtain ⟨B, h, e, S, t0, t0', t1, t2, t3⟩ := H
  have hwU := csU _ hw
  have G₀ := b.good.self_of_nhds
  have h1 : Tendsto (fun n => fn (h n) (orb (h n) (S n))) atTop (𝓝 (fn h₀ w)) := (joint b.oU h₀ hwU).continuousAt.tendsto.comp (t0.prodMk_nhds t2)
  have h2 : Tendsto (fun n => fn (e n) (orb (h n) (S n)) - orb (h n) (S n) ^ 2) atTop (𝓝 (fn u w - w ^ 2)) :=
    ((joint b.oU u hwU).continuousAt.tendsto.comp (t0'.prodMk_nhds t2)).sub (t2.pow 2)
  have h3 := der_lim b.oU t0 t2 hwU
  have h4 : ∀ᶠ n in atTop, orb (h n) (S n) ∈ cs (fn (h n)) U Q ∧ ‖deriv (fn (h n)) (orb (h n) (S n))‖ ≤ ‖deriv (fn h₀) w‖ + 1 ∧ ‖fn (e n) (orb (h n) (S n)) - orb (h n) (S n) ^ 2‖ ≤ ‖fn u w - w ^ 2‖ + 1 := by
    filter_upwards [t0.eventually b.good, t2.eventually_mem (G₀.ql.isOpen.mem_nhds hw), h1.eventually_mem (b.oQ.mem_nhds (cs_subset _ _ _ hw).2), h3.norm.eventually_le_const (lt_add_one _), h2.norm.eventually_le_const (lt_add_one _)] with n a1 a2 a3 a5 a6
      using ⟨a1.full _ (G₀.sub (subset_closure a2)) a3, a5, a6⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h4
  have hs := tendsto_add_atTop_nat N
  refine ⟨(‖fn u w - w ^ 2‖ + 1) + (‖deriv (fn h₀) w‖ + 1) * B, fun n => h (n + N), fun n => e (n + N), fun n => S (n + N) + 1, t0.comp hs, t0'.comp hs, fun n j hj => ?_, (h1.comp hs).congr fun n => (orb_succ _ _).symm, fun n => ?_⟩
  · rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj
    · exact (hN (n + N) (Nat.le_add_left _ _)).1
    · exact t1 _ j hj
  · obtain ⟨-, b2, b3⟩ := hN (n + N) (Nat.le_add_left _ _)
    refine (norm_add_le _ _).trans (add_le_add b3 ?_)
    rw [norm_mul]
    exact mul_le_mul b2 (t3 _) (norm_nonneg _) (by positivity)

theorem Bq.sol (b : Bse U Q T h₀) {w : ℂ} (hwQ : w ∈ Q) (hw : w ∉ cs (fn h₀) U Q) (H : Bq Q h₀ u w) : ∃ N, IsOpen N ∧ Kf (fn h₀) (cs (fn h₀) U Q) ⊆ N ∧ N ⊆ U ∧ Fo h₀ u N := by
  obtain ⟨B, h, e, S, t0, t0', t1, t2, t3⟩ := H
  have G₀ := b.good.self_of_nhds
  obtain ⟨Q', q1, q2, q3, -⟩ := exists_open_between_and_isCompact_closure (b.cT.insert w) b.oQ (insert_subset hwQ b.TQ)
  have hZT : cs (fn h₀) U Q ⊆ T := subset_closure.trans G₀.sub
  have hTQ' : T ⊆ Q' := (subset_insert _ _).trans q2
  have cfg : Cfg Q Q' T h₀ w := ⟨b.oU, b.sub, q1, b.cT, hTQ', q3, b.good, hZT (b.zer 1), q2 (mem_insert _ _), fun h1 h2 => hw (G₀.full w h1 (q3 h2))⟩
  have hXo : IsOpen (Xs U Q Q' h₀) := ((fn_diff h₀).1.continuousOn.mono (csU _)).isOpen_inter_preimage G₀.ql.isOpen q1
  obtain ⟨N, n1, n2, n3, n4⟩ := exists_open_between_and_isCompact_closure G₀.ql.isCompact_Kf hXo fun z hz => ⟨Kf_subset hz, hTQ' (hZT (Kf_subset (Kf_maps hz)))⟩
  exact ⟨N, n1, n2, subset_closure.trans (n3.trans (inter_subset_left.trans (csU _))), esc_sol cfg n1 n4 n3 t0 t0' (fun n => eo_of (e n) (t1 n)) t2 t3⟩

/-- **The critical orbit moves fast**: near a map `h₀` of a class of `∂M`, in directions near a direction transverse to the class, the velocities of the points of the critical orbits near a point `w` off the filled Julia set are not bounded. -/
theorem fast (b : Bse U Q T h₀) (hno : ∀ N, IsOpen N → Kf (fn h₀) (cs (fn h₀) U Q) ⊆ N → N ⊆ U → ¬ Fo h₀ u N) {w : ℂ} (hwQ : w ∈ Q) (hw : w ∉ Kf (fn h₀) (cs (fn h₀) U Q)) : ¬ Bq Q h₀ u w := fun hb => hw fun n => by
  have h5 : ∀ w ∈ Q, Bq Q h₀ u w → w ∈ cs (fn h₀) U Q := fun w hwQ hb => by
    by_contra hw'
    obtain ⟨N, n1, n2, n3, n4⟩ := hb.sol b hwQ hw'
    exact hno N n1 n2 n3 n4
  have key : (fn h₀)^[n] w ∈ cs (fn h₀) U Q ∧ Bq Q h₀ u ((fn h₀)^[n] w) := by
    induction n with
    | zero => exact ⟨h5 w hwQ hb, hb⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h6 := ih.2.step b ih.1
      exact ⟨h5 _ (cs_subset _ _ _ ih.1).2 h6, h6⟩
  exact key.1

end MLC.Ar
