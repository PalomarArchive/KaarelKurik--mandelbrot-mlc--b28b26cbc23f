module

public import MLC.UvB

@[expose] public section

/-! # Universality, III

`v ≠ []` is a word, `x` the fixed point of its tuning map `τ`. A curve `u` through a map of the class `x` (`Curve`: a holomorphic family of quadratic-like maps that meets each class at most once near the base point).
* `Frm.ren_near`: the renormalizations of a quadratic-like map of the class `x` have the class `x` and are near the fixed point `h₀` of the operator;
* `Frm.down`: `t ↦ Rop (q ^ n) U (u t)` is a curve in the slice of `h₀`, with the same parameters: class `y` for it is class `τ ^ n y` for `u`;
* `Curve.par`: the parameters `t k → 0` with the classes `τ ^ k w`;
* `ratio_two`: two curves have the same ratios `t k / t (k + 1)` in the limit: the comparison `Curve.ratio` of the renormalized curves, whose base points tend to `h₀`;
* **`universal`: for every such family the ratios `t k / t (k + 1)` converge to the scaling factor `ζ` of the quadratic family.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Words and moduli -/

/-- the powers of a tuning map as tuning maps of words -/
lemma pow_word {v : List (𝕋).P} (hv : v ≠ []) {n : ℕ} (hn : 1 ≤ n) : ∃ (w : List (𝕋).P) (i : (𝕋).P), per 𝕋 w i = (𝕋).wordPeriod v ^ n ∧ ∀ y : M, pt 𝕋 w i y = (((𝕋).comp v)^[n] y : M) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hq := len_pos hv
  have e : nq v k + 1 = v.length * (k + 1) := by
    have : 0 < v.length * (k + 1) := Nat.mul_pos hq k.succ_pos
    rw [nq]; omega
  set W := (𝕋).pre (pseq v hv) (v.length * (k + 1)) with hW
  have hne : W ≠ [] := fun h => by
    have h1 : W.length = 0 := by rw [h]; rfl
    rw [hW, TuningData.pre_length] at h1
    have : 0 < v.length * (k + 1) := Nat.mul_pos hq k.succ_pos
    omega
  refine ⟨W.dropLast, W.getLast hne, ?_, fun y => ?_⟩
  · rw [HC.per, List.dropLast_append_getLast hne, ← lp_per hv k, lp, Lit.lvl_eq, e]
  · rw [HC.pt, List.dropLast_append_getLast hne, hW, pre_pseq]

/-- a restriction with a modulus -/
lemma exists_mod {g : ℂ → ℂ} {X Y : Set ℂ} (h : QL g X Y) {x : M} (hc : Cls x g X) : ∃ m > 0, ∃ X' Y', QL g X' Y' ∧ Mx.ModGe X' Y' m ∧ X' ⊆ X ∧ Cls x g X' := by
  have h1 := stay_ql h hc.1 0
  have e : Stay g X 0 = X := Subset.antisymm (fun z hz => hz 0 le_rfl) fun z hz k hk => by rw [Nat.le_zero.1 hk]; exact hz
  rw [e] at h1
  have hb : Bornology.IsBounded X := h.2.1.isBounded.subset subset_closure
  obtain ⟨⟨ψ, φ, -, h2, -⟩, h4, h5⟩ := id h1
  obtain ⟨μ, hμ, h3⟩ := modGE_disk h2 hb h4 h5
  obtain ⟨X', Y', a1, a2, a3, a4⟩ := Mx.jql_mod h1 hb hμ h3
  have a5 : Kf g X' = Kf g X := by rw [a2, kf_stay_eq]
  exact ⟨μ / 2, half_pos hμ, X', Y', a1.ql, a3, a1.ql.subset.trans a4, by rw [Cls, a5]; exact hc⟩

/-! ## 2. The renormalizations of a map of the class -/

section
variable {U : Set ℂ} {v : List (𝕋).P} {hv : v ≠ []} {x : M} {b : ℕ} {B δ θ : ℝ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {S : Unit → ℕ → Co} {d : Unit → ℕ → M} {Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}
  {κ : ℝ} {ψ : ℕ → ℂ → ℂ} {μ : ℂ} {t : ℕ → ℕ → ℂ} {s : ℕ → ℂ} {m : ℕ → Tan U} (F : Frm v hv x b B δ θ r ε B' δ' θ' τ S d Q T h₀ e ρ₀ r₁ Λ r₃ κ ψ μ t s m)
include F

/-- the renormalizations of a map of the class: the orbits stay in the source, the maps are near `h₀` and have the class `x` -/
theorem Frm.ren_near (hx : (𝕋).comp v x = x) {ν : ℝ} (hν : 0 < ν) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → Mx.ModGe X Y ν → Cls x g X →
    cf g^[(𝕋).wordPeriod v ^ n] ≠ 0 ∧ (∀ z ∈ closure U, (∀ i < (𝕋).wordPeriod v ^ n, g^[i] (z / cf g^[(𝕋).wordPeriod v ^ n]) ∈ X) ∧ ‖nm g^[(𝕋).wordPeriod v ^ n] z - fn h₀ z‖ ≤ η) ∧
      ∃ S V, QL (nm g^[(𝕋).wordPeriod v ^ n]) S V ∧ Cls x (nm g^[(𝕋).wordPeriod v ^ n]) S ∧ Kf (nm g^[(𝕋).wordPeriod v ^ n]) S ⊆ thickening η (Kf (fn h₀) (cs (fn h₀) U Q)) := by
  have W := F.W
  obtain ⟨N, ρ, ω, σ, y, K, hex, hb, hω, T₁, hU, hfn⟩ := F.tk
  obtain ⟨n₁, H⟩ := attr_nm K hex hν hη
  have hq := len_pos hv
  have hbd : Bd b ω := fun j => by obtain ⟨k, hk⟩ := (hω j).exists; rw [← hk]; exact hb _
  refine ⟨n₁ + 1, fun n hn g X Y a1 a4 hcl => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hkn : k ≤ nq v k := by have := Nat.le_mul_of_pos_left (k + 1) hq; rw [nq]; omega
  have hlet : ∀ j : ℕ, ω (j - nq v k) = pseq v hv j := fun j => by
    obtain ⟨k', h1, h2⟩ := ((hω (j - nq v k)).and (eventually_ge_atTop k)).exists
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
    have e : nq v (k + i) = nq v k + v.length * i := by
      have : 0 < v.length * (k + 1) := Nat.mul_pos hq k.succ_pos
      rw [nq, nq, show k + i + 1 = k + 1 + i by ring, Nat.mul_add]; omega
    rw [← h1, e, show (((nq v k + v.length * i : ℕ) : ℤ) + (j - nq v k)).toNat = v.length * i + j by omega, pseq, pseq, Nat.mul_add_mod]
  obtain ⟨b1, b2⟩ := H g X Y a1 a4 x _ hcl (itin_fix hv hx) hb (nq v k) (by omega)
  obtain ⟨⟨y', c1, c2⟩, b2⟩ := b2 ω hbd hlet _ _ T₁
  rw [lp_per] at b1 b2 c2
  -- the class
  obtain rfl : y' = x := itin_eq (itin_fix hv hx) (by
    refine (iff_of_eq ?_).1 c1
    congr 1; funext j
    have : 0 < v.length * (k + 1) := Nat.mul_pos hq k.succ_pos
    rw [show nq v k + 1 + j = v.length * (k + 1) + j by rw [nq]; omega, pseq, pseq, Nat.mul_add_mod])
  -- the filled set
  have hs := (T₁.pr 0).b₁
  have hG := (Graph.good' W.gr (mem_ball_self W.gr.hρ)).ql
  have hcU : cs (fn h₀) U Q ⊆ closure U := fun z hz => subset_closure (cs_subset _ _ _ hz).1
  have he : EqOn (fn h₀) (G (σ 0)) (cs (fn h₀) U Q) := fun z hz => hfn z (hcU hz)
  have hUs : closure U ⊆ HC.src (σ 0) := fun z hz => K.th _ hs _ (T₁.pr 0).c₁ (cthickening_mono (by linarith [K.hρ]) _ (hU hz)) 0 (Nat.zero_le _)
  have hK : Kf (fn h₀) (cs (fn h₀) U Q) = Kf (G (σ 0)) (HC.src (σ 0)) := by
    rw [Kf_congr he]; exact McM.mcm511 _ _ _ _ _ (ql_G K.hθ hs) (hG.congr he) (hcU.trans hUs)
  rw [hK]
  exact ⟨b1, fun z hz => ⟨(b2 z (hU hz)).1, by rw [hfn z hz]; exact (b2 z (hU hz)).2⟩, c2.cls⟩

/-- the maps near the center of the slice -/
lemma Frm.ngd {h : Tan U} (hh : h ∈ ball h₀ ρ₀) : Ngd U Q T h :=
  ⟨F.W.uo, F.W.z0, F.W.qu, F.W.tc, F.W.tq, eventually_of_mem (isOpen_ball.mem_nhds hh) fun _ hk => Graph.good' F.W.gr hk⟩

/-- **the renormalizations of a curve in the slice of `h₀`**, with the same parameters -/
theorem Frm.down (hx : (𝕋).comp v x = x) {g : ℂ → ℂ} {V V' P : Set ℂ} {u : ℂ → Tan V} (C : Curve x g V' P u) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (∃ g₁ V₁, Curve x g₁ V₁ Q (fun t => (Rop ((𝕋).wordPeriod v ^ n) U (u t) : Tan U))) ∧ ‖(Rop ((𝕋).wordPeriod v ^ n) U (u 0) : Tan U) - h₀‖ < η ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ y : M, mrk Q (fun t => (Rop ((𝕋).wordPeriod v ^ n) U (u t) : Tan U)) t y → mrk P u t (((𝕋).comp v)^[n] y) := by
  have W := F.W
  have hρ₀ := W.gr.hρ
  have hB : Bornology.IsBounded U := W.uc.isBounded.subset subset_closure
  have zV : (0 : ℂ) ∈ V := (cs_subset _ _ _ (C.cls.1 0)).1
  obtain ⟨P', Gk⟩ := C.gd zV
  obtain ⟨ν, hν, X, Y, q1, q2, q3, q4⟩ := exists_mod Gk.good.self_of_nhds.ql C.cls
  have G₀ := F.ngd (mem_ball_self hρ₀)
  have hKc : IsCompact (Kf (fn h₀) (cs (fn h₀) U Q)) := G₀.good.self_of_nhds.ql.isCompact_Kf
  obtain ⟨C₁, c1, c2, c3⟩ := exists_compact_between hKc G₀.so Kf_subset
  obtain ⟨η₁, hη₁, d1⟩ := hKc.exists_thickening_subset_open isOpen_interior c2
  obtain ⟨η₂, hη₂, d2⟩ := Metric.eventually_nhds_iff_ball.1 (G₀.stay_low c1 (m := 0) fun z hz j hj => by rw [Nat.le_zero.1 hj]; exact c3 hz)
  set η' := min (min η₁ η₂) (min η ρ₀) / 2 with hη'
  have hm : 0 < min (min η₁ η₂) (min η ρ₀) := lt_min (lt_min hη₁ hη₂) (lt_min hη hρ₀)
  have hη0 : 0 < η' := half_pos hm
  have l1 : η' < η₁ := (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : η' < η₂ := (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : η' < η := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : η' < ρ₀ := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨n₀, H⟩ := F.ren_near hx hν hη0
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  obtain ⟨a1, a2, X', Y', a3, a4, a5⟩ := H n (by omega) _ X Y q1 q2 q4
  obtain ⟨w, i, p1, p2⟩ := pow_word hv (n := n) (by omega)
  set q := (𝕋).wordPeriod v ^ n with hq
  have hq0 : 0 < q := pow_pos (Annul.wordPeriod_pos v) _
  have horb : ∀ z ∈ closure U, ∀ j < q, (fn (u 0))^[j] (z / cf (fn (u 0))^[q]) ∈ cs (fn (u 0)) V P := fun z hz j hj => q3 ((a2 z hz).1 j hj)
  have D : Dop q U (u 0) := ⟨a1, fun z hz j hj => (cs_subset _ _ _ (horb z hz j hj)).1⟩
  have hR := rn_eq hB W.z0 C.uo zV hq0 D
  have hd : ‖(Rop q U (u 0) : Tan U) - h₀‖ ≤ η' := tan_dist_le hη0.le fun z hz => by rw [hR z hz]; exact (a2 z hz).2
  have hb : ∀ {η''}, η' < η'' → (Rop q U (u 0) : Tan U) ∈ ball h₀ η'' := fun h => mem_ball_iff_norm.2 (hd.trans_lt h)
  have G₁ := F.ngd (hb l4)
  -- the class
  have hcU : cs (fn (Rop q U (u 0))) U Q ⊆ closure U := fun z hz => subset_closure (cs_subset _ _ _ hz).1
  have he : EqOn (nm (fn (u 0))^[q]) (fn (Rop q U (u 0))) (cs (fn (Rop q U (u 0))) U Q) := fun z hz => (hR z (hcU hz)).symm
  have hQ := G₁.good.self_of_nhds.ql.congr he.symm
  have hsub : Kf (nm (fn (u 0))^[q]) X' ⊆ cs (fn (Rop q U (u 0))) U Q := fun z hz => d2 _ (hb l2) (interior_subset (d1 (thickening_mono l1.le _ (a5 hz)))) 0 le_rfl
  have hKe := kf_same hQ a3 a4.1 hsub
  have c₁ : Cls x (fn (Rop q U (u 0))) (cs (fn (Rop q U (u 0))) U Q) := a4.transfer (by rw [← Kf_congr he, hKe]) hQ.isOpen hsub he
  obtain ⟨k1, k2⟩ := C.ren zV p1.symm hB G₁ c₁ (Wd.itin_ne (itin_fix hv hx)) (by rw [p2, iterate_fixed hx]) a1 horb
  refine ⟨⟨_, _, k1⟩, hd.trans_lt l3, k2.mono fun t ht y hy => ?_⟩
  obtain ⟨z, z1, z2⟩ := ht y hy
  rwa [show z = ((𝕋).comp v)^[n] y from Subtype.ext (z2.trans (p2 y))] at z1

end

/-! ## 3. The parameters -/

section
variable {y₀ : M} {g : ℂ → ℂ} {U Q T V' : Set ℂ} {γ : ℂ → Tan U}

/-- parameters of one class, near `0`, are equal -/
lemma Curve.same (C : Curve y₀ g V' Q γ) {w : ℕ → M} (hw : ∀ k, w k ∈ Idx) {s s' : ℕ → ℂ} (hs : Tendsto s atTop (𝓝 0)) (hs' : Tendsto s' atTop (𝓝 0)) (h : ∀ᶠ k in atTop, mrk Q γ (s k) (w k)) (h' : ∀ᶠ k in atTop, mrk Q γ (s' k) (w k)) :
    ∀ᶠ k in atTop, s k = s' k := by
  filter_upwards [(hs.prodMk_nhds hs').eventually C.inj, h, h'] with k k1 k2 k3 using k1 _ (hw k) k2 k3

/-- the parameters of classes that converge to the class of the base point -/
theorem Curve.par {h₀ e : Tan U} {ρ r : ℝ} {Λ : M → Tan U → ℂ} (hy : (y₀ : ℂ) ∈ frontier M) (G : Graph y₀ Q T h₀ e ρ r Λ) (C : Curve y₀ g V' Q γ) (h0 : γ 0 ∈ ball h₀ ρ) {w : ℕ → M} (hw : ∀ k, w k ∈ Idx) (hwl : Tendsto w atTop (𝓝 y₀)) :
    ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 0) ∧ ∀ᶠ k in atTop, mrk Q γ (s k) (w k) := by
  have Mk := C.isMk hy G h0
  have hit : ∀ W ∈ 𝓝 (0 : ℂ), ∀ᶠ k in atTop, ∃ t ∈ W, mrk Q γ t (w k) := fun W hW => (hwl.eventually (Mk.hit W hW)).mono fun k hk => hk (hw k)
  obtain ⟨W₀, hW₀, hu⟩ := Mk.uniq
  classical
  refine ⟨fun k => if h : ∃ t ∈ W₀, mrk Q γ t (w k) then h.choose else 0, tendsto_def.2 fun W hW => ?_, ?_⟩
  · filter_upwards [hit _ (inter_mem hW hW₀)] with k ⟨t, ⟨t1, t2⟩, t3⟩
    have h : ∃ t ∈ W₀, mrk Q γ t (w k) := ⟨t, t2, t3⟩
    show (if h : ∃ t ∈ W₀, mrk Q γ t (w k) then h.choose else 0) ∈ W
    rw [dite_eq_left h, (hu _ h.choose_spec.1 _ t2 _ _ (hw k) h.choose_spec.2 t3).2 rfl]
    exact t1
  · filter_upwards [hit _ hW₀] with k h
    rw [dite_eq_left h]; exact h.choose_spec.2

end

/-! ## 4. The ratios -/

section
variable {v : List (𝕋).P} {x : M} {w : M}

lemma iter_ne (hx : (𝕋).comp v x = x) (hwx : w ≠ x) (k : ℕ) : ((𝕋).comp v)^[k] w ≠ x := fun h => hwx (((𝕋).comp_injective v).iterate k (h.trans (iterate_fixed hx k).symm))

lemma iter_ne' (hv : v ≠ []) (hx : (𝕋).comp v x = x) (hwx : w ≠ x) (k : ℕ) : ((𝕋).comp v)^[k] w ≠ ((𝕋).comp v)^[k + 1] w := fun h => by
  obtain ⟨x', -, -, hu⟩ := exists_fix hv
  rw [iterate_succ_apply] at h
  exact hwx ((hu w (((𝕋).comp_injective v).iterate k h).symm).trans (hu x hx).symm)

/-- each family has the parameters of the classes `τ ^ k w` -/
theorem exists_par (hv : v ≠ []) (hx : (𝕋).comp v x = x) (hw : w ∈ Idx) {g : ℂ → ℂ} {V V' P : Set ℂ} {u : ℂ → Tan V} (C : Curve x g V' P u) :
    ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 0) ∧ ∀ᶠ k in atTop, mrk P u (t k) (((𝕋).comp v)^[k] w) := by
  obtain ⟨b, B, δ, θ, r, ε, B', δ', θ', τ, S, d, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, κ, ψ, μ, t, s, m, F⟩ := exists_frm hv hx
  obtain ⟨n, H⟩ := F.down hx C F.W.gr.hρ
  obtain ⟨⟨g₁, V₁, C₁⟩, h1, h2⟩ := H n le_rfl
  obtain ⟨s, s1, s2⟩ := C₁.par F.W.fr F.W.gr (mem_ball_iff_norm.2 h1) (idx_iter v hw) (iter_lim hv hx w)
  refine ⟨fun k => s (k - n), s1.comp (tendsto_sub_atTop_nat n), ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat n).eventually s2, (s1.comp (tendsto_sub_atTop_nat n)).eventually h2, eventually_ge_atTop n] with k k1 k2 k3
  have := k2 _ k1
  rwa [← iterate_add_apply, Nat.add_sub_cancel' k3] at this

/-- **two families have the same limits of the ratios** -/
theorem ratio_two (hv : v ≠ []) (hx : (𝕋).comp v x = x) (hw : w ∈ Idx) (hwx : w ≠ x) {g g' : ℂ → ℂ} {V V' P X X' P' : Set ℂ} {u : ℂ → Tan V} {u' : ℂ → Tan X} (C : Curve x g V' P u) (C' : Curve x g' X' P' u')
    {t t' : ℕ → ℂ} (ht : Tendsto t atTop (𝓝 0)) (ht' : Tendsto t' atTop (𝓝 0)) (hm : ∀ᶠ k in atTop, mrk P u (t k) (((𝕋).comp v)^[k] w)) (hm' : ∀ᶠ k in atTop, mrk P' u' (t' k) (((𝕋).comp v)^[k] w)) {ζ : ℂ} (hζ : Tendsto (fun k => t' k / t' (k + 1)) atTop (𝓝 ζ)) :
    Tendsto (fun k => t k / t (k + 1)) atTop (𝓝 ζ) := by
  obtain ⟨b, B, δ, θ, r, ε, B', δ', θ', τ, S, d, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, κ, ψ, μ, t₀, s₀, m, F⟩ := exists_frm hv hx
  have G := F.W.gr
  have hρ := G.hρ
  obtain ⟨C₀, hC₀, R⟩ := Curve.ratio ζ
  have hwI := idx_iter v hw
  have hwl : Tendsto (fun k => ((𝕋).comp v)^[k] w) atTop (𝓝[Idx] x) := tendsto_nhdsWithin_iff.2 ⟨iter_lim hv hx w, .of_forall hwI⟩
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set η' := min (ρ₀ / 16) (η * ρ₀ / (8 * C₀)) with hη'
  have hη0 : 0 < η' := lt_min (by positivity) (by positivity)
  obtain ⟨n₁, H₁⟩ := F.down hx C hη0
  obtain ⟨n₂, H₂⟩ := F.down hx C' hη0
  set n := max n₁ n₂ with hn
  obtain ⟨⟨g₁, V₁, C₁⟩, a1, a2⟩ := H₁ n (le_max_left _ _)
  obtain ⟨⟨g₂, V₂, C₂⟩, b1, b2⟩ := H₂ n (le_max_right _ _)
  have l1 : η' ≤ ρ₀ / 16 := min_le_left _ _
  have l2 : C₀ / ρ₀ * (2 * η') ≤ η / 4 := by
    calc C₀ / ρ₀ * (2 * η') ≤ C₀ / ρ₀ * (2 * (η * ρ₀ / (8 * C₀))) := by gcongr; exact min_le_right _ _
      _ = η / 4 := by field_simp; ring
  -- the parameters of the renormalized curves
  have tr : ∀ {V V' P : Set ℂ} {g : ℂ → ℂ} {u : ℂ → Tan V} (C : Curve x g V' P u) {t : ℕ → ℂ}, Tendsto t atTop (𝓝 0) → (∀ᶠ k in atTop, mrk P u (t k) (((𝕋).comp v)^[k] w)) → ∀ {g₁ : ℂ → ℂ} {V₁ : Set ℂ}, Curve x g₁ V₁ Q (fun t => (Rop ((𝕋).wordPeriod v ^ n) U (u t) : Tan U)) →
      ‖(Rop ((𝕋).wordPeriod v ^ n) U (u 0) : Tan U) - h₀‖ < η' → (∀ᶠ t in 𝓝 (0 : ℂ), ∀ y : M, mrk Q (fun t => (Rop ((𝕋).wordPeriod v ^ n) U (u t) : Tan U)) t y → mrk P u t (((𝕋).comp v)^[n] y)) →
      ∀ᶠ k in atTop, mrk Q (fun t => (Rop ((𝕋).wordPeriod v ^ n) U (u t) : Tan U)) (t (k + n)) (((𝕋).comp v)^[k] w) := fun {V V' P g u} C {t} ht hm {g₁ V₁} C₁ a1 a2 => by
    obtain ⟨s, s1, s2⟩ := C₁.par F.W.fr G (mem_ball_iff_norm.2 (a1.trans (by linarith))) hwI (iter_lim hv hx w)
    have hsh := tendsto_add_atTop_nat n
    have h3 := C.same (w := fun k => ((𝕋).comp v)^[k + n] w) (fun k => hwI _) s1 (ht.comp hsh) (by
      filter_upwards [s2, s1.eventually a2] with k k1 k2
      have := k2 _ k1
      rwa [← iterate_add_apply, Nat.add_comm] at this) (hsh.eventually hm)
    filter_upwards [s2, h3] with k k1 k2
    rw [k2] at k1; exact k1
  have hsh := tendsto_add_atTop_nat n
  have hd : ‖(Rop ((𝕋).wordPeriod v ^ n) U (u 0) : Tan U) - Rop ((𝕋).wordPeriod v ^ n) U (u' 0)‖ ≤ 2 * η' := by
    rw [← sub_sub_sub_cancel_right _ _ h₀]
    exact (norm_sub_le _ _).trans (by linarith)
  have key := R F.W.fr G C₁ C₂ (mem_ball_iff_norm.2 (a1.trans (by linarith))) (mem_ball_iff_norm.2 (b1.trans (by linarith))) (hd.trans_lt (by linarith)) hwl (.of_forall (iter_ne hx hwx)) (.of_forall (iter_ne' hv hx hwx))
    (ht.comp hsh) (ht'.comp hsh) (tr C ht hm C₁ a1 a2) (tr C' ht' hm' C₂ b1 b2) (by
      refine (hζ.comp hsh).congr fun k => ?_
      simp only [comp_apply]; rw [Nat.add_right_comm]) (η / 4) (by positivity)
  refine (eventually_atTop.2 ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 key
  refine ⟨N + n, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + n := ⟨k - n, by omega⟩
  have h5 := hN j (by omega)
  simp only [comp_apply] at h5
  rw [dist_eq_norm, Nat.add_right_comm]
  have h6 : C₀ / ρ₀ * ‖(Rop ((𝕋).wordPeriod v ^ n) U (u 0) : Tan U) - Rop ((𝕋).wordPeriod v ^ n) U (u' 0)‖ ≤ C₀ / ρ₀ * (2 * η') := by gcongr
  linarith

/-- **Universality.** For each word `v ≠ []` with the fixed point `x` of its tuning map `τ` there is one number `ζ`, `‖ζ‖ > 1`, such that
* in the quadratic family the distances of the parameters `τ ^ k w` from `x` have ratios that converge to `ζ`;
* **for every holomorphic family `u` of quadratic-like maps through a map of the class `x`, that meets each class at most once near the base point**, there are parameters `t k → 0` with `u (t k)` of the class `τ ^ k w`, only one near `0` for each large `k`, and `t k / t (k + 1) → ζ`.
Here `w` is any center or any point of the boundary of the Mandelbrot set, `w ≠ x`. -/
theorem universal (hv : v ≠ []) (hx : (𝕋).comp v x = x) : ∃ ζ : ℂ, 1 < ‖ζ‖ ∧
    (∀ w ∈ Idx, w ≠ x → Tendsto (fun k => (((𝕋).comp v)^[k] w - x : ℂ) / (((𝕋).comp v)^[k + 1] w - x)) atTop (𝓝 ζ)) ∧
    ∀ (g : ℂ → ℂ) (V V' P : Set ℂ) (u : ℂ → Tan V), Curve x g V' P u → ∀ w ∈ Idx, w ≠ x →
      ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 0) ∧ (∀ᶠ k in atTop, t k ≠ 0 ∧ mrk P u (t k) (((𝕋).comp v)^[k] w)) ∧ Tendsto (fun k => t k / t (k + 1)) atTop (𝓝 ζ) ∧
        ∀ s : ℕ → ℂ, Tendsto s atTop (𝓝 0) → (∀ᶠ k in atTop, mrk P u (s k) (((𝕋).comp v)^[k] w)) → ∀ᶠ k in atTop, s k = t k := by
  obtain ⟨ζ, h1, h2⟩ := exists_scale hv hx
  refine ⟨ζ, h1, h2, fun g V V' P u C w hw hwx => ?_⟩
  obtain ⟨t, t1, t2⟩ := exists_par hv hx hw C
  obtain ⟨U₁, Q₁, γ, C', hq⟩ := quad_curve x
  obtain ⟨t', t1', t2'⟩ := exists_par hv hx hw C'
  refine ⟨t, t1, t2.mono fun k hk => ⟨fun h => ?_, hk⟩, ratio_two hv hx hw hwx C C' t1 t1' t2 t2' ?_, fun s s1 s2 => C.same (idx_iter v hw) s1 t1 s2 t2⟩
  · rw [h] at hk
    obtain ⟨T, -, -, h3⟩ := C.good
    exact iter_ne hx hwx k (cls_inj h3.self_of_nhds.ql hk C.cls)
  · have h3 : ∀ᶠ k in atTop, (((𝕋).comp v)^[k] w - x : ℂ) = t' k := by
      filter_upwards [t2', t1'.eventually hq] with k k1 k2
      rw [k2 _ k1]; ring
    refine (h2 w hw hwx).congr' ?_
    filter_upwards [h3, (tendsto_add_atTop_nat 1).eventually h3] with k k1 k2
    rw [k1, k2]

end

end MLC.Ar
