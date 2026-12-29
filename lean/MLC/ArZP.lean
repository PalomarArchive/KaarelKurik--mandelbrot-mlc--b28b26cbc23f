module

public import MLC.ArZO

@[expose] public section

/-! # Chains of near maps

* `Cn`: one set of constants for near maps: `near`, `nest`, `dyn`, `ql`, `inj`; `exists_cn`;
* `Rn`: maps `ρ`, `ρ'` near two consecutive levels, `ρ'` the renormalization of `ρ`;
* `itin_eq`: a parameter is determined by its itinerary (MLC);
* **`up_cls`: a chain of near maps through all finer levels has the classes of the levels.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ}

/-- the constants for near maps -/
structure Cn (b : ℕ) (B δ θ : ℝ) (r : ℕ) (ε B' δ' θ' : ℝ) : Prop where
  pos : 0 < ε
  one : 1 ≤ r
  hδ' : 0 < δ'
  hθ' : θ' < 1
  near : ∀ (i : (𝕋).P) (s₀ s₁ : Co) (y₀ y₁ : M) (a : ℂ), Pr b B δ θ i s₀ s₁ y₀ y₁ a → ∀ R, Nr r ε s₀ R →
    ar ((𝕋).period i) R ≠ 0 ∧ ∀ z ∈ Stay (G s₁) (src s₁) r, ∀ j ≤ b, R^[j] (z / ar ((𝕋).period i) R) ∈ Stay (G s₀) (src s₀) r
  nest : ∀ (i : (𝕋).P) (s₀ s₁ : Co) (y₀ y₁ : M) (a : ℂ), Pr b B δ θ i s₀ s₁ y₀ y₁ a → ∀ R, Nr r ε s₀ R → Nr r ε s₁ (ren ((𝕋).period i) R) → Nrm (ren ((𝕋).period i) R) →
    ∀ w ∈ Kf (ren ((𝕋).period i) R) (Stay (G s₁) (src s₁) r), w / ar ((𝕋).period i) R ∈ Kf R (Stay (G s₀) (src s₀) r)
  dyn : ∀ (i : (𝕋).P) (s₀ s₁ : Co) (y₀ y₁ : M) (a : ℂ), Pr b B δ θ i s₀ s₁ y₀ y₁ a → ∀ R, Nr r ε s₀ R → Nrm R → Nr r ε s₁ (ren ((𝕋).period i) R) → Nrm (ren ((𝕋).period i) R) →
    ∀ x : M, Cls x (ren ((𝕋).period i) R) (Stay (G s₁) (src s₁) r) → Cls ((𝕋).τ i x) R (Stay (G s₀) (src s₀) r)
  ql : ∀ s ∈ Box B δ θ, ∀ y : M, Cls y (G s) (src s) → ∀ R, Nr r ε s R → Nrm R → ∃ U V, QL R U V ∧ U ⊆ Stay (G s) (src s) r ∧ Kf R U = Kf R (Stay (G s) (src s) r) ∧
    (0 ∈ Kf R (Stay (G s) (src s) r) → ∃ s' ∈ Box B' δ' θ', src s' ⊆ Stay (G s) (src s) r ∧ EqOn (G s') R (src s') ∧ Kf (G s') (src s') = Kf R (Stay (G s) (src s) r))

/-- **constants exist**, for all large `r` and all small `ε` -/
theorem exists_cn (b : ℕ) (B : ℝ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ r₀, ∀ r ≥ r₀, ∃ ε₀ > 0, ∃ B' δ' θ', ∀ ε, 0 < ε → ε ≤ ε₀ → Cn b B δ θ r ε B' δ' θ' := by
  obtain ⟨n₁, h1⟩ := pr_near b B hδ hθ
  refine ⟨n₁ + 1, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := by omega
  obtain ⟨ε₁, e1, h2⟩ := h1 r (by omega) r le_rfl 1 one_pos
  obtain ⟨ε₂, e2, h3⟩ := near_nest b B hδ hθ hr1
  obtain ⟨ε₃, e3, h4⟩ := near_dyn b B hδ hθ hr1
  obtain ⟨ε₄, e4, r₃, B', δ', θ', hδ', hθ', h5⟩ := near_ql (B := B) hδ hθ r
  obtain ⟨ε₅, e5, h6⟩ := near_deep (B := B) hδ hθ hr1 r₃
  refine ⟨min (min ε₁ ε₂) (min ε₃ (min ε₄ ε₅)), lt_min (lt_min e1 e2) (lt_min e3 (lt_min e4 e5)), B', δ', θ', fun ε hε hle => ?_⟩
  have l1 : ε ≤ ε₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : ε ≤ ε₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : ε ≤ ε₃ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : ε ≤ ε₄ := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have l5 : ε ≤ ε₅ := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨hε, hr1, hδ', hθ', fun i s₀ s₁ y₀ y₁ a P R hR => ?_, fun i s₀ s₁ y₀ y₁ a P R hR hR' hn => ?_, fun i s₀ s₁ y₀ y₁ a P R hR hn hR' hn' => ?_, fun s hs y hc R hR hn => ?_⟩
  · obtain ⟨k1, -, k2⟩ := h2 i s₀ s₁ y₀ y₁ a P R (hR.le le_rfl l1)
    exact ⟨k1, k2⟩
  · exact (h3 i s₀ s₁ y₀ y₁ a P R (hR.le le_rfl l2) (hR'.le le_rfl l2) hn).2
  · exact h4 i s₀ s₁ y₀ y₁ a P R (hR.le le_rfl l3) hn (hR'.le le_rfl l3) hn'
  · obtain ⟨U, V, a1, a2, a3, a4, a5⟩ := h5 s hs y hc R (hR.le le_rfl l4) hn
    have hK : Kf R U = Kf R (Stay (G s) (src s) r) := kf_eq_of ((h6 s hs y hc R (hR.le le_rfl l5) hn).trans a2) a3
    refine ⟨U, V, a1, a3, hK, fun h0 => ?_⟩
    obtain ⟨s', b1, b2, -, b3, b4⟩ := a5 (by rw [hK]; exact h0)
    exact ⟨s', b1, b2.trans a4, b3, b4.trans hK⟩

section
variable {r : ℕ} {ε B' δ' θ' : ℝ} {s : Co} {y : M} {R : ℂ → ℂ}

lemma Cn.exists_cls (C : Cn b B δ θ r ε B' δ' θ') (hs : s ∈ Box B δ θ) (hc : Cls y (G s) (src s)) (hR : Nr r ε s R) (hn : Nrm R) (h0 : 0 ∈ Kf R (Stay (G s) (src s) r)) : ∃ x : M, Cls x R (Stay (G s) (src s) r) := by
  obtain ⟨U, V, h1, -, h3, -⟩ := C.ql s hs y hc R hR hn
  obtain ⟨x, hx⟩ := Lg.exists_cls h1 (by rw [h3]; exact h0)
  exact ⟨x, hx.transfer h3.symm h1.isOpen Kf_subset fun _ _ => rfl⟩

lemma Cn.inj (C : Cn b B δ θ r ε B' δ' θ') (hs : s ∈ Box B δ θ) (hc : Cls y (G s) (src s)) (hR : Nr r ε s R) (hn : Nrm R) {x x' : M} (hx : Cls x R (Stay (G s) (src s) r)) (hx' : Cls x' R (Stay (G s) (src s) r)) : x = x' := by
  obtain ⟨U, V, h1, -, h3, -⟩ := C.ql s hs y hc R hR hn
  have h4 : Kf R (Stay (G s) (src s) r) ⊆ U := by rw [← h3]; exact Kf_subset
  exact Ly.cls_inj h1 (hx.transfer h3 h1.isOpen h4 fun _ _ => rfl) (hx'.transfer h3 h1.isOpen h4 fun _ _ => rfl)

end

/-- **a parameter is determined by its itinerary** -/
theorem itin_eq {x x' : M} {l : ℕ → (𝕋).P} (h : (𝕋).Itin x l) (h' : (𝕋).Itin x' l) : x' = x :=
  Hyp.alone (Bd.renPeriods_infinite₀ Hyp.out h) ((Wr.sameCopies_iff (Tn.sys Tn.dht) Tn.dht Hyp.out.ren h).2 h')

/-! ## Two consecutive near maps -/

lemma Nrm.congr {g g' : ℂ → ℂ} (h : Nrm g) (he : g =ᶠ[𝓝 0] g') : Nrm g' := by
  refine Asymptotics.IsBigO.congr' h ?_ EventuallyEq.rfl
  filter_upwards [he] with z hz
  rw [hz, he.self_of_nhds]

lemma stay_nhds (hθ : θ < 1) {s : Co} (hs : s ∈ Box B δ θ) {y : M} (hc : Cls y (G s) (src s)) (r : ℕ) : Stay (G s) (src s) r ∈ 𝓝 (0 : ℂ) :=
  (stay_dom (ql_G hθ hs) hc.1 r).1.mem_nhds (kf_stay r hc.1)

/-- maps near two consecutive levels, the second is the renormalization of the first -/
structure Rn (b : ℕ) (B δ θ : ℝ) (r : ℕ) (ε : ℝ) (i : (𝕋).P) (σ σ' : Co) (y y' : M) (ρ ρ' : ℂ → ℂ) : Prop where
  pr : ∃ α, Pr b B δ θ i σ σ' y y' α
  nr : Nr r ε σ ρ
  nr' : Nr r ε σ' ρ'
  nrm : Nrm ρ
  nrm' : Nrm ρ'
  eq : EqOn ρ' (ren ((𝕋).period i) ρ) (Stay (G σ') (src σ') r)

section
variable {r : ℕ} {ε B' δ' θ' : ℝ} {i : (𝕋).P} {σ σ' : Co} {y y' : M} {ρ ρ' : ℂ → ℂ}

lemma Rn.ren_nr (H : Rn b B δ θ r ε i σ σ' y y' ρ ρ') : Nr r ε σ' (ren ((𝕋).period i) ρ) :=
  ⟨H.nr'.diff.congr fun z hz => (H.eq hz).symm, fun z hz => by rw [← H.eq hz]; exact H.nr'.near z hz⟩

lemma Rn.ren_nrm (H : Rn b B δ θ r ε i σ σ' y y' ρ ρ') (hθ : θ < 1) : Nrm (ren ((𝕋).period i) ρ) := by
  obtain ⟨α, P⟩ := H.pr
  exact Nrm.congr H.nrm' (by filter_upwards [stay_nhds hθ P.b₁ P.c₁ r] with z hz using H.eq hz)

lemma Rn.ne (H : Rn b B δ θ r ε i σ σ' y y' ρ ρ') (C : Cn b B δ θ r ε B' δ' θ') : ar ((𝕋).period i) ρ ≠ 0 := by
  obtain ⟨α, P⟩ := H.pr; exact (C.near _ _ _ _ _ _ P _ H.nr).1

lemma Rn.near (H : Rn b B δ θ r ε i σ σ' y y' ρ ρ') (C : Cn b B δ θ r ε B' δ' θ') {z : ℂ} (hz : z ∈ Stay (G σ') (src σ') r) {j : ℕ} (hj : j ≤ b) : ρ^[j] (z / ar ((𝕋).period i) ρ) ∈ Stay (G σ) (src σ) r := by
  obtain ⟨α, P⟩ := H.pr; exact (C.near _ _ _ _ _ _ P _ H.nr).2 z hz j hj

lemma Rn.link (H : Rn b B δ θ r ε i σ σ' y y' ρ ρ') {z : ℂ} (hz : z ∈ Stay (G σ') (src σ') r) : ρ' z = ar ((𝕋).period i) ρ * ρ^[(𝕋).period i] (z / ar ((𝕋).period i) ρ) := by
  rw [H.eq hz, ren, sc, inv_inv, ← div_eq_inv_mul]

lemma Rn.nest (H : Rn b B δ θ r ε i σ σ' y y' ρ ρ') (hθ : θ < 1) (C : Cn b B δ θ r ε B' δ' θ') {w : ℂ} (hw : w ∈ Kf ρ' (Stay (G σ') (src σ') r)) : w / ar ((𝕋).period i) ρ ∈ Kf ρ (Stay (G σ) (src σ) r) := by
  obtain ⟨α, P⟩ := H.pr
  exact C.nest _ _ _ _ _ _ P _ H.nr H.ren_nr (H.ren_nrm hθ) w (by rw [← Kf_congr H.eq]; exact hw)

lemma Rn.dyn (H : Rn b B δ θ r ε i σ σ' y y' ρ ρ') (hθ : θ < 1) (C : Cn b B δ θ r ε B' δ' θ') {x : M} (hx : Cls x ρ' (Stay (G σ') (src σ') r)) : Cls ((𝕋).τ i x) ρ (Stay (G σ) (src σ) r) := by
  obtain ⟨α, P⟩ := H.pr
  exact C.dyn _ _ _ _ _ _ P _ H.nr H.nrm H.ren_nr (H.ren_nrm hθ) x (hx.transfer (Kf_congr H.eq).symm (stay_dom (ql_G hθ P.b₁) P.c₁.1 r).1 Kf_subset H.eq)

end

/-! ## Chains through all finer levels -/

/-- the critical point does not leave -/
lemma up_zero {r : ℕ} {ε B' δ' θ' : ℝ} {σ : ℕ → Co} {y : ℕ → M} {ι : ℕ → (𝕋).P} {ρ : ℕ → ℂ → ℂ} (C : Cn b B δ θ r ε B' δ' θ') (H : ∀ j, Rn b B δ θ r ε (ι j) (σ j) (σ (j + 1)) (y j) (y (j + 1)) (ρ j) (ρ (j + 1))) (j : ℕ) :
    0 ∈ Kf (ρ j) (Stay (G (σ j)) (src (σ j)) r) := by
  have key : ∀ t j, ∀ i ≤ t, (ρ j)^[i] 0 ∈ Stay (G (σ j)) (src (σ j)) r := fun t => by
    induction t with
    | zero =>
      intro j i hi
      obtain ⟨α, P⟩ := (H j).pr
      rw [Nat.le_zero.1 hi]; exact kf_stay r P.c₀.1
    | succ t ih =>
      intro j i hi
      obtain ⟨α, P⟩ := (H j).pr
      set q := (𝕋).period (ι j) with hq
      have hq2 : 2 ≤ q := (𝕋).two_le_period _
      set a := ar q (ρ j) with ha
      have hane : a ≠ 0 := (H j).ne C
      have h1 : ∀ m ≤ t, (ρ j)^[q * m] 0 = (ρ (j + 1))^[m] 0 / a := fun m => by
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          have h2 : ρ (j + 1) ((ρ (j + 1))^[m] 0) = a * (ρ j)^[q] ((ρ (j + 1))^[m] 0 / a) := (H j).link (ih (j + 1) m (by omega))
          rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ihm (by omega), iterate_succ_apply', h2, mul_div_cancel_left₀ _ hane]
      have h3 : i / q ≤ t := by
        have : i / q ≤ i / 2 := Nat.div_le_div_left hq2 two_pos
        omega
      have h4 : i % q ≤ b := (Nat.mod_lt _ (by omega)).le.trans P.per
      rw [← Nat.mod_add_div i q, iterate_add_apply, h1 _ h3]
      exact (H j).near C (ih (j + 1) _ h3) h4
  exact fun n => key n j n le_rfl

/-- **a chain of near maps through all finer levels has the classes of the levels** -/
theorem up_cls {r : ℕ} {ε B' δ' θ' : ℝ} {σ : ℕ → Co} {y : ℕ → M} {ι : ℕ → (𝕋).P} {ρ : ℕ → ℂ → ℂ} (hθ : θ < 1) (C : Cn b B δ θ r ε B' δ' θ')
    (H : ∀ j, Rn b B δ θ r ε (ι j) (σ j) (σ (j + 1)) (y j) (y (j + 1)) (ρ j) (ρ (j + 1))) (j : ℕ) : Cls (y j) (ρ j) (Stay (G (σ j)) (src (σ j)) r) := by
  have h1 : ∀ j, ∃ x : M, Cls x (ρ j) (Stay (G (σ j)) (src (σ j)) r) := fun j => by
    obtain ⟨α, P⟩ := (H j).pr
    exact C.exists_cls P.b₀ P.c₀ (H j).nr (H j).nrm (up_zero C H j)
  choose x hx using h1
  have h2 : ∀ j, x j = (𝕋).τ (ι j) (x (j + 1)) := fun j => by
    obtain ⟨α, P⟩ := (H j).pr
    exact C.inj P.b₀ P.c₀ (H j).nr (H j).nrm (hx j) ((H j).dyn hθ C (hx (j + 1)))
  have h3 : ∀ j, y j = (𝕋).τ (ι j) (y (j + 1)) := fun j => by obtain ⟨α, P⟩ := (H j).pr; exact P.dyn
  rw [itin_eq (itin_of h2 j) (itin_of h3 j)]
  exact hx j

end MLC.Ar
