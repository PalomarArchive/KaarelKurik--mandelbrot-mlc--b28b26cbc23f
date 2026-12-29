module

public import MLC.HyG
public import MLC.HyK

@[expose] public section

/-! # A single renormalization in one Banach space: the horseshoe is a hyperbolic set, and the hybrid classes are its stable sets -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

lemma add_smul_sub_add_smul {V : Type*} [AddCommGroup V] [Module ℂ V] (g v : V) (t t' : ℂ) : g + t' • v - (g + t • v) = (t' - t) • v := by
  rw [sub_smul]; abel

lemma Seqz.sft_it (k : ℕ) (ω : Seqz b) : (Seqz.sft 1)^[k] ω = Seqz.sft k ω := by
  have := Seqz.sft_iter 1 ω k
  rwa [Nat.cast_one, one_mul] at this

/-- a smaller bound of the periods -/
def Seqz.up {b b' : ℕ} (h : b ≤ b') (ω : Seqz b) : Seqz b' := ⟨ω.1, fun j => (ω.2 j).trans h⟩

lemma Seqz.up_cont {b b' : ℕ} (h : b ≤ b') : Continuous (Seqz.up h) := by
  letI : TopologicalSpace (𝕋).P := ⊥
  have h1 : Continuous fun ω : Seqz b => (ω.up h).1 := continuous_induced_dom
  exact continuous_induced_rng.2 h1

lemma Hy1.mono {b b' n₀ : ℕ} (hb : b ≤ b') {C ε r : ℝ} {U : (ℤ → (𝕋).P) → Set ℂ} {y : Seqz b' → M} {F : ∀ ω, Tan (U ω)} {Λ : ∀ ω : Seqz b', Tan (U ω.1) → ℂ} {ℓ : ∀ ω : Seqz b', Tan (U ω.1) →L[ℂ] ℂ} {e : ∀ ω : Seqz b', Tan (U ω.1)} (H : Hy1 b' n₀ C ε r U y F Λ ℓ e) :
    Hy1 b n₀ C ε r U (fun ω => y (ω.up hb)) F (fun ω => Λ (ω.up hb)) (fun ω => ℓ (ω.up hb)) (fun ω => e (ω.up hb)) where
  slc := ⟨H.slc.loc, fun ω hω => H.slc.op ω fun j => (hω j).trans hb⟩
  pos := H.pos
  rsy := ⟨fun ω ε hε => ((Seqz.up_cont hb).tendsto ω).eventually (H.rsy.cts (ω.up hb) ε hε), fun ω ω' h => Subtype.ext (congrArg (fun x : Seqz b' => x.1) (H.rsy.inj (ω.up hb) (ω'.up hb) h))⟩
  it ω := H.it (ω.up hb)
  cls ω := H.cls (ω.up hb)
  an ω := H.an (ω.up hb)
  ang ω := H.ang (ω.up hb)
  ren n hn ω τ h := H.ren n hn (ω.up hb) (τ.up hb) (by subst h; rfl)
  st₁ ω τ h := H.st₁ (ω.up hb) (τ.up hb) (by subst h; rfl)
  un₁ ω τ h := H.un₁ (ω.up hb) (τ.up hb) (by subst h; rfl)
  st n hn ω τ h := H.st n hn (ω.up hb) (τ.up hb) (by subst h; rfl)
  un n hn ω τ h := H.un n hn (ω.up hb) (τ.up hb) (by subst h; rfl)
  leaf n hn ω τ h := H.leaf n hn (ω.up hb) (τ.up hb) (by subst h; rfl)

section
variable {n₀ : ℕ} {C ε r : ℝ} {U : (ℤ → (𝕋).P) → Set ℂ} {y : Seqz b → M} {F : ∀ ω, Tan (U ω)} {Λ : ∀ ω : Seqz b, Tan (U ω.1) → ℂ} {ℓ : ∀ ω : Seqz b, Tan (U ω.1) →L[ℂ] ℂ} {e : ∀ ω : Seqz b, Tan (U ω.1)}

/-- the linear functional of the slot of `ω` -/
def Lin (ℓ : ∀ ω : Seqz b, Tan (U ω.1) →L[ℂ] ℂ) (ω : Seqz b) : Sp b U →L[ℂ] ℂ := (ℓ ω).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun i : Sl b U => Tan i.1) (slot U ω))

/-- a vector in the slot of `ω` -/
def Dir {ω : Seqz b} (v : Tan (U ω.1)) : Sp b U := Pi.single (slot U ω) v

lemma dir_same {ω : Seqz b} (v : Tan (U ω.1)) : (Dir v : Sp b U) (slot U ω) = v := Pi.single_eq_same (M := fun i : Sl b U => Tan i.1) (slot U ω) v

lemma dir_smul {ω : Seqz b} (c : ℂ) (v : Tan (U ω.1)) : (Dir (c • v) : Sp b U) = c • Dir v := (ContinuousLinearMap.single ℂ (fun i : Sl b U => Tan i.1) (slot U ω)).map_smul c v

lemma dir_sub {ω : Seqz b} (v w : Tan (U ω.1)) : (Dir (v - w) : Sp b U) = Dir v - Dir w := (ContinuousLinearMap.single ℂ (fun i : Sl b U => Tan i.1) (slot U ω)).map_sub v w

lemma lin_apply (ω : Seqz b) (v : Sp b U) : Lin ℓ ω v = ℓ ω (v (slot U ω)) := rfl

lemma dir_norm [Slc b U] {ω : Seqz b} (v : Tan (U ω.1)) : ‖(Dir v : Sp b U)‖ = ‖v‖ := Pi.norm_single (G := fun i : Sl b U => Tan i.1) (i := slot U ω) v

lemma slot_le [Slc b U] (ω : Seqz b) (v : Sp b U) : ‖(v (slot U ω) : Tan (U ω.1))‖ ≤ ‖v‖ := norm_le_pi_norm v (slot U ω)

/-- the formula for the map near the horseshoe -/
def Rfe [Slc b U] (F : ∀ ω, Tan (U ω)) (ε₁ : ℝ) : Prop := ∀ ω τ : Seqz b, τ = Seqz.sft 1 ω → ∀ g ∈ ball (jn b F ω) ε₁, Rf b F ε₁ g = Dir (ω := τ) (Rop (bq 1 ω.1) (U τ.1) (g (slot U ω) : Tan (U ω.1))) ∧
  (g ∈ Od b F ε₁ → Dop (bq 1 ω.1) (U τ.1) (g (slot U ω) : Tan (U ω.1)))

/-- the derivatives of the iterates on the horseshoe -/
def Dfe [Slc b U] (F : ∀ ω, Tan (U ω)) (ε₁ : ℝ) : Prop := ∀ k : ℕ, 1 ≤ k → ∀ (ω τ : Seqz b), τ = Seqz.sft k ω → ∀ v, fderiv ℂ (Rf b F ε₁)^[k] (jn b F ω) v = Dir (ω := τ) (DR (bq k ω.1) (U τ.1) (F ω.1) (v (slot U ω)))

/-- **the horseshoe is a hyperbolic set for a single renormalization** -/
theorem Hy1.hyp [Slc b U] (H : Hy1 b n₀ C ε r U y F Λ ℓ e) : ∃ ε₁ > 0, Rfe (b := b) F ε₁ ∧ Dfe (b := b) F ε₁ ∧ ∃ C' : ℝ, HypSet (Od b F ε₁) (Rf b F ε₁) (Seqz.sft 1) (jn b F) (Lin ℓ) (fun ω => Dir (e ω)) C' r := by
  obtain ⟨hn, hC, hε, hr, hr1⟩ := H.pos
  obtain ⟨ε₁, h1, hf, hfd⟩ := H.rsy.rf_eq
  have hq : ∀ ω : Seqz b, 0 < bq 1 ω.1 := fun ω => bq_pos 1 ω.1
  have hdr : ∀ (ω : Seqz b) (g : Sp b U), Dop (bq 1 ω.1) (U (Seqz.sft 1 ω).1) (g (slot U ω)) → HasFDerivAt (Rsl (slot U ω) (slot U (Seqz.sft 1 ω)) (bq 1 ω.1)) _ g := fun ω g h => by
    obtain ⟨o1, o2, o3⟩ := sl_op (slot U (Seqz.sft 1 ω))
    obtain ⟨o4, -, o6⟩ := sl_op (slot U ω)
    exact rsl_der (rn_diff o1 o2 o3 o4 o6 (hq ω) h)
  have hdn : ∀ (ω : Seqz b) (g : Sp b U), Dop (bq 1 ω.1) (U (Seqz.sft 1 ω).1) (g (slot U ω)) → ∀ᶠ g' in 𝓝 g, Dop (bq 1 ω.1) (U (Seqz.sft 1 ω).1) (g' (slot U ω)) := fun ω g h => by
    obtain ⟨-, o2, o3⟩ := sl_op (slot U (Seqz.sft 1 ω))
    obtain ⟨o4, -, -⟩ := sl_op (slot U ω)
    exact (continuous_apply (slot U ω)).continuousAt.eventually (dn_open o4 o2 o3 h)
  have hfe : ∀ (ω : Seqz b), ∀ g ∈ ball (jn b F ω) ε₁, Rf b F ε₁ =ᶠ[𝓝 g] Rsl (slot U ω) (slot U (Seqz.sft 1 ω)) (bq 1 ω.1) := fun ω g hg => by
    filter_upwards [isOpen_ball.mem_nhds hg] with g' hg' using hf ω g' hg'
  have hren := fun ω : Seqz b => H.ren 1 le_rfl ω (Seqz.sft 1 ω) rfl
  have hdop : ∀ ω : Seqz b, Dop (bq 1 ω.1) (U (Seqz.sft 1 ω).1) (jn b F ω (slot U ω)) := fun ω => by rw [jn_same]; exact (hren ω).1
  have opn : IsOpen (Od b F ε₁) := isOpen_iff_mem_nhds.2 fun g ⟨ω, h1, h2⟩ => by
    filter_upwards [isOpen_ball.mem_nhds h1, hdn ω g h2] with g' a1 a2 using ⟨ω, a1, a2⟩
  have dif : DifferentiableOn ℂ (Rf b F ε₁) (Od b F ε₁) := fun g ⟨ω, h1, h2⟩ => ((hdr ω g h2).congr_of_eventuallyEq (hfe ω g h1)).differentiableAt.differentiableWithinAt
  have mem : ∀ ω, jn b F ω ∈ Od b F ε₁ := fun ω => ⟨ω, mem_ball_self h1, hdop ω⟩
  have conj : ∀ ω, Rf b F ε₁ (jn b F ω) = jn b F (Seqz.sft 1 ω) := fun ω => by
    rw [hf ω _ (mem_ball_self h1), Rsl, jn_same]
    exact congrArg (Pi.single (slot U (Seqz.sft 1 ω))) (hren ω).2
  have d1 : ∀ (ω τ : Seqz b), τ = Seqz.sft 1 ω → ∀ v, fderiv ℂ (Rf b F ε₁) (jn b F ω) v = Dir (ω := τ) (DR (bq 1 ω.1) (U τ.1) (F ω.1) (v (slot U ω))) := by
    rintro ω _ rfl v
    rw [((hdr ω _ (hdop ω)).congr_of_eventuallyEq (hfe ω _ (mem_ball_self h1))).fderiv, jn_same]; rfl
  have dk : Dfe (b := b) F ε₁ := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun ω τ h v => by rw [iterate_one]; exact d1 ω τ h v
    | succ k hk ih =>
      intro ω τ h v
      set σ := Seqz.sft k ω with hσ
      have h2 : τ = Seqz.sft 1 σ := by rw [h, hσ, Seqz.sft_sft]; push_cast; rfl
      rw [Nat.add_comm k 1, (der_iter (S := Seqz.sft 1) opn dif mem conj 1 k ω v).2, iterate_one, Seqz.sft_it, ih ω σ hσ, d1 σ τ h2, dir_same, Nat.add_comm 1 k]
      exact congrArg Dir (coc_of H.slc H.ren hk le_rfl hσ h2 _).symm
  refine ⟨ε₁, h1, fun ω τ h g hg => by subst h; exact ⟨hf ω g hg, hfd ω g hg⟩, dk, HypSet.of_ev (n₀ := n₀) opn dif (H.rsy.cont.isClosedEmbedding H.rsy.injv) mem conj ⟨hC, hr, hr1⟩ (fun ω => ⟨?_, ?_, ?_⟩) (fun ω v hv => ?_) (fun ω => ?_) (fun k hk ω v hv => ?_) fun k hk ω m hm => ?_⟩
  · rw [lin_apply, dir_same]; exact (H.ang ω).2.2
  · refine ContinuousLinearMap.opNorm_le_bound _ hC.le fun v => ?_
    exact ((ℓ ω).le_of_opNorm_le (H.ang ω).1 _).trans (by gcongr; exact slot_le ω v)
  · rw [dir_norm]; exact (H.ang ω).2.1
  · rw [d1 ω _ rfl, lin_apply, dir_same]; exact H.st₁ ω _ rfl _ hv
  · obtain ⟨m, hm⟩ := H.un₁ ω (Seqz.sft 1 ω) rfl
    exact ⟨m, by rw [d1 ω _ rfl, dir_same, hm, dir_smul]⟩
  · rw [dk k (hn.trans hk) ω _ rfl, dir_norm]
    exact (H.st k hk ω _ rfl _ hv).trans (by gcongr; exact slot_le ω v)
  · rw [dk k (hn.trans hk) ω _ rfl, dir_same, Seqz.sft_it, ← dir_smul] at hm
    refine H.un k hk ω _ rfl m ?_
    exact (dir_same _).symm.trans ((congrFun hm (slot U (Seqz.sft k ω))).trans (dir_same _))

/-! ## Orbits near the horseshoe -/

/-- **the orbit formula**: as long as the orbit of `g` stays near the orbit of `ω`, it is given by the renormalizations of the slot of `ω` -/
lemma orb_eq [Slc b U] {ε₁ ε₂ : ℝ} (hf : Rfe (b := b) F ε₁) (h21 : ε₂ ≤ ε₁) (hO : ∀ ω, ball (jn b F ω) ε₂ ⊆ Od b F ε₁) {ω : Seqz b} {g : Sp b U} {j : ℕ} (hj : 1 ≤ j) (hg : ∀ i < j, (Rf b F ε₁)^[i] g ∈ ball (jn b F (Seqz.sft i ω)) ε₂) :
    ∀ τ : Seqz b, τ = Seqz.sft j ω → Dop (bq j ω.1) (U τ.1) (g (slot U ω) : Tan (U ω.1)) ∧ (Rf b F ε₁)^[j] g = Dir (ω := τ) (Rop (bq j ω.1) (U τ.1) (g (slot U ω) : Tan (U ω.1))) := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro τ h
    have h0 := hg 0 one_pos
    rw [Nat.cast_zero, Seqz.sft_zero, iterate_zero_apply] at h0
    obtain ⟨a1, a2⟩ := hf ω τ h g (ball_subset_ball h21 h0)
    exact ⟨a2 (hO _ h0), by rw [iterate_one]; exact a1⟩
  | succ j hj ih =>
    intro τ h
    set σ := Seqz.sft j ω with hσ
    have h2 : τ = Seqz.sft 1 σ := by rw [h, hσ, Seqz.sft_sft]; push_cast; rfl
    obtain ⟨i1, i2⟩ := ih (fun i hi => hg i (hi.trans (Nat.lt_succ_self j))) σ hσ
    have h0 := hg j (Nat.lt_succ_self j)
    obtain ⟨a1, a2⟩ := hf σ τ h2 _ (ball_subset_ball h21 h0)
    have a2 := a2 (hO _ h0)
    rw [i2] at a1 a2
    rw [dir_same] at a1 a2
    obtain ⟨o1, -, z1⟩ := Slc.op (b := b) (U := U) ω.1 ω.2
    obtain ⟨o2, b2, z2⟩ := Slc.op (b := b) (U := U) σ.1 σ.2
    obtain ⟨o3, b3, z3⟩ := Slc.op (b := b) (U := U) τ.1 τ.2
    have hb : bq (j + 1) ω.1 = bq j ω.1 * bq 1 σ.1 := Seqz.bq_sft ω j 1
    have hD := i1.comp o1 o2 z1 z2 z3 b2 (bq_pos _ _) a2
    rw [hb]
    refine ⟨hD, ?_⟩
    rw [iterate_succ_apply', i2, a1]
    exact congrArg Dir (rn_comp o1 o2 z1 z2 z3 b2 b3 (bq_pos _ _) (bq_pos _ _) i1 a2 hD)

/-- a point of a slice is moved along the unstable vector to the class -/
lemma Hy1.slide (H : Hy1 b n₀ C ε r U y F Λ ℓ e) : ∃ s > 0, ∃ K > 0, ∀ ω : Seqz b, ∀ g ∈ ball (F ω.1) s, ‖Λ ω g‖ ≤ K * ‖g - F ω.1‖ ∧ ∃ t : ℂ, ‖t‖ ≤ K * ‖g - F ω.1‖ ∧ Λ ω (g + t • e ω) = 0 := by
  obtain ⟨-, hC, hε, -, -⟩ := H.pos
  set Q := 16 * C / ε ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  set s₀ := min (ε / 2) (1 / (2 * Q * C)) with hs₀
  have h0 : 0 < s₀ := lt_min (by positivity) (by positivity)
  have hQs : Q * s₀ * C ≤ 1 / 2 := by
    calc Q * s₀ * C ≤ Q * (1 / (2 * Q * C)) * C := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  have L := fun ω : Seqz b => (lin_near (f := Λ ω) (c := F ω.1) hε hC.le (H.an ω).1 (fun z hz => by rw [(H.an ω).2.1, sub_zero]; exact (H.an ω).2.2.2 z hz) h0 (by linarith [min_le_left (ε / 2) (1 / (2 * Q * C))])).2
  set K₀ := C + Q * s₀ with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  set s := min (s₀ / 2) (s₀ / (2 * (2 * K₀ * C + 1))) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  refine ⟨s, hs0, 2 * K₀, by positivity, fun ω g hg => ?_⟩
  have g0 := mem_ball_iff_norm.1 hg
  have g1 : g ∈ ball (F ω.1) s₀ := ball_subset_ball ((min_le_left _ _).trans (half_le_self h0.le)) hg
  have a1 : ‖Λ ω g‖ ≤ K₀ * ‖g - F ω.1‖ := by
    have h1 := L ω _ (mem_ball_self h0) g g1
    rw [(H.an ω).2.2.1.fderiv, (H.an ω).2.1, sub_zero] at h1
    have h2 := (ℓ ω).le_of_opNorm_le (H.ang ω).1 (g - F ω.1)
    have h3 : ‖Λ ω g‖ ≤ ‖Λ ω g - ℓ ω (g - F ω.1)‖ + ‖ℓ ω (g - F ω.1)‖ := by simpa using norm_add_le (Λ ω g - ℓ ω (g - F ω.1)) (ℓ ω (g - F ω.1))
    rw [hK₀, add_mul]; linarith
  refine ⟨a1.trans (by gcongr; linarith), ?_⟩
  have g2 : ∀ t : ℂ, ‖t‖ ≤ 2 * ‖Λ ω g‖ → g + t • e ω ∈ ball (F ω.1) s₀ := fun t ht => by
    rw [mem_ball_iff_norm, show g + t • e ω - F ω.1 = (g - F ω.1) + t • e ω by abel]
    have h1 : ‖t • e ω‖ ≤ 2 * (K₀ * s) * C := by
      rw [norm_smul]
      gcongr
      · exact ht.trans (by gcongr; exact a1.trans (by gcongr))
      · exact (H.ang ω).2.1
    have h2 : (2 * K₀ * C + 1) * s ≤ s₀ / 2 := by
      calc (2 * K₀ * C + 1) * s ≤ (2 * K₀ * C + 1) * (s₀ / (2 * (2 * K₀ * C + 1))) := by gcongr; exact min_le_right _ _
        _ = s₀ / 2 := by field_simp
    calc _ ≤ ‖g - F ω.1‖ + ‖t • e ω‖ := norm_add_le _ _
      _ < s + 2 * (K₀ * s) * C := by linarith
      _ = (2 * K₀ * C + 1) * s := by ring
      _ ≤ s₀ := by linarith
  have e0 : Λ ω (g + (0 : ℂ) • e ω) = Λ ω g := by rw [zero_smul, add_zero]
  obtain ⟨t, t1, t2⟩ := solve (φ := fun t => Λ ω (g + t • e ω)) (s := 2 * ‖Λ ω g‖) (fun t ht t' ht' => by
    have h1 := L ω _ (g2 t (mem_closedBall_zero_iff.1 ht)) _ (g2 t' (mem_closedBall_zero_iff.1 ht'))
    have h2 : g + t' • e ω - (g + t • e ω) = (t' - t) • e ω := add_smul_sub_add_smul _ _ _ _
    rw [(H.an ω).2.2.1.fderiv, h2, map_smul, (H.ang ω).2.2, smul_eq_mul, mul_one, norm_smul] at h1
    refine h1.trans ?_
    calc Q * s₀ * (‖t' - t‖ * ‖e ω‖) ≤ Q * s₀ * (‖t' - t‖ * C) := by gcongr; exact (H.ang ω).2.1
      _ = Q * s₀ * C * ‖t' - t‖ := by ring
      _ ≤ 1 / 2 * ‖t' - t‖ := by gcongr) (by simp only [e0]; exact le_rfl)
  simp only [e0] at t1
  exact ⟨t, t1.trans (by nlinarith), t2⟩

/-- the norm on the slot of a sequence -/
lemma dir_near [Slc b U] {τ : Seqz b} {k : Tan (U τ.1)} {c : ℝ} (h : ‖k - F τ.1‖ ≤ c) : ‖(Dir k : Sp b U) - jn b F τ‖ ≤ c := by
  have h1 : (jn b F τ : Sp b U) = Dir (F τ.1) := rfl
  rw [h1, ← dir_sub, dir_norm]; exact h

/-- **the maps of the class have orbits that converge to the orbit of the horseshoe** -/
theorem Hy1.orb [Slc b U] (H : Hy1 b n₀ C ε r U y F Λ ℓ e) {ε₁ ε₂ L : ℝ} (hf : Rfe (b := b) F ε₁) (h2 : 0 < ε₂) (h21 : ε₂ ≤ ε₁) (hO : ∀ ω, ball (jn b F ω) ε₂ ⊆ Od b F ε₁) (hs : ∀ ω, Rf b F ε₁ (jn b F ω) = jn b F (Seqz.sft 1 ω))
    (hL : 1 ≤ L) (hLip : ∀ ω, ∀ g ∈ ball (jn b F ω) ε₂, ‖Rf b F ε₁ g - Rf b F ε₁ (jn b F ω)‖ ≤ L * ‖g - jn b F ω‖) :
    ∃ δ > 0, ∃ C' > 0, ∀ ω, ∀ g ∈ ball (jn b F ω) δ, Λ ω (g (slot U ω)) = 0 → ∀ j : ℕ, (Rf b F ε₁)^[j] g ∈ ball (jn b F (Seqz.sft j ω)) ε₂ ∧ ‖(Rf b F ε₁)^[j] g - jn b F (Seqz.sft j ω)‖ ≤ C' * r ^ j := by
  obtain ⟨hn, hC, hε, hr, hr1⟩ := H.pos
  obtain ⟨K₀, hK₀⟩ := rate_small (C := C) hr hr1 (half_pos h2)
  set K := max K₀ n₀ with hK
  have hL0 : 0 < L := by linarith
  set δ := min ε (ε₂ / 2 / L ^ K) with hδ
  have hδ0 : 0 < δ := lt_min hε (by positivity)
  have hrK : 0 < r ^ K := by positivity
  refine ⟨δ, hδ0, C + ε₂ / r ^ K, by positivity, fun ω g hg h0 => ?_⟩
  have hgk : (g (slot U ω) : Tan (U ω.1)) ∈ ball (F ω.1) ε := by
    have h1 := slot_le ω (g - jn b F ω)
    rw [Pi.sub_apply, jn_same] at h1
    exact mem_ball_iff_norm.2 (h1.trans_lt ((mem_ball_iff_norm.1 hg).trans_le (min_le_left _ _)))
  have hsm : ∀ j ≤ K, L ^ j * δ < ε₂ := fun j hj => by
    calc L ^ j * δ ≤ L ^ K * (ε₂ / 2 / L ^ K) := by gcongr; exact min_le_right _ _
      _ = ε₂ / 2 := by field_simp
      _ < ε₂ := half_lt_self h2
  have a1 : ∀ j ≤ K, ‖(Rf b F ε₁)^[j] g - jn b F (Seqz.sft j ω)‖ ≤ L ^ j * δ := fun j => by
    induction j with
    | zero => intro _; rw [Nat.cast_zero, Seqz.sft_zero, pow_zero, one_mul]; exact (mem_ball_iff_norm.1 hg).le
    | succ j ih =>
      intro hj
      have i1 := ih (by omega)
      have i2 := hLip (Seqz.sft j ω) _ (mem_ball_iff_norm.2 (i1.trans_lt (hsm j (by omega))))
      have e1 : Seqz.sft 1 (Seqz.sft j ω) = Seqz.sft (j + 1 : ℕ) ω := by rw [Seqz.sft_sft]; push_cast; rfl
      rw [hs, e1, ← iterate_succ_apply' (Rf b F ε₁)] at i2
      exact i2.trans (by rw [pow_succ, mul_comm (L ^ j) L, mul_assoc]; gcongr)
  have a2 : ∀ j : ℕ, K < j → (∀ i < j, (Rf b F ε₁)^[i] g ∈ ball (jn b F (Seqz.sft i ω)) ε₂) → ‖(Rf b F ε₁)^[j] g - jn b F (Seqz.sft j ω)‖ ≤ C * r ^ j := fun j hj hi => by
    obtain ⟨-, b2⟩ := orb_eq hf h21 hO (by omega : 1 ≤ j) hi _ rfl
    rw [b2]
    exact dir_near (H.leaf j ((le_max_right _ _).trans hj.le) ω _ rfl _ hgk h0).2
  have a3 : ∀ j : ℕ, (Rf b F ε₁)^[j] g ∈ ball (jn b F (Seqz.sft j ω)) ε₂ := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases le_or_gt j K with hj | hj
      · exact mem_ball_iff_norm.2 ((a1 j hj).trans_lt (hsm j hj))
      · exact mem_ball_iff_norm.2 (((a2 j hj ih).trans (hK₀ j ((le_max_left _ _).trans hj.le))).trans_lt (half_lt_self h2))
  refine fun j => ⟨a3 j, ?_⟩
  have hrj : 0 < r ^ j := by positivity
  rcases le_or_gt j K with hj | hj
  · have b1 : r ^ K ≤ r ^ j := pow_le_pow_of_le_one hr.le hr1.le hj
    calc _ ≤ ε₂ := (mem_ball_iff_norm.1 (a3 j)).le
      _ = ε₂ / r ^ K * r ^ K := (div_mul_cancel₀ _ hrK.ne').symm
      _ ≤ (C + ε₂ / r ^ K) * r ^ j := by gcongr; linarith
  · exact (a2 j hj fun i _ => a3 i).trans (by gcongr; linarith [div_pos h2 hrK])

/-- **orbits near an orbit of the horseshoe are in the class** -/
theorem Hy1.conv [Slc b U] (H : Hy1 b n₀ C ε r U y F Λ ℓ e) {f : Sp b U → Sp b U} {O : Set (Sp b U)} {N : ℕ} {C' : ℝ} (HB : HypBlk O f^[N] (Seqz.sft 1)^[N] (jn b F) (Lin ℓ) (fun ω => Dir (e ω)) C') {ε₁ L δ : ℝ} (h1 : 0 < ε₁) (hδ : 0 < δ) (hc : HypBlk.Cne f^[N] (Seqz.sft 1)^[N] (jn b F) (Lin ℓ) (fun ω => Dir (e ω)) ε₁ L 1)
    (ho : ∀ ω, ∀ g ∈ ball (jn b F ω) δ, Λ ω (g (slot U ω)) = 0 → ∀ j : ℕ, f^[j] g ∈ ball (jn b F (Seqz.sft j ω)) ε₁) :
    ∃ ε₂ > 0, ε₂ ≤ ε₁ ∧ ∀ ω g, (∀ j : ℕ, f^[j] g ∈ ball (jn b F (Seqz.sft j ω)) ε₂) → Λ ω (g (slot U ω)) = 0 := by
  obtain ⟨-, hC, -, -, -⟩ := H.pos
  obtain ⟨s, hs, K, hK, sl⟩ := H.slide
  set ε₂ := min ε₁ (min s (δ / (1 + K * C))) with hε₂
  have h2 : 0 < ε₂ := lt_min h1 (lt_min hs (by positivity))
  refine ⟨ε₂, h2, min_le_left _ _, fun ω g hg => ?_⟩
  have g0 : ‖g - jn b F ω‖ < ε₂ := by have := hg 0; rw [Nat.cast_zero, Seqz.sft_zero] at this; exact mem_ball_iff_norm.1 this
  set a : Tan (U ω.1) := g (slot U ω) with ha
  have a0 : ‖a - F ω.1‖ ≤ ‖g - jn b F ω‖ := by
    have h3 := slot_le ω (g - jn b F ω)
    rwa [Pi.sub_apply, jn_same] at h3
  obtain ⟨-, t, t1, t2⟩ := sl ω a (mem_ball_iff_norm.2 (a0.trans_lt (g0.trans_le ((min_le_right _ _).trans (min_le_left _ _)))))
  set v : Sp b U := t • Dir (e ω) with hv
  have hv1 : ‖v‖ ≤ K * C * ‖g - jn b F ω‖ := by
    rw [hv, norm_smul, dir_norm]
    calc ‖t‖ * ‖e ω‖ ≤ K * ‖g - jn b F ω‖ * C := by gcongr; exacts [t1.trans (by gcongr), (H.ang ω).2.1]
      _ = _ := by ring
  have hvk : (v (slot U ω) : Tan (U ω.1)) = t • e ω := by rw [hv, ← dir_smul, dir_same]
  have b1 : g + v ∈ ball (jn b F ω) δ := by
    rw [mem_ball_iff_norm, show g + v - jn b F ω = (g - jn b F ω) + v by abel]
    calc ‖g - jn b F ω + v‖ ≤ (1 + K * C) * ‖g - jn b F ω‖ := (norm_add_le _ _).trans (by linarith)
      _ < (1 + K * C) * (δ / (1 + K * C)) := by gcongr; exact g0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      _ = δ := mul_div_cancel₀ _ (by positivity)
  have b2 := ho ω (g + v) b1 ((congrArg (fun q : Tan (U ω.1) => Λ ω (a + q)) hvk).trans t2)
  have l1 : Lin ℓ ω v = t := by rw [lin_apply, hvk, map_smul, (H.ang ω).2.2, smul_eq_mul, mul_one]
  have it : ∀ k g, (f^[N])^[k] g = f^[N * k] g := fun k g => by rw [iterate_mul]
  have is : ∀ k, ((Seqz.sft 1)^[N])^[k] ω = Seqz.sft (N * k : ℕ) ω := fun k => by rw [← iterate_mul, Seqz.sft_it]
  have e1 := HypBlk.no_cone hc HB (x := ω) (g := g) (g' := g + v) (fun k => by rw [it, is]; exact ball_subset_ball (min_le_left _ _) (hg _)) (fun k => by rw [it, is]; exact b2 _) (by
    rw [add_sub_cancel_left, l1, ← hv, sub_self, norm_zero]; positivity)
  have e2 : v = 0 := add_eq_left.1 e1
  have e3 : t = 0 := by rw [← l1, e2, map_zero]
  rwa [e3, zero_smul, add_zero] at t2

end

end MLC.Ar
