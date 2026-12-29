module

public import MLC.UbE
public import MLC.ArZY
public import MLC.QbB
public import MLC.QbG
public import MLC.QbJ

@[expose] public section

/-! # Beau bounds at primitive levels, for all periods

`prim_beau`: **there is an absolute `ν > 0`, and for each `μ > 0` a period `P₀`, such that for a quadratic-like map `g` of modulus `≥ μ` and class `x`, and any primitive copy of period `n ≥ P₀` that contains `x`,
the renormalization `g^n` has a quadratic-like restriction of modulus `≥ ν`.** The period `n` is the total one; the levels in between can be of any type, satellite levels of unbounded relative period included. -/

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ub
open MLC.Annul MLC.Harnack MLC.Mx MLC.Tun MLC.LitRen NoWanderingDomains
open MLC.HC (QL Kf Cls)
open MLC.Ck
open MLC.Funnel (IsDisk Emb lvl Sep ModGE)

/-! ## 1. Conformal images -/

/-- a separating ring is carried over by a conformal map of a neighborhood -/
theorem modGE_push {φ : ℂ → ℂ} {O V K : Set ℂ} (hO : IsOpen O) (hd : DifferentiableOn ℂ φ O) (hi : InjOn φ O) (hV : IsCompact (closure V)) (hVO : closure V ⊆ O) (hKV : K ⊆ V) {ν : ℝ} (h : ModGE V K ν) :
    ModGE (φ '' V) (φ '' K) ν := by
  obtain ⟨E, hE, hs⟩ := h
  have hVO' : V ⊆ O := subset_closure.trans hVO
  have mE : MapsTo E (Funnel.S ν) O := fun z hz => hVO' (hE.maps hz).1
  refine ⟨fun z => φ (E z), ⟨hd.comp hE.diff mE, fun z hz => by rw [hE.period z hz], fun z hz w hw e => hE.inj z hz w hw (hi (mE hz) (mE hw) e), fun z hz => ⟨mem_image_of_mem φ (hE.maps hz).1, ?_⟩⟩, fun y hy => ?_⟩
  · rintro ⟨u, hu, e⟩
    exact (hE.maps hz).2 (hi (hVO' (hKV hu)) (mE hz) e ▸ hu)
  · have hγ := Funnel.lvl_cpt hE hy
    have hγV : lvl E y ⊆ V := by rintro _ ⟨z, hz, rfl⟩; exact (hE.maps (show z.im ∈ Ioo 0 ν by rw [show z.im = y from hz]; exact hy)).1
    have e : lvl (fun z => φ (E z)) y = φ '' lvl E y := by simp only [Funnel.lvl, image_image]
    rintro _ ⟨a, ha, rfl⟩ b hb hbC
    rw [e] at hbC
    set C := connectedComponentIn (lvl E y)ᶜ a with hC
    have haγ : a ∈ (lvl E y)ᶜ := by rintro ⟨z, hz, he⟩; exact (hE.maps (show z.im ∈ Ioo 0 ν by rw [show z.im = y from hz]; exact hy)).2 (he ▸ ha)
    have hCV : C ⊆ V := fun u hu => by by_contra h; exact hs y hy a ha u h hu
    have hCo : IsOpen C := hγ.isClosed.isOpen_compl.connectedComponentIn
    have hcl : closure C ⊆ C ∪ lvl E y := fun u hu => by
      by_cases hu' : u ∈ lvl E y
      · exact .inr hu'
      · left
        have h1 : IsPreconnected (insert u C) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hu subset_closure)
        exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn haγ)) (insert_subset hu' (connectedComponentIn_subset _ _)) (mem_insert _ _)
    have hcc : IsCompact (closure C) := hV.of_isClosed_subset isClosed_closure (closure_mono hCV)
    have hccO : closure C ⊆ O := (closure_mono hCV).trans hVO
    have hop : IsOpen (φ '' C) := by
      rcases (hd.mono (hCV.trans hVO')).analyticOnNhd hCo |>.is_constant_or_isOpen isPreconnected_connectedComponentIn with ⟨w, hw⟩ | h1
      · exfalso
        obtain ⟨r, r0, hr⟩ := isOpen_iff.1 hCo a (mem_connectedComponentIn haγ)
        have h2 : a + (r / 2 : ℝ) ∈ C := hr (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
        have h3 := hi (hVO' (hCV h2)) (hVO' (hCV (mem_connectedComponentIn haγ))) ((hw _ h2).trans (hw _ (mem_connectedComponentIn haγ)).symm)
        have h4 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h3
        exact (half_pos r0).ne' (ofReal_eq_zero.1 h4)
      · exact h1 C Subset.rfl hCo
    have h5 : connectedComponentIn (φ '' lvl E y)ᶜ (φ a) ⊆ φ '' C := by
      have ha' : φ a ∈ (φ '' lvl E y)ᶜ := by
        rintro ⟨u, hu, he⟩
        exact haγ (hi (hVO' (hγV hu)) (hVO' (hKV ha)) he ▸ hu)
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hop ⟨φ a, mem_connectedComponentIn ha', mem_image_of_mem φ (mem_connectedComponentIn haγ)⟩ ?_
      rintro w ⟨hw, hw'⟩
      have h6 : closure (φ '' C) ⊆ φ '' closure C := closure_minimal (image_mono subset_closure) (hcc.image_of_continuousOn (hd.continuousOn.mono hccO)).isClosed
      obtain ⟨u, hu, rfl⟩ := h6 hw
      rcases hcl hu with h | h
      · exact mem_image_of_mem φ h
      · exact absurd (mem_image_of_mem φ h) (connectedComponentIn_subset _ _ hw')
    exact hb (image_mono hCV (h5 hbC))

/-- **the second derivative of an iterate** of a quadratic-like map at `0`, if the orbit does not return to `0` before -/
theorem iter_two {g : ℂ → ℂ} {X Y : Set ℂ} (hQ : QL g X Y) {n : ℕ} (hn : 1 ≤ n) (ho : ∀ i < n, g^[i] 0 ∈ X) (h0 : ∀ i, 1 ≤ i → i < n → g^[i] 0 ≠ 0) :
    AnalyticAt ℂ g^[n] 0 ∧ deriv g^[n] 0 = 0 ∧ deriv (deriv g^[n]) 0 ≠ 0 := by
  have hgan : ∀ z ∈ X, AnalyticAt ℂ g z := fun z hz => hQ.diff.analyticAt (hQ.isOpen.mem_nhds hz)
  have hgg : Ar.cj (Homeomorph.refl ℂ) g = g := by funext z; simp [Ar.cj]
  obtain ⟨a1, a2, a3⟩ : AnalyticAt ℂ g 0 ∧ deriv g 0 = 0 ∧ deriv (deriv g) 0 ≠ 0 := by
    have := Ar.cj_two (D := Homeomorph.refl ℂ) hQ rfl (by rw [hgg]; simpa using hQ.diff)
    rwa [hgg] at this
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  -- the outer iterate
  have key : ∀ j ≤ k, AnalyticAt ℂ g^[j] (g 0) ∧ deriv g^[j] (g 0) ≠ 0 := fun j => by
    induction j with
    | zero => exact fun _ => ⟨analyticAt_id, by rw [iterate_zero, deriv_id]; exact one_ne_zero⟩
    | succ j ih =>
      intro hj
      obtain ⟨b1, b2⟩ := ih (by omega)
      have hm : g^[j] (g 0) ∈ X := ho (j + 1) (by omega)
      have hne : g^[j] (g 0) ≠ 0 := h0 (j + 1) (by omega) (by omega)
      rw [iterate_succ']
      refine ⟨(hgan _ hm).comp b1, ?_⟩
      rw [deriv_comp _ (hgan _ hm).differentiableAt b1.differentiableAt]
      exact mul_ne_zero (fun h => hne (Ar.ql_crit hQ hm h)) b2
  obtain ⟨b1, b2⟩ := key k le_rfl
  have hd : deriv (g^[k] ∘ g) =ᶠ[𝓝 0] fun z => deriv g^[k] (g z) * deriv g z := by
    filter_upwards [a1.eventually_analyticAt, a1.continuousAt.eventually b1.eventually_analyticAt] with z h1 h2
    exact deriv_comp z h2.differentiableAt h1.differentiableAt
  rw [iterate_succ]
  refine ⟨b1.comp a1, by rw [hd.eq_of_nhds, a2, mul_zero], ?_⟩
  have c1 : DifferentiableAt ℂ (fun z => deriv g^[k] (g z)) 0 := (b1.deriv.comp a1).differentiableAt
  rw [hd.deriv_eq, deriv_fun_mul c1 a1.deriv.differentiableAt, a2, mul_zero, zero_add]
  exact mul_ne_zero b2 a3

/-! ## 2. Beau bounds -/

/-- **Beau bounds at primitive levels.** `ν` is absolute; `P₀` depends on the modulus of `g` only. -/
theorem prim_beau : ∃ ν > 0, ∀ μ > 0, ∃ P₀ : ℕ, ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y μ → ∀ x : M, Cls x g X → ∀ (n : ℕ) (t t' : ℝ) (r : ℂ), Po n t t' r → ¬ SameOrb t t' → (x : ℂ) ∈ Co n t t' r → P₀ ≤ n →
    ∀ d : M, HRes x n d → ∃ X' Y', JQL g^[n] X' Y' ∧ ModGe X' Y' ν ∧ Cls d g^[n] X' ∧ ∀ z ∈ X', ∀ i < n, g^[i] z ∈ X := by
  obtain ⟨ν, hν, H⟩ := res_q
  refine ⟨ν / 2, half_pos hν, fun μ hμ => ?_⟩
  obtain ⟨R, ρ, ρ₂, h2, hnf⟩ := Mx.nf hμ
  obtain ⟨K, δ, δ0, hst⟩ := Mx.uni_pair R ρ h2
  refine ⟨⌈1 / mrho ρ⌉₊, fun g X Y hQ ⟨m, hμm, hm⟩ x hx n t t' r Pr hso hxC hn d hd => ?_⟩
  obtain ⟨ψ, φ, χ, q, W, X₀, S, h0W, -, ⟨hw, hz⟩, hWX, hKW⟩ := hnf g X Y m hQ hm hμm hx.1
  have hCW : Cls x g W := by unfold Cls at hx ⊢; rwa [← hKW]
  obtain ⟨h, y, D⟩ := hst q S.pair hw hz (S.zero h0W)
  obtain rfl : y = x := Str.strUnique _ _ _ ⟨y, D.mem⟩ x S.ql (S.cls h0W D.mem D.cj D.hl) hCW |> congrArg Subtype.val
  have P := S.pair
  obtain ⟨Q, E⟩ := exists_exn P
  obtain ⟨V', V, Pdd, hVU, hM⟩ := H P E D Pr hso hxC (Nat.ceil_le.1 hn)
  have n1 : 1 ≤ n := by have := Pr.two_le; omega
  have ρ1 := P.lt_one
  have ρ0 := rho_nonneg P
  set U : Set ℂ := ball 0 ((1 + ρ) / 2) with hU
  have hUc : closedBall (0 : ℂ) ((1 + ρ) / 2) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have hU1 : U ⊆ ball 0 1 := ball_subset_closedBall.trans hUc
  have hV1 : V ⊆ ball 0 1 := hVU.trans hU1
  have hclV : closure V ⊆ closedBall 0 ((1 + ρ) / 2) := closure_minimal (hVU.trans ball_subset_closedBall) isClosed_closedBall
  have hV'V : V' ⊆ V := subset_closure.trans Pdd.sub
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have φd := S.tgt.diff
  have φi := S.tgt.inj
  have φ0 : φ (q 0) = 0 := by rw [S.φp b0, S.src.zero]
  -- the conjugacy `g ∘ φ = φ ∘ F`
  have hpre : ∀ z, Fq Q z ∈ U → φ z ∈ ψ '' TnE.Dk ρ ∧ φ z ∈ W ∧ g (φ z) = φ (Fq Q z) := fun z hz => by
    obtain ⟨w, w1, rfl⟩ := (pre_iff P E z).1 hz
    have w2 : ‖w‖ < 1 := by nlinarith [norm_nonneg w]
    have w3 := mem_ball_zero_iff.2 w2
    rw [S.φp w3, Fq_q P E w2.le]
    exact ⟨mem_image_of_mem ψ w1, S.mψ w3, S.dyn w w3⟩
  have it : ∀ z ∈ V', ∀ i ≤ n, g^[i] (φ z) = φ ((Fq Q)^[i] z) := fun z hz i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [iterate_succ_apply', ih (by omega), iterate_succ_apply']
      exact (hpre _ (Pdd.orb z hz i (by omega))).2.2
  have orb : ∀ z ∈ φ '' V', ∀ i < n, g^[i] z ∈ ψ '' TnE.Dk ρ ∧ g^[i] z ∈ W := by
    rintro _ ⟨z, hz, rfl⟩ i hi
    rw [it z hz i hi.le]
    have := hpre _ (Pdd.orb z hz i hi)
    exact ⟨this.1, this.2.1⟩
  have hmV : ∀ z ∈ V', (Fq Q)^[n] z ∈ V := fun z hz => Pdd.image ▸ mem_image_of_mem _ hz
  -- the disks
  have disk : ∀ A : Set ℂ, IsDisk A → A ⊆ U → IsDisk (φ '' A) ∧ Bornology.IsBounded (φ '' A) := fun A hA hAU => by
    have hb : Bornology.IsBounded (φ '' A) := ((isCompact_closedBall (0 : ℂ) ((1 + ρ) / 2)).image_of_continuousOn (φd.continuousOn.mono hUc)).isBounded.subset (image_mono (hAU.trans ball_subset_closedBall))
    exact ⟨(Mx.push_disk (h := Homeomorph.refl ℂ) φd φi hA (hAU.trans hU1) hb).1, hb⟩
  obtain ⟨dB, bB⟩ := disk V Pdd.disk hVU
  obtain ⟨dA, -⟩ := disk V' Pdd.disk' (hV'V.trans hVU)
  have hcA : IsCompact (φ '' closure V') := Pdd.cpt.image_of_continuousOn (φd.continuousOn.mono (Pdd.sub.trans hV1))
  have hclA : closure (φ '' V') ⊆ φ '' closure V' := closure_minimal (image_mono subset_closure) hcA.isClosed
  have h0A : (0 : ℂ) ∈ φ '' V' := ⟨q 0, Pdd.mem, φ0⟩
  -- the map
  have hgd : DifferentiableOn ℂ g^[n] (φ '' V') := fun z hz => by
    have h1 : ∀ i ≤ n, DifferentiableAt ℂ g^[i] z := fun i => by
      induction i with
      | zero => exact fun _ => differentiableAt_id
      | succ i ih =>
        intro hi
        rw [iterate_succ']
        exact DifferentiableAt.comp _ (S.ql.diff.differentiableAt (S.ql.isOpen.mem_nhds (orb z hz i (by omega)).2)) (ih (by omega))
    exact (h1 n le_rfl).differentiableWithinAt
  have hne : ∀ i, 1 ≤ i → i < n → g^[i] 0 ≠ 0 := fun i i1 i2 e => by
    have m1 : (Fq Q)^[i] (q 0) ∈ U := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [iterate_succ_apply']; exact Pdd.orb _ Pdd.mem j (by omega)
    refine Pdd.ne i i1 i2 (φi (hU1 m1) (hV1 (hV'V Pdd.mem)) ?_)
    rw [← it _ Pdd.mem i i2.le, φ0, e]
  obtain ⟨a1, a2, a3⟩ := iter_two S.ql n1 (fun i hi => (orb 0 h0A i hi).2) hne
  have hQn : QL g^[n] (φ '' V') (φ '' V) := by
    refine Primitive.ql_of_proper Fbr.base.riemann dA dB bB (hcA.of_isClosed_subset isClosed_closure hclA) (hclA.trans (image_mono Pdd.sub)) h0A hgd ?_ ?_ ?_ (div_ne_zero a3 two_ne_zero) (Ly.taylor2 a1 a2)
    · rw [image_image, ← Pdd.image, image_image]
      exact image_congr fun z hz => it z hz n le_rfl
    · intro C hC hCc
      have k1 : IsCompact (χ '' C) := hCc.image_of_continuousOn (S.dχ.continuousOn.mono (hC.trans (by rw [← S.tgt.image]; exact image_mono hV1)))
      have k2 : ∀ z ∈ V, φ z ∈ C ↔ z ∈ χ '' C := fun z hz => by
        constructor
        · exact fun hc => ⟨φ z, hc, S.left z (hV1 hz)⟩
        · rintro ⟨c, hc, rfl⟩
          obtain ⟨u, hu, rfl⟩ := hC hc
          rwa [S.left u (hV1 hu)]
      have k3 : χ '' C ⊆ V := by
        rintro _ ⟨c, hc, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hC hc
        rwa [S.left u (hV1 hu)]
      have k4 := Pdd.proper _ k3 k1
      have k5 : φ '' V' ∩ g^[n] ⁻¹' C = φ '' (V' ∩ (Fq Q)^[n] ⁻¹' (χ '' C)) := by
        ext w; constructor
        · rintro ⟨⟨z, hz, rfl⟩, hw⟩
          rw [mem_preimage, it z hz n le_rfl] at hw
          exact ⟨z, ⟨hz, (k2 _ (hmV z hz)).1 hw⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hw⟩, rfl⟩
          exact ⟨mem_image_of_mem _ hz, by rw [mem_preimage, it z hz n le_rfl]; exact (k2 _ (hmV z hz)).2 hw⟩
      rw [k5]; exact k4.image_of_continuousOn (φd.continuousOn.mono (inter_subset_left.trans (hV'V.trans hV1)))
    · rintro _ ⟨z, hz, rfl⟩ e
      rw [← φ0, it z hz n le_rfl, it _ Pdd.mem n le_rfl] at e
      rw [Pdd.crit z hz (φi (hV1 (hmV z hz)) (hV1 (hmV _ Pdd.mem)) e), φ0]
  -- the class
  have C0 := Ar.cnj_of S D.cj D.hl
  have hBX : φ '' V ⊆ X₀ := by rw [← S.tgt.image]; exact image_mono hV1
  have hE := fun z hz i hi => (orb z hz i hi).1
  obtain ⟨hQy, hKf⟩ := Ar.ql_push C0.isOpen C0.cont C0.inj C0.zero C0.dyn n1 hQn hBX hE
  have h0K : (0 : ℂ) ∈ Kf g^[n] (φ '' V') := fun k => by
    have : ∀ k, (g^[n])^[k] 0 = φ (((Fq Q)^[n])^[k] (q 0)) := fun k => by
      induction k with
      | zero => exact φ0.symm
      | succ k ih => rw [iterate_succ_apply', ih, it _ (Pdd.stay k) n le_rfl, iterate_succ_apply']
    rw [this]; exact mem_image_of_mem φ (Pdd.stay k)
  set A' := (fun z => h (χ z)) '' (φ '' V') with hA'
  have h0K' : (0 : ℂ) ∈ Kf (MLC.f (x : ℂ))^[n] A' := by rw [hKf]; exact ⟨0, h0K, C0.zero⟩
  have hcn : IsConnected (Kf (MLC.f (x : ℂ))^[n] A') := ⟨⟨0, h0K'⟩, McL.QE.conn hQy (Pseudo.f_iter_diff (x : ℂ) n).continuous (Pseudo.isOpenMap_iter (x : ℂ) n) h0K'⟩
  have e1 := Tn.kn_of (by omega) hQy h0K' hcn
  have hdA : Cls d (MLC.f (x : ℂ))^[n] A' := by
    obtain ⟨U₁, V₁, u1, u2⟩ := hd
    have e2 := Tn.kn_of (by omega) u1 u2.1 u2.2.1
    unfold Cls at u2 ⊢
    rwa [← e1, e2]
  have hcl := C0.pull n1 hQn hBX hE (fun z hz => ⟨hBX (hQn.subset (hz 0)), ?_⟩) hdA
  swap
  · have h3 : h (χ z) ∈ FJ (x : ℂ) := Ar.kf_fj n1 hQy (by rw [hKf]; exact ⟨z, hz, rfl⟩)
    rw [← D.cj.img] at h3
    obtain ⟨u, hu, e⟩ := h3
    rw [mem_preimage, ← h.injective e]; exact hu
  -- the modulus
  have hM' : ModGE (φ '' V) (closure (φ '' V')) ν :=
    (modGE_push isOpen_ball φd φi ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hclV) (hclV.trans hUc) Pdd.sub hM).anti hclA
  obtain ⟨X', Y', c1, c2, c3, c4⟩ := Mx.jql_mod hQn bB hν hM'
  exact ⟨X', Y', c1, c3, by unfold Cls at hcl ⊢; rwa [c2], fun z hz i hi => hWX (orb z (Ar.ql_sub hQn c1.ql c4 hz) i hi).2⟩

/-- the class exists -/
lemma exists_hres {n : ℕ} {t t' : ℝ} {r : ℂ} (P : Po n t t' r) (hs : ¬ SameOrb t t') {x : ℂ} (hx : x ∈ Co n t t' r) : ∃ d : M, HRes x n d := by
  obtain ⟨τ, T⟩ := Tn.dht n t t' r P
  rw [← T.img] at hx
  obtain ⟨_, ⟨d, rfl⟩, rfl⟩ := hx
  exact ⟨d, T.cls d (.inr hs)⟩

end MLC.Ub
