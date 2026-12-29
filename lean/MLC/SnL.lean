module

public import MLC.SnK

@[expose] public section

/-! # Escaping maps, IX: chains between the levels

* `Wi.cvp`: the maps of the level before the levels of a slice converge for parameters with small coordinates;
* **`Wi.chain`: for a sequence of levels with a slice and parameters with small coordinates and an escaping critical point, chains with a bounded number of steps that avoid the parameters without escape at the levels `n k` lead to parameters without escape at the levels before.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ} {r : ℕ} {ε B' δ' θ' τ : ℝ}

lemma per_kf {g : ℂ → ℂ} {X : Set ℂ} {z : ℂ} {q : ℕ} (hq : 0 < q) (h : g^[q] z = z) (hX : ∀ i ≤ q, g^[i] z ∈ X) : z ∈ Kf g X := fun n => by
  have h1 : g^[n % q + q * (n / q)] z = g^[n % q] z := by rw [iterate_add_apply, iterate_mul, iterate_fixed h]
  rw [← Nat.mod_add_div n q, h1]
  exact hX _ (Nat.mod_lt _ hq).le

/-- near maps with errors tending to `0` converge -/
lemma nr_cv' (hδ : 0 < δ) (hθ : θ < 1) {S : ℕ → Co} {s : Co} (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (h0 : 0 ∈ Kf (G s) (src s)) {R : ℕ → ℂ → ℂ} {r : ℕ} (hR : ∀ η > 0, ∀ᶠ k in atTop, Nr r η (S k) (R k)) :
    Cv R (G s) (Stay (G s) (src s) r) := by
  have ho := (stay_dom (ql_G hθ hs) h0 r).1
  refine ⟨ho, (G_diff hs).mono fun z hz => hz 0 (Nat.zero_le _), fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨P, hP, Q, hQ, h2⟩ := eventually_prod_iff.1 (stay_joint hδ hS hs hl r hw)
    obtain ⟨ρ, h3, h4⟩ := Metric.mem_nhds_iff.1 (inter_mem (show {x | Q x} ∈ 𝓝 w from hQ) (ho.mem_nhds hw))
    refine ⟨ρ, h3, fun z hz => (h4 hz).2, ?_⟩
    filter_upwards [hP, hR 1 one_pos] with k hk hk' using hk'.diff.mono fun z hz => h2 hk (h4 hz).1
  · have h1 := (box_cv hδ hS hs hl).lim w (hw 0 (Nat.zero_le _))
    have h2 : Tendsto (fun u : ℕ × ℂ => R u.1 u.2 - G (S u.1) u.2) (atTop ×ˢ 𝓝 w) (𝓝 0) := Metric.tendsto_nhds.2 fun η hη => by
      filter_upwards [stay_joint hδ hS hs hl r hw, (hR (η / 2) (by positivity)).prod_inl _] with u u1 u2
      rw [dist_zero_right]
      exact (u2.near _ u1).trans_lt (by linarith)
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3.congr fun u => by ring

/-- sequences in `(atTop × 𝓝 0) × 𝓝 w` with a property that holds eventually -/
lemma seq3 {p : ℕ → ℂ → Prop} (hp : ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝 0, p q.1 q.2) {w : ℂ} {P : (ℕ × ℂ) × ℂ → Prop}
    (h : ∀ (k : ℕ → ℕ) (t v : ℕ → ℂ), Tendsto k atTop atTop → Tendsto t atTop (𝓝 0) → Tendsto v atTop (𝓝 w) → (∀ j, p (k j) (t j)) → ∃ᶠ j in atTop, P ((k j, t j), v j)) : ∀ᶠ q in (atTop ×ˢ 𝓝 (0 : ℂ)) ×ˢ 𝓝 w, P q := by
  by_contra hcon
  obtain ⟨q, q1, q2⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hcon).and_eventually (hp.prod_inl _))
  have q3 := tendsto_fst.comp q1
  obtain ⟨j, hj⟩ := (h (fun j => (q j).1.1) (fun j => (q j).1.2) (fun j => (q j).2) (tendsto_fst.comp q3) (tendsto_snd.comp q3) (tendsto_snd.comp q1) fun j => (q2 j).2).exists
  exact (q2 j).1 hj

section
variable {u : ℕ → Tr b B δ θ} {n L : ℕ → ℕ} {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ} {κ : ℝ} {ψ : ℕ → ℂ → ℂ}
  (W : Wi b B δ θ r ε B' δ' θ' τ Tr.X Tr.L Tr.Z Tr.D u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃)
include W

/-- **the maps of the level before converge** -/
theorem Wi.cvp (hψ : ∀ᶠ k in atTop, Crd Tr.X Tr.L Tr.Z Tr.D u n r ε τ Λ κ (ψ k) k) (hκ : 0 < κ) (hL : ∀ k, L k ≤ n k) {σ' : Co} (hσ' : σ' ∈ Box B δ θ) (hS : Tendsto (fun k => (u k).S (L k)) atTop (𝓝 σ')) (h0 : 0 ∈ Kf (G σ') (src σ'))
    {k : ℕ → ℕ} {t : ℕ → ℂ} (hk : Tendsto k atTop atTop) (ht : Tendsto t atTop (𝓝 0)) (h : ∀ j, t j ∈ ball (0 : ℂ) (κ / 2) ∧ Crd Tr.X Tr.L Tr.Z Tr.D u n r ε τ Λ κ (ψ (k j)) (k j)) :
    Cv (fun j => Ret (lp (u (k j)).l (L (k j))) (ψ (k j) (t j))) (G σ') (Stay (G σ') (src σ') r) :=
  nr_cv' W.K.hδ W.K.hθ (fun j => (W.K.tw (u (k j))).lv.box _) hσ' (hS.comp hk) h0 fun η hη => ((W.tend' hψ hκ hk ht h).1 η hη).mono fun j hj => hj _ (hL _)

omit W in
/-- a level in terms of the level before -/
lemma ret_link {l : ℕ → (𝕋).P} {L : ℕ} {c : ℂ} (hA : A (lp l L) c ≠ 0) (hA' : A (lp l (L + 1)) c ≠ 0) :
    ar ((𝕋).period (l (L + 1))) (Ret (lp l L) c) ≠ 0 ∧ (∀ (j : ℕ) (z : ℂ), (Ret (lp l (L + 1)) c)^[j] z = ar ((𝕋).period (l (L + 1))) (Ret (lp l L) c) * (Ret (lp l L) c)^[(𝕋).period (l (L + 1)) * j] (z / ar ((𝕋).period (l (L + 1))) (Ret (lp l L) c))) ∧
      ∀ (m : ℕ) (w : ℂ), (Ret (lp l L) c)^[m] (w / ar ((𝕋).period (l (L + 1))) (Ret (lp l L) c)) = A (lp l L) c * (f c)^[lp l L * m] (w / A (lp l (L + 1)) c) := by
  obtain ⟨h1, h2⟩ := ret_ren hA hA'
  refine ⟨h1, fun j z => ?_, fun m w => ?_⟩
  · rw [h2, ren, sc_iterate (inv_ne_zero h1), inv_inv, ← iterate_mul, div_eq_inv_mul]
  · have h3 : A (lp l (L + 1)) c = A (lp l L) c * ar ((𝕋).period (l (L + 1))) (Ret (lp l L) c) := by rw [lp_succ]; exact A_mul (lp_pos l L) (one_le_two.trans ((𝕋).two_le_period _)) hA
    rw [Ret, sc_iterate (inv_ne_zero hA), inv_inv, ← iterate_mul, ← Ret, h3]
    congr 2
    field_simp

omit W in
lemma Sys.le {l l' : Filter ℕ} (h : l' ≤ l) {γ : ℕ → ℂ → Tan U} {C : ℕ → ℂ → ℂ} {E : ℕ → Set ℂ} (A : Sys l Q T h₀ κ γ C E) : Sys l' Q T h₀ κ γ C E where
  bs := A.bs
  hκ := A.hκ
  zero := h A.zero
  conn := A.conn
  dγ := h A.dγ
  dC := h A.dC
  iC := h A.iC
  lim := A.lim.mono_left (Filter.prod_mono_left _ h)
  esc := Filter.prod_mono_left _ h A.esc
  spd P hP hPQ := Filter.prod_mono_left _ h (A.spd P hP hPQ)

/-- **the chains** -/
theorem Wi.chain (Sl : Slice y₀ U Q h₀) (hno : ∀ v, fderiv ℂ (Λ y₀) h₀ v ≠ 0 → ∀ N, IsOpen N → Kf (fn h₀) (cs (fn h₀) U Q) ⊆ N → N ⊆ U → ¬ Fo h₀ v N) (hκ : 0 < κ) (hψ : ∀ᶠ k in atTop, Crd Tr.X Tr.L Tr.Z Tr.D u n r ε τ Λ κ (ψ k) k)
    (hn : ∀ k, n k = L k + 1) {i : (𝕋).P} (hi : ∀ k, (u k).l (n k) = i) {σ' σ : Co} {y₀' : M} {a : ℂ} (hS' : Tendsto (fun k => (u k).S (L k)) atTop (𝓝 σ')) (hS : Tendsto (fun k => (u k).S (n k)) atTop (𝓝 σ)) (P : Pr b B δ θ i σ' σ y₀' y₀ a) (hy : Bty b y₀')
    {ε₀ : ℝ} (hε : ε ≤ ε₀) {t : ℕ → ℂ} (ht : Tendsto t atTop (𝓝 0)) (h0 : ∀ᶠ k in atTop, 0 ∉ Kf (fn (hR (lp (u k).l (n k)) U (ψ k (t k)))) (cs (fn (hR (lp (u k).l (n k)) U (ψ k (t k)))) U Q)) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) :
    ∃ J, ∀ᶠ k in (𝒰 : Filter ℕ), ∃ z', Hops (closure (Nesc r ε₀ τ (u k) (n k))) J (ψ k (t k)) z' ∧ z' ∈ Nesc r ε₀ τ (u k) (L k) := by
  have hθ := W.K.hθ
  have hδ := W.K.hδ
  have Q₀ := ql_G hθ P.b₀
  have ha := P.ne hθ
  have hgood : Good U Q T h₀ := Graph.good' W.gr (mem_ball_self W.gr.hρ)
  -- the filled set of the center
  obtain ⟨us1, us2⟩ := W.us id σ tendsto_id P.b₁ hS
  have hK₀ : Kf (fn h₀) (cs (fn h₀) U Q) = Kf (G σ) (src σ) := by
    rw [kf_slice us2 W.tq hgood us1 ?_ W.qu, kf_stay_eq]
    rw [kf_stay_eq]
    exact (kf_stay r₃).trans (W.stay_lim (κ := id) tendsto_id P.b₁ hS)
  have hQo : IsOpen Q := by
    obtain ⟨χ, R, h1, h2, h3, h4⟩ := Sl.diskQ
    rw [← h4]; exact Pt.inj_open (h2.mono (ball_subset_ball h1.le)) (h3.mono (ball_subset_ball h1.le)) isOpen_ball
  -- the target
  obtain ⟨r₀, hr₀, hr₀', ht₀, m, hm⟩ := exists_tgt hθ P hy hQo (by rw [← hK₀]; exact Kf_subset.trans hgood.ql.subset)
  have hO := (stay_dom Q₀ P.c₀.1 (r + m)).1
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 (hO.preimage (continuous_id.div_const a)) r₀ (kf_stay _ ht₀)
  have hst : ∀ w ∈ ball r₀ ρ, ∀ i ≤ m, (G σ')^[i] (w / a) ∈ Stay (G σ') (src σ') r := fun w hw i hi k hk => by
    rw [← iterate_add_apply]; exact hρO hw _ (by omega)
  -- the coordinates
  have hgd : ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝 0, q.2 ∈ ball (0 : ℂ) (κ / 2) ∧ Crd Tr.X Tr.L Tr.Z Tr.D u n r ε τ Λ κ (ψ q.1) q.1 :=
    ((show ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball (0 : ℂ) (κ / 2) from ball_mem_nhds 0 (by positivity)).prod_inr _).and (hψ.prod_inl _)
  have hcv : ∀ {k : ℕ → ℕ} {t : ℕ → ℂ}, Tendsto k atTop atTop → Tendsto t atTop (𝓝 0) → (∀ j, t j ∈ ball (0 : ℂ) (κ / 2) ∧ Crd Tr.X Tr.L Tr.Z Tr.D u n r ε τ Λ κ (ψ (k j)) (k j)) →
      Cv (fun j => Ret (lp (u (k j)).l (L (k j))) (ψ (k j) (t j))) (G σ') (Stay (G σ') (src σ') r) := fun hk ht h => W.cvp hψ hκ (fun k => by rw [hn]; omega) P.b₀ hS' P.c₀.1 hk ht h
  -- the algebra of the two levels
  have hlk : ∀ k, ∀ c ∈ On Tr.L Tr.Z r ε Tr.X τ (u k) (n k), A (lp (u k).l (L k)) c ≠ 0 ∧ A (lp (u k).l (n k)) c ≠ 0 ∧ ar ((𝕋).period i) (Ret (lp (u k).l (L k)) c) ≠ 0 ∧
      (∀ (j : ℕ) (z : ℂ), (Ret (lp (u k).l (n k)) c)^[j] z = ar ((𝕋).period i) (Ret (lp (u k).l (L k)) c) * (Ret (lp (u k).l (L k)) c)^[(𝕋).period i * j] (z / ar ((𝕋).period i) (Ret (lp (u k).l (L k)) c))) ∧
      ∀ (m : ℕ) (w : ℂ), (Ret (lp (u k).l (L k)) c)^[m] (w / ar ((𝕋).period i) (Ret (lp (u k).l (L k)) c)) = A (lp (u k).l (L k)) c * (f c)^[lp (u k).l (L k) * m] (w / A (lp (u k).l (n k)) c) := fun k c hc => by
    have h1 := (hc.2 (L k) (by rw [hn]; omega)).1
    have h2 := (hc.2 (n k) le_rfl).1
    have h3 := hi k
    rw [hn] at h2 h3 ⊢
    have := ret_link (l := (u k).l) h1 h2
    rw [h3] at this
    exact ⟨h1, h2, this⟩
  have hcO : ∀ {k : ℕ} {t : ℂ}, t ∈ ball (0 : ℂ) (κ / 2) → Crd Tr.X Tr.L Tr.Z Tr.D u n r ε τ Λ κ (ψ k) k → ψ k t ∈ On Tr.L Tr.Z r ε Tr.X τ (u k) (n k) := fun ht h => h.2.2.1 (ball_subset_ball (by linarith) ht)
  have hq2 := (𝕋).two_le_period i
  have hlim : ∀ {k : ℕ → ℕ} {t v : ℕ → ℂ} {w : ℂ}, w ∈ ball r₀ ρ → Tendsto k atTop atTop → Tendsto t atTop (𝓝 0) → Tendsto v atTop (𝓝 w) → (∀ j, t j ∈ ball (0 : ℂ) (κ / 2) ∧ Crd Tr.X Tr.L Tr.Z Tr.D u n r ε τ Λ κ (ψ (k j)) (k j)) →
      ∀ i' ≤ m, Tendsto (fun j => (Ret (lp (u (k j)).l (L (k j))) (ψ (k j) (t j)))^[i'] (v j / ar ((𝕋).period i) (Ret (lp (u (k j)).l (L (k j))) (ψ (k j) (t j))))) atTop (𝓝 ((G σ')^[i'] (w / a))) := fun {k t v w} hw hk ht hv h i' hi' => by
    have C := hcv hk ht h
    have h1 := C.ar (q := (𝕋).period i) (fun j _ => kf_stay r (kf_iter P.c₀.1 j)) (by omega)
    rw [← P.ar] at h1
    exact C.orb (hv.div h1 ha) i' fun j hj => hst w hw j (by omega)
  set Z : ℕ → ℂ → ℂ → ℂ := fun k t w => A (lp (u k).l (L k)) (ψ k t) * (f (ψ k t))^[lp (u k).l (L k) * m] (w / A (lp (u k).l (n k)) (ψ k t)) with hZ
  -- the system
  have A₀ := (W.sys Sl hno hκ hψ (E := fun k => closure (Nesc r ε₀ τ (u k) (n k))) (by
    filter_upwards [(W.esc hψ hε).prod_inl _, (show ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball (0 : ℂ) κ from ball_mem_nhds 0 hκ).prod_inr _] with q q1 q2 using q1 _ q2)).le h𝒰
  have hle : ((𝒰 : Filter ℕ) ×ˢ 𝓝 (0 : ℂ)) ≤ atTop ×ˢ 𝓝 0 := Filter.prod_mono_left _ h𝒰
  obtain ⟨J, hJ⟩ := A₀.reach rfl (ht.mono_left h𝒰) (h𝒰 h0) (r₀ := r₀) ⟨hr₀, by rw [hK₀]; exact hr₀'⟩ (Z := Z) (Z₀ := fun w => (G σ')^[m] (w / a)) hρ (fun w hw => by
      have C : Cv (fun _ : ℕ => G σ') (G σ') (Stay (G σ') (src σ') r) := nr_cv' hδ hθ (S := fun _ => σ') (fun _ => P.b₀) P.b₀ tendsto_const_nhds P.c₀.1 fun η hη => .of_forall fun _ => ⟨(G_diff P.b₀).mono fun z hz => hz 0 (Nat.zero_le _), fun z _ => by rw [sub_self, norm_zero]; exact hη.le⟩
      have h1 := (C.dit (tendsto_const_nhds (x := w / a)) m fun j hj => hst w hw j hj.le).1
      exact (h1.comp w ((differentiableAt_id).div_const a)).differentiableWithinAt) (fun w hw => by
      refine Tendsto.mono_left ?_ (Filter.prod_mono_left _ hle)
      refine Metric.tendsto_nhds.2 fun η hη => seq3 (p := fun k t => t ∈ ball (0 : ℂ) (κ / 2) ∧ Crd Tr.X Tr.L Tr.Z Tr.D u n r ε τ Λ κ (ψ k) k) hgd fun k t v hk ht hv h => ?_
      refine Eventually.frequently ?_
      filter_upwards [(hlim hw hk ht hv h m le_rfl).eventually (ball_mem_nhds _ hη)] with j hj
      rw [(hlk (k j) _ (hcO (h j).1 (h j).2)).2.2.2.2 m (v j)] at hj
      exact hj) ⟨κ / 2, by positivity, h𝒰 (by
        filter_upwards [hψ] with k k1 q hq
        obtain ⟨h1, h2, -⟩ := hlk k _ (hcO hq.1 k1)
        have d1 : DifferentiableAt ℂ (ψ k) q.1 := k1.1.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hq.1))
        have d2 : DifferentiableAt ℂ (fun p : ℂ × ℂ => ψ k p.1) q := d1.comp q differentiableAt_fst
        have d3 : ∀ N, DifferentiableAt ℂ (fun p : ℂ × ℂ => A N (ψ k p.1)) q := fun N => (A_diff N _).comp q d2
        have d4 : DifferentiableAt ℂ (fun p : ℂ × ℂ => (ψ k p.1, p.2 / A (lp (u k).l (n k)) (ψ k p.1))) q := by
          have d5 : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.2 / A (lp (u k).l (n k)) (ψ k p.1)) q := by
            simp only [div_eq_mul_inv]
            exact differentiableAt_snd.mul ((d3 (lp (u k).l (n k))).inv h2)
          exact d2.prodMk d5
        exact ((d3 _).mul ((DynR.iter_an (lp (u k).l (L k) * m) (ψ k q.1, q.2 / A (lp (u k).l (n k)) (ψ k q.1))).differentiableAt.comp q d4)).differentiableWithinAt)⟩ hm (fun h1 => by
      -- the function is not constant
      have h2 : ∀ᶠ z in 𝓝 (r₀ / a), z ∈ Kf (G σ') (src σ') := by
        have h3 : Tendsto (fun z : ℂ => z * a) (𝓝 (r₀ / a)) (𝓝 r₀) := by have := (continuous_mul_const a).tendsto (r₀ / a); rwa [div_mul_cancel₀ _ ha] at this
        filter_upwards [h3.eventually (h1.and (ball_mem_nhds r₀ hρ))] with z ⟨z1, z2⟩ N
        rw [mul_div_cancel_right₀ _ ha] at z1
        rcases le_or_gt N m with h4 | h4
        · have := hst _ z2 N h4 0 (Nat.zero_le _)
          rwa [mul_div_cancel_right₀ _ ha] at this
        · obtain ⟨p, rfl⟩ : ∃ p, N = p + m := ⟨N - m, by omega⟩
          rw [iterate_add_apply, z1]; exact P.c₀.1 p
      have h3 : r₀ / a ∈ interior (Kf (G σ') (src σ')) := mem_interior_iff_mem_nhds.2 h2
      rw [kf_int hy P.c₀] at h3
      exact h3)
  -- orbits near the target
  have hnear : ∀ᶠ q in (atTop ×ˢ 𝓝 (0 : ℂ)) ×ˢ 𝓝 r₀, ∀ i' ∈ Finset.range (m + 1), (Ret (lp (u q.1.1).l (L q.1.1)) (ψ q.1.1 q.1.2))^[i'] (q.2 / ar ((𝕋).period i) (Ret (lp (u q.1.1).l (L q.1.1)) (ψ q.1.1 q.1.2))) ∈ Stay (G ((u q.1.1).S (L q.1.1))) (src ((u q.1.1).S (L q.1.1))) r := by
    refine (Filter.eventually_all_finset _).2 fun i' hi' => seq3 (p := fun k t => t ∈ ball (0 : ℂ) (κ / 2) ∧ Crd Tr.X Tr.L Tr.Z Tr.D u n r ε τ Λ κ (ψ k) k) hgd fun k t v hk ht hv h => Eventually.frequently ?_
    have hi'' : i' ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi')
    have h1 := hlim (mem_ball_self hρ) hk ht hv h i' hi''
    have h2 := stay_joint hδ (S := fun j => (u (k j)).S (L (k j))) (fun j => (W.K.tw (u (k j))).lv.box _) P.b₀ (hS'.comp hk) r (hst r₀ (mem_ball_self hρ) i' hi'')
    exact (tendsto_id.prodMk h1).eventually h2
  obtain ⟨X, hX, Y, hY, hXY⟩ := eventually_prod_iff.1 hnear
  obtain ⟨X₁, hX₁, X₂, hX₂, hX'⟩ := eventually_prod_iff.1 hX
  obtain ⟨ρ₁, hρ₁, hY'⟩ := Metric.eventually_nhds_iff_ball.1 hY
  obtain ⟨η₁, hη₁, hX₂'⟩ := Metric.eventually_nhds_iff_ball.1 hX₂
  refine ⟨J, ?_⟩
  filter_upwards [hJ ρ₁ hρ₁ (min η₁ (κ / 2)) (by positivity), h𝒰 hX₁, h𝒰 hψ, h𝒰 W.sub] with k ⟨t', ht', N, hN, ho, hz, hc⟩ k2 k3 k4
  have ht2 := ball_subset_ball (min_le_right _ _) ht'
  set c := ψ k t' with hcd
  have hcn := hcO ht2 k3
  obtain ⟨hA, hA', hα, hRj, hRm⟩ := hlk k c hcn
  set R' := Ret (lp (u k).l (L k)) c with hR'
  set α := ar ((𝕋).period i) R' with hαd
  have hU : ∀ z ∈ closure U, fn (hR (lp (u k).l (n k)) U c) z = Ret (lp (u k).l (n k)) c z := fun z hz => W.fnR hA' hz
  -- the critical orbit
  have horb : ∀ j ≤ N, orb (hR (lp (u k).l (n k)) U c) j = (Ret (lp (u k).l (n k)) c)^[j + 1] 0 := fun j => by
    induction j with
    | zero => intro _; exact hU 0 (subset_closure W.z0)
    | succ j ih =>
      intro hj
      rw [orb_succ, hU _ (subset_closure (csU _ (hN j (by omega)))), ih (by omega), iterate_succ_apply' _ (j + 1)]
  have hξ : ∀ j ≤ N, (Ret (lp (u k).l (n k)) c)^[j] 0 ∈ closure U := fun j hj => by
    cases j with
    | zero => exact subset_closure W.z0
    | succ j => rw [← horb j (by omega)]; exact subset_closure (csU _ (hN j (by omega)))
  have hNr : Nr r ε ((u k).S (L k)) R' := Om.nr hcn (by rw [hn]; omega)
  have hPr := (u k).tw.pr (L k)
  rw [← hn k, hi k] at hPr
  have hnr := (W.K.cn.near _ _ _ _ _ _ hPr R' hNr).2
  have hw : ∀ j, R'^[(𝕋).period i * j] 0 = (Ret (lp (u k).l (n k)) c)^[j] 0 / α := fun j => by rw [hRj j 0, mul_div_cancel_left₀ _ hα, zero_div]
  set w := orb (hR (lp (u k).l (n k)) U c) N with hwd
  have hzero : R'^[(𝕋).period i * (N + 1) + m] 0 = 0 := by
    rw [Nat.add_comm, iterate_add_apply, hw, ← horb N le_rfl, hRm m w]
    exact hz
  have hmem : ∀ q ≤ (𝕋).period i * (N + 1) + m, R'^[q] 0 ∈ Stay (G ((u k).S (L k))) (src ((u k).S (L k))) r := fun q hq => by
    rcases lt_or_ge q ((𝕋).period i * (N + 1)) with h1 | h1
    · have h2 : q / (𝕋).period i ≤ N := Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul h1)
      rw [← Nat.mod_add_div q ((𝕋).period i), iterate_add_apply, hw]
      exact hnr _ (k4 (hξ _ h2)) _ ((Nat.mod_lt _ (by omega)).le.trans (by have := P.per; exact this))
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + (𝕋).period i * (N + 1) := ⟨q - (𝕋).period i * (N + 1), by omega⟩
      rw [iterate_add_apply, hw, ← horb N le_rfl]
      exact hXY (hX' k2 (hX₂' t' (ball_subset_ball (min_le_left _ _) ht'))) (hY' w ho) q' (Finset.mem_range.2 (by omega))
  have hq0 : 0 < (𝕋).period i * (N + 1) + m := by have : 0 < (𝕋).period i * (N + 1) := Nat.mul_pos (by omega) (Nat.succ_pos N); omega
  have hcen : (f c)^[lp (u k).l (L k) * ((𝕋).period i * (N + 1) + m)] 0 = 0 := by
    have h1 := hzero
    rw [hR', Ret, sc_iterate (inv_ne_zero hA), inv_inv, mul_zero, ← iterate_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hA
  have hcq := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (lp_pos (u k).l (L k))) hq0
  refine ⟨c, hc, ⟨om_mono (by rw [hn]; omega) ⟨hcn.1, fun L' hL' => ⟨(hcn.2 L' hL').1, ?_⟩⟩, per_kf hq0 hzero hmem, ⟨c, interior_subset (center_off hcq hcen)⟩, rfl, .inr ⟨_, hcq, hcen⟩⟩⟩
  obtain ⟨-, ε', e1, e2⟩ := hcn.2 L' hL'
  exact ⟨ε', e1.trans_le hε, e2⟩

end

end MLC.Ar
