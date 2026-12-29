module

public import MLC.ArZB
public import MLC.WdK
public import MLC.PcD
public import MLC.ArD

@[expose] public section

/-! # Histories: levels upward

* `Hi`: normalized maps `g_0, g_1, …`, where `g_m` is a renormalization of `g_{m+1}` with scale factor `a m`, all of type `≤ b`;
* `scl a m j = a m ⋯ a (m + j - 1)`, `prd ι m j` = the product of the periods;
* `Hi.up`: one step of `g_m` is `prd` steps of `g_{m+j}`, and the points stay;
* `kf_int`: the filled set of a map of the class of an infinitely renormalizable parameter has no interior;
* **`Hi.scl_top`: the scales tend to infinity.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {b N : ℕ} {B δ θ : ℝ}

/-- infinitely renormalizable of type `≤ b` -/
def Bty (b : ℕ) (y : M) : Prop := ∃ l, (𝕋).Itin y l ∧ ∀ k, (𝕋).period (l k) ≤ b

lemma bty_lim {y : ℕ → M} {y₀ : M} (h : ∀ k, Bty b (y k)) (hl : Tendsto y atTop (𝓝 y₀)) : Bty b y₀ :=
  (Wd.ca_cpt (fin_letters b)).isClosed.mem_of_tendsto hl (.of_forall h)

/-- **no interior** -/
theorem kf_int {g : ℂ → ℂ} {U : Set ℂ} {y : M} (hy : Bty b y) (h : Cls y g U) : interior (Kf g U) = ∅ := by
  obtain ⟨l, hl, -⟩ := hy
  obtain ⟨-, -, O, H, L, a1, a2, a3, a4, -, -, -, a8, -⟩ := h
  have h1 : interior {z | Bornology.IsBounded (range fun n : ℕ => (f (y : ℂ))^[n] z)} = ∅ := Pc.no_interior (itin_frontier hl) (Pc.deep_of_itin (Tn.sys Tn.dht) Tn.dht hl)
  have h2 : IsOpen (H '' interior (Kf g U)) := img_op a3 a4 (interior_subset.trans a2) isOpen_interior
  have h3 := interior_maximal ((image_mono interior_subset).trans a8.subset) h2
  rw [h1, subset_empty_iff, image_eq_empty] at h3
  exact h3

/-- the critical point is not fixed -/
lemma g0_ne (hθ : θ < 1) {s : Co} (hs : s ∈ Box B δ θ) {y : M} (hy : Bty b y) (h : Cls y (G s) (src s)) : G s 0 ≠ 0 := by
  obtain ⟨l, hl, -⟩ := hy
  obtain ⟨d, h1, h2⟩ := Wr.shift 1 hl
  have e : y = (𝕋).τ (l 0) d := by rw [← h1]; rfl
  have hR := ren_pt (l 0) (Wd.itin_ne h2)
  rw [← e] at hR
  exact crit_ne hθ hs h hR (k := 0) (by have := (𝕋).two_le_period (l 0); omega)

/-- histories -/
structure Hi (b : ℕ) (B δ θ : ℝ) (N : ℕ) (s : ℕ → Co) (a : ℕ → ℂ) (y : ℕ → M) (ι : ℕ → (𝕋).P) : Prop where
  box : ∀ m, s m ∈ Box B δ θ
  cls : ∀ m, Cls (y m) (G (s m)) (src (s m))
  bty : ∀ m, Bty b (y m)
  per : ∀ m, (𝕋).period (ι m) ≤ b
  ne : ∀ m, a m ≠ 0
  stay : ∀ m, ∀ z ∈ Stay (G (s m)) (src (s m)) N, ∀ j ≤ b, (G (s (m + 1)))^[j] (z / a m) ∈ src (s (m + 1))
  link : ∀ m, ∀ z ∈ Stay (G (s m)) (src (s m)) N, G (s m) z = a m * (G (s (m + 1)))^[(𝕋).period (ι m)] (z / a m)

/-- the scale from the level `m` to the level `m + j` -/
def scl (a : ℕ → ℂ) (m j : ℕ) : ℂ := ∏ i ∈ Finset.range j, a (m + i)

/-- the period of the level `m` in the level `m + j` -/
def prd (ι : ℕ → (𝕋).P) (m j : ℕ) : ℕ := ∏ i ∈ Finset.range j, (𝕋).period (ι (m + i))

lemma scl_succ (a : ℕ → ℂ) (m j : ℕ) : scl a m (j + 1) = scl a m j * a (m + j) := Finset.prod_range_succ _ _

lemma scl_add (a : ℕ → ℂ) (m i j : ℕ) : scl a m (i + j) = scl a m i * scl a (m + i) j := by
  rw [scl, Finset.prod_range_add]; simp only [scl, Nat.add_assoc]

lemma prd_succ (ι : ℕ → (𝕋).P) (m j : ℕ) : prd ι m (j + 1) = prd ι m j * (𝕋).period (ι (m + j)) := Finset.prod_range_succ _ _

lemma prd_lt (ι : ℕ → (𝕋).P) (m j : ℕ) : j < prd ι m j := by
  induction j with
  | zero => simp [prd]
  | succ j ih =>
    rw [prd_succ]
    have h1 := Nat.mul_le_mul_left (prd ι m j) ((𝕋).two_le_period (ι (m + j)))
    omega

variable {s : ℕ → Co} {a : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P}

lemma Hi.scl_ne (H : Hi b B δ θ N s a y ι) (m j : ℕ) : scl a m j ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => H.ne _

lemma Hi.step (H : Hi b B δ θ N s a y ι) (m : ℕ) {n : ℕ} (hn : N ≤ n) {z : ℂ} (hz : z ∈ Stay (G (s m)) (src (s m)) n) :
    z / a m ∈ Stay (G (s (m + 1))) (src (s (m + 1))) ((𝕋).period (ι m) * (n - N)) ∧ ∀ i ≤ n - N, (G (s (m + 1)))^[(𝕋).period (ι m) * i] (z / a m) = (G (s m))^[i] z / a m := by
  have hq : 0 < (𝕋).period (ι m) := two_pos.trans_le ((𝕋).two_le_period (ι m))
  have hs : ∀ i ≤ n - N, (G (s m))^[i] z ∈ Stay (G (s m)) (src (s m)) N := fun i hi k hk => by rw [← iterate_add_apply]; exact hz _ (by omega)
  have key : ∀ i ≤ n - N, (G (s (m + 1)))^[(𝕋).period (ι m) * i] (z / a m) = (G (s m))^[i] z / a m := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [Nat.mul_succ, Nat.add_comm ((𝕋).period (ι m) * i), iterate_add_apply, ih (by omega), iterate_succ_apply', H.link m _ (hs i (by omega)), mul_div_cancel_left₀ _ (H.ne m)]
  refine ⟨fun k hk => ?_, key⟩
  have h1 : k / (𝕋).period (ι m) ≤ n - N := Nat.div_le_of_le_mul hk
  rw [← Nat.mod_add_div k ((𝕋).period (ι m)), iterate_add_apply, key _ h1]
  exact H.stay m _ (hs _ h1) _ ((Nat.mod_lt _ hq).le.trans (H.per m))

/-- **one step of the level `m` in the level `m + j`** -/
theorem Hi.up (H : Hi b B δ θ N s a y ι) (m : ℕ) {n : ℕ} (hn : 2 * N ≤ n) {z : ℂ} (hz : z ∈ Stay (G (s m)) (src (s m)) (n + 1)) (j : ℕ) :
    z / scl a m j ∈ Stay (G (s (m + j))) (src (s (m + j))) (prd ι m j + n) ∧ (G (s (m + j)))^[prd ι m j] (z / scl a m j) = G (s m) z / scl a m j := by
  induction j with
  | zero => simpa [scl, prd, add_comm] using hz
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := H.step (m + j) (by omega) h1
    have hq := (𝕋).two_le_period (ι (m + j))
    rw [prd_succ, scl_succ, ← div_div, ← div_div]
    refine ⟨fun k hk => h3 k (hk.trans ?_), ?_⟩
    · obtain ⟨c, rfl⟩ : ∃ c, n = 2 * N + c := ⟨n - 2 * N, by omega⟩
      have e1 : prd ι m j + (2 * N + c) - N = prd ι m j + (N + c) := by omega
      have e2 := Nat.mul_le_mul_right (N + c) hq
      rw [e1, Nat.mul_add, mul_comm ((𝕋).period _) (prd ι m j)]
      omega
    · have h5 := h4 (prd ι m j) (by omega)
      rw [h2] at h5
      rw [mul_comm (prd ι m j)]; exact h5

lemma Hi.ql (H : Hi b B δ θ N s a y ι) (hθ : θ < 1) (m : ℕ) : QL (G (s m)) (src (s m)) (tgt (s m)) := ql_G hθ (H.box m)

/-- **the scales tend to infinity** -/
theorem Hi.scl_top (H : Hi b B δ θ N s a y ι) (hδ : 0 < δ) (hθ : θ < 1) (m : ℕ) : Tendsto (fun j => ‖scl a m j‖) atTop atTop := by
  by_contra hcon
  obtain ⟨R, hR⟩ : ∃ R, ∃ᶠ j in atTop, ‖scl a m j‖ < R := by
    rw [Filter.tendsto_atTop] at hcon; push Not at hcon
    obtain ⟨R, hR⟩ := hcon
    exact ⟨R, hR.mono fun _ h => h⟩
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop hR
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨⟨⟨s₀, y₀⟩, α⟩, hp, ψ, hψ, hl⟩ := (((show IsCompact (Box B δ θ) from box_compact hδ hθ).prod (isCompact_univ (X := M))).prod (isCompact_closedBall (0 : ℂ) R)).tendsto_subseq
    (x := fun k => ((s (m + φ k), y (m + φ k)), scl a m (φ k))) fun k => ⟨⟨H.box _, mem_univ _⟩, mem_closedBall_zero_iff.2 (h1 k).le⟩
  have hs₀ : s₀ ∈ Box B δ θ := hp.1.1
  have l1 : Tendsto (fun k => s (m + φ (ψ k))) atTop (𝓝 s₀) := ((continuous_fst.comp continuous_fst).tendsto _).comp hl
  have l2 : Tendsto (fun k => y (m + φ (ψ k))) atTop (𝓝 y₀) := ((continuous_snd.comp continuous_fst).tendsto _).comp hl
  have l3 : Tendsto (fun k => scl a m (φ (ψ k))) atTop (𝓝 α) := (continuous_snd.tendsto _).comp hl
  have hφψ : Tendsto (fun k => φ (ψ k)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hc : Cls y₀ (G s₀) (src s₀) := limclass TnE.lyu413 hδ hθ (fun k => H.box _) hs₀ l1 l2 fun k => H.cls _
  have hint := kf_int (bty_lim (fun k => H.bty _) l2) hc
  set n := 2 * N
  have hop := (stay_dom (H.ql hθ m) (H.cls m).1 (n + 1)).1
  have h0 : (0 : ℂ) ∈ Stay (G (s m)) (src (s m)) (n + 1) := kf_stay _ (H.cls m).1
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop 0 h0
  -- the limit scale is not `0`
  have hα : α ≠ 0 := by
    rintro rfl
    have hz : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    have h2 : ∀ k, ε / 2 ≤ B * ‖scl a m (φ (ψ k))‖ := fun k => by
      have h3 := src_bdd hθ (H.box _) ((H.up m le_rfl (hb hz) (φ (ψ k))).1 0 (Nat.zero_le _))
      rw [iterate_zero_apply, norm_div, norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (norm_pos_iff.2 (H.scl_ne _ _))] at h3
      exact h3
    have h4 := ge_of_tendsto' (l3.norm.const_mul B) h2
    rw [norm_zero, mul_zero] at h4; linarith
  have key : ∀ z ∈ ball (0 : ℂ) ε, z / α ∈ Kf (G s₀) (src s₀) := fun z hz =>
    (orb_lim hδ hθ (fun k => H.box _) hs₀ l1 (tendsto_const_nhds.div l3 hα) fun i => by
      filter_upwards [hφψ.eventually_ge_atTop i] with k hk
      have := prd_lt ι m (φ (ψ k))
      exact (H.up m le_rfl (hb hz) (φ (ψ k))).1 i (by omega)).1
  have h5 : (0 : ℂ) ∈ interior (Kf (G s₀) (src s₀)) := by
    refine mem_interior.2 ⟨(fun w => w * α) ⁻¹' ball 0 ε, fun w hw => ?_, isOpen_ball.preimage (by fun_prop), by simpa using hε⟩
    have := key _ hw
    rwa [mul_div_cancel_right₀ _ hα] at this
  rw [hint] at h5; exact h5

end MLC.Ar
