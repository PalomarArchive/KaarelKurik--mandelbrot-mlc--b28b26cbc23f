module

public import MLC.BwC

@[expose] public section

/-! # Good disks, II: quadratic-like maps

* `trans_gd`: the good disks of the polynomial `f_x` give good disks of the deep levels of the quadratic-like maps of class `x`, by the copy of `{G_x < δ}`; the modulus depends on that of the map, and the range is in `Stay g U N` from a level on that depends on `N`;
* **`beau_gd`: from one level on, the good disks have a modulus that depends on `b` only.** The renormalization `g₁` of a level `k` has a modulus that depends on `b` only (`Ar.beau`), so `trans_gd` for `g₁` gives the modulus. The disks contain no other little sets of `g₁`, but they could contain some of `g`. They do not: the points of a small disk stay long in the domain of `g₁`, so by `cmp` they are in the good disk of the level `k` of `g` itself. -/

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.Bw
open MLC.HC MLC.Ck
open MLC.Mx (ModGe)
open MLC.Tun (Kn)
open MLC.LitRen (SameOrb)
open MLC.Ar (Stay lp lp_pos no_touch)
open MLC.Ly (Gl)
open MLC.FinOrb (Gr Gr_iter Gr_nonneg)
open MLC.Wd (Lvm)

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ} {l : ℕ → (𝕋).P} {x : M} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

lemma lp_add (l : ℕ → (𝕋).P) (k n : ℕ) : lp l (k + 1 + n) = lp l k * lp (fun j => l (k + 1 + j)) n := by
  rw [Ar.lp, Ar.lp, Ar.lp, Nat.add_assoc (k + 1), Mx.lvl_add]

lemma kn_anti (H : Lvm b (x : ℂ) 0 ((𝕋).lvlPeriod l) t t' ρ y) {i j : ℕ} (h : i ≤ j) : Kn (x : ℂ) (lp l j) ⊆ Kn (x : ℂ) (lp l i) :=
  antitone_nat_of_succ_le (f := fun j => Kn (x : ℂ) (lp l j)) (fun j => Ar.kn_sub H (j + 1)) h

lemma kn_gr (H : Lvm b (x : ℂ) 0 ((𝕋).lvlPeriod l) t t' ρ y) {j : ℕ} {v : ℂ} (hv : v ∈ Kn (x : ℂ) (lp l j)) : Gr (x : ℂ) v = 0 :=
  H.lit_gr (k := j) (H.mem_lit (k := j) 0 (by rw [iterate_zero, image_id]; exact hv))

/-- **transfer** -/
theorem trans_gd (b : ℕ) {μ : ℝ} (hμ : 0 < μ) : ∃ ν > 0, ∀ N : ℕ, ∃ n₀ : ℕ, ∀ (g : ℂ → ℂ) (U V : Set ℂ), QL g U V → ModGe U V μ → ∀ (x : M) (l : ℕ → (𝕋).P), Cls x g U → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) →
    ∀ n ≥ n₀, ∃ X Y, Gd g U l n ν X Y ∧ Y ⊆ Stay g U N := by
  obtain ⟨K, δ, hδ, hcop⟩ := Ar.exists_copy hμ
  obtain ⟨ν, hν, hgood⟩ := good b
  have hK1 : 0 < max K 1 := by positivity
  refine ⟨ν / max K 1 / 2, by positivity, fun N => ?_⟩
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
  obtain ⟨n₀, hn₀⟩ := hgood (δ / 2 ^ N) (by positivity)
  refine ⟨n₀, fun g U V hQ hM x l hx hl hb => ?_⟩
  obtain ⟨h, Φ, HH, W, X', T, C, hW, hWU, -⟩ := hcop g U V hQ hM x hx
  obtain ⟨t, t', ρ, y, Hv, -⟩ := Mx.lvm_run hl hb
  obtain ⟨H, O, L⟩ := exists_gl hQ hx
  have hKK : max K 1 = K := max_eq_left C.qc.1
  set Θ : ℂ → ℂ := fun z => Φ (h.symm z) with hΘ
  -- the dynamics
  have mU : ∀ v, Gr x v < δ → Θ v ∈ U := fun v hv => hWU (C.maps _ (by rwa [h.apply_symm_apply]))
  have dyn : ∀ v, Gr x v < δ → Θ (f x v) = g (Θ v) := fun v hv => by
    obtain ⟨u, u1, u2⟩ := C.dyn (h.symm v) (by rwa [h.apply_symm_apply])
    rw [h.apply_symm_apply] at u1
    show Φ (h.symm (f x v)) = _
    rw [← u1, h.symm_apply_apply, u2]
  have it : ∀ v m, (∀ i < m, Gr x ((f (x : ℂ))^[i] v) < δ) → g^[m] (Θ v) = Θ ((f (x : ℂ))^[m] v) := fun v m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => intro hm; rw [iterate_succ_apply', ih fun i hi => hm i (by omega), iterate_succ_apply', dyn _ (hm m (by omega))]
  have inj : ∀ v v', Gr x v < δ → Gr x v' < δ → Θ v = Θ v' → v = v' := fun v v' h1 h2 e =>
    h.symm.injective (C.inj (C.near _ (by rwa [h.apply_symm_apply])) (C.near _ (by rwa [h.apply_symm_apply])) e)
  have cts : ContinuousOn Θ {v | Gr x v < δ} := C.diff.continuousOn.comp h.symm.continuous.continuousOn fun v hv => C.near _ (by rw [h.apply_symm_apply]; exact hv)
  -- one level
  have one : ∀ n ≥ n₀, ∃ Ys X Y, JQL g^[lp l n] X Y ∧ ModGe X Y (ν / max K 1 / 2) ∧ Kf g^[lp l n] X = Θ '' Kn x (lp l n) ∧ (∀ w ∈ X, ∀ i < lp l n, g^[i] w ∈ U) ∧ 0 ∈ Kf g^[lp l n] X ∧ IsConnected (Kf g^[lp l n] X) ∧
      Y ⊆ Θ '' Ys ∧ Ys ⊆ {z | Gr x z < δ / 2 ^ N} ∧ (∀ K m z, n < K → z ∈ Ys → z ∈ (f (x : ℂ))^[m] '' Kn x (lp l K) → z ∈ Kn (x : ℂ) (lp l n)) ∧
      (¬ (𝕋).satellite (l n) → ∀ m z, z ∈ Ys → z ∈ (f (x : ℂ))^[m] '' Kn x (lp l n) → z ∈ Kn (x : ℂ) (lp l n)) := fun n hn => by
    obtain ⟨Xs, Ys, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hn₀ x l hl hb n hn
    have hp := lp_pos l n
    obtain ⟨e1, e2, e3⟩ := Ub.iter_two hQ hp (fun i _ => hx.1 i) fun i i1 _ e => by
      have h1 := Ar.gl_orb L hx.1 i
      rw [e, L.zero] at h1
      exact Ar.aper Hv 0 i1 h1.symm
    obtain ⟨-, -, b3, b4, X, Y, c1, c2, c3, c4⟩ := Mx.trg C hν (div_ne_zero e3 two_ne_zero) (Ly.taylor2 e1 e2) hW a1 (by rw [a2]; exact a5) a3 (a4.trans fun z hz => lt_of_lt_of_le hz (div_le_self hδ.le h2N))
    have hQ1 := Mx.trg C hν (div_ne_zero e3 two_ne_zero) (Ly.taylor2 e1 e2) hW a1 (by rw [a2]; exact a5) a3 (a4.trans fun z hz => lt_of_lt_of_le hz (div_le_self hδ.le h2N)) |>.1
    have hKf : Kf g^[lp l n] X = Θ '' Kn x (lp l n) := by rw [c2, b3, a2]
    refine ⟨Ys, X, Y, c1, by rw [hKK]; exact c3, hKf, fun w hw i hi => ?_, ?_, ?_, c4, a4, a7, a8⟩
    · obtain ⟨u, u1, u2⟩ := b4 w (Ar.ql_sub hQ1 c1.ql c4 hw) i hi.le
      rw [← u2]; exact hWU (C.maps u u1)
    · rw [hKf]; exact ⟨0, a5, C.zero⟩
    · rw [hKf]; exact a6.image _ (cts.mono fun v hv => by rw [mem_ofPred_eq, kn_gr Hv hv]; exact hδ)
  have hkg : ∀ n ≥ n₀, Kg g U (lp l n) = Θ '' Kn x (lp l n) := fun n hn => by
    obtain ⟨-, X, Y, c1, -, c2, c3, c4, c5, -⟩ := one n hn
    rw [kg_eq hQ hx (lp_pos l n) c1.ql c3 c4 c5, c2]
  have hgr : ∀ {j : ℕ} {v : ℂ} (m : ℕ), v ∈ Kn (x : ℂ) (lp l j) → Gr x ((f (x : ℂ))^[m] v) < δ := fun m hv => by rw [Gr_iter, kn_gr Hv hv, mul_zero]; exact hδ
  intro n hn
  obtain ⟨Ys, X, Y, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := one n hn
  have hYs : ∀ v ∈ Ys, ∀ i ≤ N, Gr x ((f (x : ℂ))^[i] v) < δ := fun v hv i hi => by
    have h1 : Gr x v < δ / 2 ^ N := c8 hv
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [Gr_iter]
    calc 2 ^ i * Gr x v ≤ 2 ^ N * Gr x v := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) (Gr_nonneg _ _)
      _ < δ := by rwa [mul_comm]
  have hst : Y ⊆ Stay g U N := fun z hz k hk => by
    obtain ⟨v, hv, rfl⟩ := c7 hz
    rw [it v k fun i hi => hYs v hv i (by omega)]
    exact mU _ (hYs v hv k hk)
  -- foreign sets
  have key : ∀ K ≥ n, ∀ m z, z ∈ Y → z ∈ g^[m] '' Kg g U (lp l K) → ∃ v ∈ Ys, Θ v = z ∧ v ∈ (f (x : ℂ))^[m] '' Kn x (lp l K) := fun K hK m z hz hm => by
    rw [hkg K (hn.trans hK)] at hm
    obtain ⟨_, ⟨v', hv', rfl⟩, e⟩ := hm
    obtain ⟨v, hv, rfl⟩ := c7 hz
    rw [it v' m fun i _ => hgr i hv'] at e
    exact ⟨v, hv, rfl, v', hv', inj _ _ (hgr m hv') (hYs v hv 0 (Nat.zero_le _)) e⟩
  refine ⟨X, Y, ⟨c1, c2, c4, c5, c6, fun z hz => hst hz 0 (Nat.zero_le _), fun K m z hK hz hm => ?_, fun hs m z hz hm => ?_⟩, hst⟩
  · obtain ⟨v, v1, rfl, v2⟩ := key K hK.le m z hz hm
    rw [c3]; exact mem_image_of_mem _ (c9 K m v hK v1 v2)
  · obtain ⟨v, v1, rfl, v2⟩ := key n le_rfl m z hz hm
    rw [c3]; exact mem_image_of_mem _ (c10 hs m v v1 v2)

/-- **good disks with one modulus** for all quadratic-like maps, from one level on -/
theorem beau_gd (b : ℕ) : ∃ ν > 0, ∀ μ > 0, ∃ n₁ : ℕ, ∀ (g : ℂ → ℂ) (U V : Set ℂ), QL g U V → ModGe U V μ → ∀ (x : M) (l : ℕ → (𝕋).P), Cls x g U → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) →
    ∀ n ≥ n₁, ∃ X Y, Gd g U l n ν X Y := by
  obtain ⟨ν₀, hν₀, hB⟩ := Ar.beau b
  obtain ⟨ν₁, hν₁, hC⟩ := cmp b hν₀
  obtain ⟨ν, hν, hT⟩ := trans_gd b hν₁
  refine ⟨ν, hν, fun μ hμ => ?_⟩
  obtain ⟨nB, hnB⟩ := hB μ hμ
  obtain ⟨ν₂, hν₂, hT₂⟩ := trans_gd b hμ
  obtain ⟨n₂, hn₂⟩ := hT₂ 0
  obtain ⟨N, hN⟩ := hC ν₂ hν₂
  obtain ⟨n₃, hn₃⟩ := hT N
  set k := max nB n₂ with hk
  refine ⟨k + 1 + n₃, fun g U V hQ hM x l hx hl hb => ?_⟩
  obtain ⟨X₀, Y₀, d, J₀, M₀, o₀, cd, hd⟩ := hnB g U V hQ hM x l hx hl hb k (le_max_left _ _)
  obtain ⟨X₂, Y₂, D₂, -⟩ := hn₂ g U V hQ hM x l hx hl hb k (le_max_right _ _)
  obtain ⟨d', hd1, hd2⟩ := Wr.shift (k + 1) hl
  obtain rfl : d' = d := (𝕋).comp_injective _ (hd1.trans hd.symm)
  set l' : ℕ → (𝕋).P := fun j => l (k + 1 + j) with hl'
  have hb' : ∀ j, (𝕋).period (l' j) ≤ b := fun j => hb _
  have hp := lp_pos l k
  have h00 := J₀.ql.subset
  have K₀ := kg_eq hQ hx hp J₀.ql (fun w hw => o₀ w (h00 hw)) cd.1 cd.2.1
  obtain ⟨X₁, Y₁, J₁, M₁, s₁, k₁, h₁⟩ := hN _ X₀ Y₀ d' J₀.ql M₀ cd ⟨l', hd2, hb'⟩
  have hin := h₁ X₂ Y₂ D₂.jql.ql D₂.mod ((D₂.eq hQ hx).symm.trans K₀)
  have cd₁ : Cls d' g^[lp l k] X₁ := by unfold Cls at cd ⊢; rwa [k₁]
  have hG := hn₃ _ X₁ Y₁ J₁.ql M₁ d' l' cd₁ hd2 hb'
  -- the iterates
  have eit : ∀ j, g^[lp l (k + 1 + j)] = (g^[lp l k])^[lp l' j] := fun j => by rw [lp_add, iterate_mul]
  have orb : ∀ (A : Set ℂ) (q : ℕ), (∀ w ∈ A, ∀ i < q, (g^[lp l k])^[i] w ∈ X₁) → ∀ w ∈ A, ∀ i < lp l k * q, g^[i] w ∈ U := fun A q hA w hw i hi => by
    rw [← Nat.mod_add_div i (lp l k), iterate_add_apply, iterate_mul]
    exact o₀ _ (h00 (s₁ (hA w hw _ (Nat.div_lt_of_lt_mul hi)))) _ (Nat.mod_lt _ hp)
  have hkg : ∀ j ≥ n₃, Kg g U (lp l (k + 1 + j)) = Kg g^[lp l k] X₁ (lp l' j) := fun j hj => by
    obtain ⟨A, B, D, -⟩ := hG j hj
    rw [D.eq J₁.ql cd₁, ← eit]
    refine kg_eq hQ hx (lp_pos _ _) (by rw [eit]; exact D.jql.ql) (by rw [lp_add]; exact orb A _ D.orb) (by rw [eit]; exact D.zero) (by rw [eit]; exact D.conn)
  -- the conjugacy
  obtain ⟨t, t', ρ, y, Hv, -⟩ := Mx.lvm_run hl hb
  obtain ⟨H, O, L⟩ := exists_gl hQ hx
  have Hk : H '' Kg g U (lp l k) = Kn x (lp l k) := by rw [D₂.eq hQ hx]; exact kg_push hQ hx.1 L hp D₂.jql.ql D₂.orb D₂.zero D₂.conn
  have Hj : ∀ j ≥ n₃, Kg g U (lp l (k + 1 + j)) ⊆ Kf g U ∧ H '' Kg g U (lp l (k + 1 + j)) = Kn x (lp l (k + 1 + j)) := fun j hj => by
    obtain ⟨A, B, D, -⟩ := hG j hj
    have o := orb A _ D.orb
    rw [← lp_add] at o
    rw [hkg j hj, D.eq J₁.ql cd₁, ← eit]
    exact ⟨kf_sub (lp_pos _ _) o, kg_push hQ hx.1 L (lp_pos _ _) (by rw [eit]; exact D.jql.ql) o (by rw [eit]; exact D.zero) (by rw [eit]; exact D.conn)⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ n by omega)
  have hj : n₃ ≤ j := by omega
  obtain ⟨X, Y, D, hst⟩ := hG j hj
  -- the foreign sets of `g` in `Y` are little sets of `g₁`
  have key : ∀ i ≥ n₃, ∀ m z, z ∈ Y → z ∈ g^[m] '' Kg g U (lp l (k + 1 + i)) → ∃ m', z ∈ (g^[lp l k])^[m'] '' Kg g^[lp l k] X₁ (lp l' i) := fun i hi m z hz hm => by
    have z2 : z ∈ Y₂ := D₂.jql.ql.subset (hin (hst hz))
    have h1 := D₂.off (k + 1 + i) m z (by omega) z2 hm
    rw [← D₂.eq hQ hx] at h1
    have h2 : H z ∈ Kn (x : ℂ) (lp l k) := Hk ▸ mem_image_of_mem H h1
    have h3 : H z ∈ (f (x : ℂ))^[m] '' Kn x (lp l (k + 1 + i)) := by
      rw [← (Hj i hi).2, ← gl_img L (Hj i hi).1]; exact mem_image_of_mem H hm
    have h4 : m % lp l k = 0 := by
      by_contra hne
      refine no_touch Hv k (i := 0) (j := m) (z := H z) ?_ (by rw [iterate_zero, image_id]; exact h2) (image_mono (kn_anti Hv (by omega)) h3) m (image_mono (kn_anti Hv (i := k + 1) (by omega)) h3)
      rw [Nat.zero_mod]; exact fun h => hne h.symm
    obtain ⟨m', rfl⟩ := Nat.dvd_of_mod_eq_zero h4
    exact ⟨m', by rw [← iterate_mul, ← hkg i hi]; exact hm⟩
  refine ⟨X, Y, by rw [eit]; exact D.jql, D.mod, by rw [lp_add]; exact orb X _ D.orb, by rw [eit]; exact D.zero, by rw [eit]; exact D.conn, fun z hz => ?_, fun K m z hK hz hm => ?_, fun hs m z hz hm => ?_⟩
  · have h1 := s₁ (D.sub hz)
    simpa using o₀ z (h00 h1) 0 hp
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ K by omega)
    obtain ⟨m', h1⟩ := key i (by omega) m z hz hm
    rw [eit]; exact D.off i m' z (by omega) hz h1
  · obtain ⟨m', h1⟩ := key j hj m z hz hm
    rw [eit]; exact D.own hs m' z hz h1

end MLC.Bw
