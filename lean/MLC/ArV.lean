module

public import MLC.ArU
public import MLC.MxTC

@[expose] public section

/-! # Little sets of consecutive levels, any types

`H : Lvm b c L₀ n …` with an infinite sequence of levels, `Kn c (n k)` the little set of `0` of level `k`.
* `touch`: two little sets of one level meet in one cycle only, that of `y`;
* `no_touch`: **the points where little sets of level `k + 1` meet are in no little set of level `k + 2`**;
* `neg_out`: **`-c` is in no little set of level `≥ 1`**;
* `lit_ful`: the union of the little sets of a level is compact, with connected complement. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lit MLC.LitRen MLC.Rg
open MLC.Tun (Kn)
open MLC.Wd (Lvm)

variable {b : ℕ} {c : ℂ} {L₀ : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

lemma pet (H : Lvm b c L₀ n t t' ρ y) (k : ℕ) : ∃ (y' : ℂ) (K : Set ℂ), Rg.Lv c (n (k + 1)) (t (k + 1)) (t' (k + 1)) (y (k + 1)) y' K ∧ Pet c (n (k + 1)) (y (k + 1)) K := by
  obtain ⟨y₁, K₁, X₁⟩ := Rg.exists_lv (H.po k) (H.co k).1 (H.co k).2 (H.land k).1
  exact ⟨y₁, K₁, X₁, exists_pet (H.po k) (H.co k).1 (H.co k).2 X₁⟩

lemma lit_mod {m : ℕ} {K : Set ℂ} {v : ℂ} (T : Pet c m v K) (i : ℕ) : (f c)^[i % m] '' Kn c m = (f c)^[i] '' Kn c m := (Rg.image_mod T.cyc i).symm

theorem touch (H : Lvm b c L₀ n t t' ρ y) (k : ℕ) {i j : ℕ} (hij : i % n (k + 1) ≠ j % n (k + 1)) {z : ℂ} (h1 : z ∈ (f c)^[i] '' Kn c (n (k + 1))) (h2 : z ∈ (f c)^[j] '' Kn c (n (k + 1))) :
    (∃ s, z = (f c)^[s] (y (k + 1))) ∧ ∃ m, 0 < m ∧ m < n (k + 1) ∧ (f c)^[m] z = z := by
  obtain ⟨y', K, L, T⟩ := pet H k
  have hn := H.pos (k + 1)
  rw [← lit_mod T] at h1 h2
  have key : ∀ i j, i < j → j < n (k + 1) → z ∈ (f c)^[i] '' Kn c (n (k + 1)) → z ∈ (f c)^[j] '' Kn c (n (k + 1)) → (∃ s, z = (f c)^[s] (y (k + 1))) ∧ ∃ m, 0 < m ∧ m < n (k + 1) ∧ (f c)^[m] z = z := fun i j hij hj h1 h2 => by
    obtain ⟨a1, a2⟩ := T.meet i j hij hj z h1 h2
    refine ⟨⟨_, by rw [a1, ← iterate_add_apply]⟩, j - i, by omega, by omega, ?_⟩
    conv_lhs => rw [a1, ← iterate_add_apply, Nat.sub_add_cancel hij.le, ← a2]
  rcases lt_or_gt_of_ne hij with h | h
  exacts [key _ _ h (Nat.mod_lt _ hn) h1 h2, key _ _ h (Nat.mod_lt _ hn) h2 h1]

theorem no_touch (H : Lvm b c L₀ n t t' ρ y) (k : ℕ) {i j : ℕ} (hij : i % n (k + 1) ≠ j % n (k + 1)) {z : ℂ} (h1 : z ∈ (f c)^[i] '' Kn c (n (k + 1))) (h2 : z ∈ (f c)^[j] '' Kn c (n (k + 1))) (m : ℕ) :
    z ∉ (f c)^[m] '' Kn c (n (k + 2)) := fun h3 => by
  obtain ⟨⟨s, hs⟩, e, e0, e1, e2⟩ := touch H k hij h1 h2
  have hlt : n (k + 1) < n (k + 2) := H.mono (Nat.lt_succ_self _)
  obtain ⟨w, hw, hwz⟩ := h3
  have h4 : z ∈ (f c)^[m + e] '' Kn c (n (k + 2)) := ⟨w, hw, by rw [add_comm, iterate_add_apply, hwz, e2]⟩
  have hne : m % n (k + 2) ≠ (m + e) % n (k + 2) := fun h => by
    have h5 : (0 + m) % n (k + 2) = (e + m) % n (k + 2) := by rw [zero_add, add_comm e]; exact h
    have h6 : 0 % n (k + 2) = e % n (k + 2) := Nat.ModEq.add_right_cancel' _ h5
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (e1.trans hlt)] at h6; omega
  obtain ⟨⟨s', hs'⟩, -⟩ := touch H (k + 1) hne ⟨w, hw, hwz⟩ h4
  obtain ⟨y₁, K₁, L, -⟩ := pet H k
  obtain ⟨y₂, K₂, L', -⟩ := pet H (k + 1)
  exact L.orb_ne L' hlt _ _ (hs'.symm.trans hs)

/-- the critical orbit has no periodic point -/
lemma aper {x : M} (H : Lvm b x 0 n t t' ρ y) (i : ℕ) {m : ℕ} (hm : 0 < m) : (f (x : ℂ))^[m] ((f (x : ℂ))^[i] 0) ≠ (f (x : ℂ))^[i] 0 := fun h => by
  have hi : (renPeriods (x : ℂ)).Infinite := by
    rw [H.per]; exact infinite_range_of_injective fun a b h => Nat.succ_injective (H.mono.injective h)
  exact (Fbr.mcM81 hi).2 i m hm h

theorem neg_out {x : M} (H : Lvm b x 0 n t t' ρ y) (k m : ℕ) : -(x : ℂ) ∉ (f (x : ℂ))^[m] '' Kn x (n (k + 1)) := fun h => by
  obtain ⟨y₁, K, L, T⟩ := pet H k
  have h2 := L.two
  have e0 : f (x : ℂ) 0 = x := by change (0 : ℂ) ^ 2 + (x : ℂ) = x; ring
  have e1 : f (x : ℂ) (-x) = f (x : ℂ) x := by change (-(x : ℂ)) ^ 2 + (x : ℂ) = (x : ℂ) ^ 2 + x; ring
  by_cases hm : m % n (k + 1) = 1 % n (k + 1)
  · rw [← lit_mod T, hm, lit_mod T] at h
    have hK : ∀ z ∈ Kn (x : ℂ) (n (k + 1)), f (x : ℂ) z ∈ K := fun z hz => by rw [T.pre] at hz; exact hz
    obtain ⟨w, hw, hwx⟩ := h
    have a1 : -(x : ℂ) ∈ K := by rw [← hwx]; exact hK w hw
    have a2 : (x : ℂ) ∈ K := by have := hK 0 T.zero; rwa [e0] at this
    have a3 := T.inj (n (k + 1) - 1) (by omega) a1 a2 (by
      obtain ⟨j, hj⟩ : ∃ j, n (k + 1) - 1 = j + 1 := ⟨n (k + 1) - 2, by omega⟩
      rw [hj, iterate_succ_apply, iterate_succ_apply, e1])
    have a4 : (x : ℂ) = 0 := by linear_combination (-1 / 2 : ℂ) * a3
    refine aper H 0 one_pos ?_
    rw [iterate_zero_apply, iterate_one, e0, a4]
  · have a1 : (f (x : ℂ))^[2] 0 ∈ (f (x : ℂ))^[m + 1] '' Kn (x : ℂ) (n (k + 1)) := by
      obtain ⟨w, hw, hwx⟩ := h
      exact ⟨w, hw, by rw [iterate_succ_apply', hwx, e1, iterate_succ_apply', iterate_one, e0]⟩
    obtain ⟨-, e, he, -, h3⟩ := touch H k (i := m + 1) (j := 2) (fun h => hm (Nat.ModEq.add_right_cancel' 1 h)) a1 ⟨0, T.zero, rfl⟩
    exact aper H 2 he h3

/-- **the other zero**: if `u` is in a little set of the level and `f(u) = 0`, then `-u` is in none -/
theorem zero_out {x : M} (H : Lvm b x 0 n t t' ρ y) (k m m' : ℕ) {u : ℂ} (hu : u ∈ (f (x : ℂ))^[m] '' Kn x (n (k + 1))) (h0 : f (x : ℂ) u = 0) : -u ∉ (f (x : ℂ))^[m'] '' Kn x (n (k + 1)) := fun hu' => by
  obtain ⟨y₁, K, L, T⟩ := pet H k
  have h2 := L.two
  have h0' : f (x : ℂ) (-u) = 0 := by rw [← h0]; change (-u) ^ 2 + (x : ℂ) = u ^ 2 + x; ring
  -- the little set is the one before that of `0`
  have key : ∀ m v, v ∈ (f (x : ℂ))^[m] '' Kn x (n (k + 1)) → f (x : ℂ) v = 0 → v ∈ (f (x : ℂ))^[n (k + 1) - 2] '' K := fun m v hv hv0 => by
    have a1 : (0 : ℂ) ∈ (f (x : ℂ))^[m + 1] '' Kn x (n (k + 1)) := by
      obtain ⟨w, hw, e⟩ := hv
      exact ⟨w, hw, by rw [iterate_succ_apply', e, hv0]⟩
    have a2 : (m + 1) % n (k + 1) = 0 := by
      by_contra hcon
      obtain ⟨-, e, he, -, h3⟩ := touch H k (i := m + 1) (j := 0) (by rw [Nat.zero_mod]; exact hcon) a1 ⟨0, T.zero, rfl⟩
      exact aper H 0 he h3
    have a3 : m % n (k + 1) = n (k + 1) - 1 := by
      have h4 := Nat.mod_lt m (H.pos (k + 1))
      have h5 : (m % n (k + 1) + 1) % n (k + 1) = 0 := by rw [Nat.mod_add_mod]; exact a2
      by_contra hcon
      rw [Nat.mod_eq_of_lt (by omega)] at h5; omega
    rw [← lit_mod T, a3] at hv
    obtain ⟨w, hw, e⟩ := hv
    refine ⟨f (x : ℂ) w, by rw [T.pre] at hw; exact hw, ?_⟩
    rw [← iterate_succ_apply, show (n (k + 1) - 2).succ = n (k + 1) - 1 by omega, e]
  obtain ⟨v, hv, e⟩ := key m u hu h0
  obtain ⟨v', hv', e'⟩ := key m' (-u) hu' h0'
  have h3 := T.inj (n (k + 1) - 1) (by omega) hv hv' (by
    rw [show n (k + 1) - 1 = (n (k + 1) - 2).succ by omega, iterate_succ_apply', iterate_succ_apply', e, e', h0, h0'])
  have h4 : u = 0 := by rw [← h3, e] at e'; linear_combination (1 / 2 : ℂ) * e'
  exact aper H 0 one_pos (by rw [iterate_zero_apply, iterate_one]; rw [h4] at h0; exact h0)

theorem lit_ful (H : Lvm b c L₀ n t t' ρ y) (k : ℕ) : IsCompact (PBw.Lit c (n (k + 1))) ∧ IsPreconnected (PBw.Lit c (n (k + 1)))ᶜ := by
  obtain ⟨y₁, K, L, T⟩ := pet H k
  have hn := L.two
  obtain ⟨-, U, V, β, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5⟩ := L.ren
  have q : TopQL c (n (k + 1)) U V := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  have hK : IsConnected (Kf (f c)^[n (k + 1)] U) := b1
  have hp : 0 < n (k + 1) := by omega
  have e : PBw.Lit c (n (k + 1)) = Fbr.Un c (n (k + 1)) U := by
    have e1 := Tn.kn_of hp (ql_of_top ParaJ.riemann hp q) (zero_mem_Kf ParaJ.riemann hp q hK) hK
    rw [PBw.Lit, Fbr.Un, ← e1]
    refine Subset.antisymm (iUnion₂_subset fun i hi => ?_) (iUnion₂_subset fun i hi => ?_)
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · refine Subset.trans ?_ (subset_biUnion_of_mem (u := fun i => (f c)^[i] '' Kn c (n (k + 1))) (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hp, le_rfl⟩)))
        simp only [T.cyc, iterate_zero, image_id, subset_refl]
      · exact subset_biUnion_of_mem (u := fun i => (f c)^[i] '' Kn c (n (k + 1))) (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h0, (Finset.mem_range.1 hi).le⟩))
    · rw [← lit_mod T]
      exact subset_biUnion_of_mem (u := fun i => (f c)^[i] '' Kn c (n (k + 1))) (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hp)))
  rw [e]; exact Fbr.un_nonsep hp q hK (β := β) b5

end MLC.Ar
