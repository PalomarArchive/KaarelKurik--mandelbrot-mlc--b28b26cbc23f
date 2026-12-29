module

public import MLC.AsD
public import MLC.YzW

@[expose] public section

/-! # The recurrent parameters whose critical orbit stays away from `α` have area zero

* `residue`: a divergent sum over `ℕ` diverges on a residue class, from any place on;
* `Pz.exists_ret`: if the critical orbit is not in the star `S_e` at late times, its points in `P_n(0)` are in smaller pieces with closure in `P_n(0)`;
* **`ta_null`**: the recurrent parameters of type `TA Θ W n r` have area zero. -/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR
open MLC.Prim (fill)

lemma residue {g : ℕ → ℝ} (h0 : ∀ k, 0 ≤ g k) (h : ¬ Summable g) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) : ∃ s ≥ m, ¬ Summable fun j => g (s + j * r) := by
  by_contra! h1
  haveI : NeZero r := ⟨by omega⟩
  refine h ((summable_nat_add_iff m).1 ?_)
  rw [← (Nat.divModEquiv r).symm.summable_iff, ← (Equiv.prodComm (Fin r) ℕ).summable_iff]
  refine (summable_prod_of_nonneg fun _ => h0 _).2 ?_
  refine ⟨fun x => (h1 (m + x) (Nat.le_add_right _ _)).congr fun j => ?_, Summable.of_finite⟩
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Nat.divModEquiv_symm_apply]
  congr 1; ring

variable {Θ : Finset ℝ} {W : Set ℂ} {α : ℂ → ℂ} {c d : ℂ} {n r k N : ℕ}

/-- the gain at time `k` -/
def gn (Θ : Finset ℝ) (n m : ℕ) (c : ℂ) (k : ℕ) : ℝ := {k | tb Θ c (k + 1) n}.indicator (fun k => 1 / ((m : ℝ) * 2 ^ crt (tb Θ c) n k)) k

lemma gn_nonneg (m k : ℕ) : 0 ≤ gn Θ n m c k := indicator_nonneg (fun _ _ => by positivity) _

/-- the parameters with the estimate from time `s` on, with constant `m` -/
structure Los (Θ : Finset ℝ) (W : Set ℂ) (n r m s : ℕ) (c : ℂ) : Prop where
  ta : TA Θ W n r c
  los : ∀ k ≥ s, tb Θ c (k + 1) n → (1 + ENNReal.ofReal (gn Θ n m c k)) * volume (⋃ c' ∈ {c' | TA Θ W n r c'} ∩ Q Θ W (n + k) c, Q Θ W (n + k + r) c') ≤ volume (Q Θ W (n + k) c)
  dv : ¬ Summable fun j => gn Θ n m c (s + j * r)

lemma Base.gn_eq (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep) (hc : c ∈ Q Θ W (n + k) d) (m : ℕ) : gn Θ n m d k = gn Θ n m c k := by
  have h1 : tb Θ d (k + 1) n ↔ tb Θ c (k + 1) n := B.tb_iff hd hm hc (by omega)
  unfold gn
  by_cases h : tb Θ d (k + 1) n
  · rw [indicator_of_mem (show k ∈ {k | tb Θ d (k + 1) n} from h), indicator_of_mem (show k ∈ {k | tb Θ c (k + 1) n} from h1.1 h), B.crt_eq hd hm hc]
  · rw [indicator_of_notMem (show k ∉ {k | tb Θ d (k + 1) n} from h), indicator_of_notMem (show k ∉ {k | tb Θ c (k + 1) n} from fun h2 => h (h1.2 h2))]

lemma los_tree (B : Base Θ W α) (m s : ℕ) :
    Tree {c | Los Θ W n r m s c} (fun j c => Q Θ W (n + (s + j * r)) c) (fun j c => 1 + ENNReal.ofReal (gn Θ n m c (s + j * r))) where
  opn j c _ := B.Q_open _
  mem j c hc := B.Q_mem hc.ta.hd hc.ta.hm _
  anti j c hc := B.Q_anti hc.ta.hd hc.ta.hm (by rw [Nat.succ_mul]; omega)
  eq j c _ c' _ := fun ⟨x, h1, h2⟩ => (Q_same h1).symm.trans (Q_same h2)
  one j c _ := le_self_add
  wt j c hc c' hc' h := by
    have h1 : c' ∈ Q Θ W (n + (s + j * r)) c := by have h : Q Θ W (n + (s + j * r)) c = Q Θ W (n + (s + j * r)) c' := h; rw [h]; exact B.Q_mem hc'.ta.hd hc'.ta.hm _
    show 1 + ENNReal.ofReal (gn Θ n m c (s + j * r)) = 1 + ENNReal.ofReal (gn Θ n m c' (s + j * r))
    rw [B.gn_eq hc.ta.hd hc.ta.hm h1]
  loss j c hc := by
    have e : n + (s + (j + 1) * r) = n + (s + j * r) + r := by ring
    rw [e]
    by_cases h : tb Θ c (s + j * r + 1) n
    · refine le_trans (mul_le_mul_right (measure_mono (iUnion₂_subset fun c' hc' => ?_)) _) (hc.los _ (Nat.le_add_right _ _) h)
      exact subset_iUnion₂_of_subset c' ⟨hc'.1.ta, hc'.2⟩ Subset.rfl
    · have h1 : gn Θ n m c (s + j * r) = 0 := indicator_of_notMem (show s + j * r ∉ {k | tb Θ c (k + 1) n} from h) _
      rw [h1, ENNReal.ofReal_zero, add_zero, one_mul]
      refine measure_mono (iUnion₂_subset fun c' hc' => ?_)
      rw [← Q_same hc'.2]
      exact B.Q_anti hc'.1.ta.hd hc'.1.ta.hm (Nat.le_add_right _ _)

lemma los_null (B : Base Θ W α) (m s : ℕ) : volume {c | Los Θ W n r m s c} = 0 :=
  (los_tree B m s).null B.bdd (fun _ _ => Base.Q_W _) fun _ hc => prod_top (fun _ => gn_nonneg _ _) hc.dv

/-- **recurrent, away from `α`: area zero** -/
theorem ta_null (B : Base Θ W α) (hr : 1 ≤ r) (n : ℕ) :
    volume {c | TA Θ W n r c ∧ (∀ n, ∃ m, closure (Q Θ W m c) ⊆ Q Θ W n c) ∧ ∀ n, ∃ i, 0 < i ∧ (f c)^[i] 0 ∈ P Θ n c 0} = 0 := by
  refine measure_mono_null (t := ⋃ m : ℕ, ⋃ s : ℕ, {c | Los Θ W n r m s c}) (fun c ⟨h, hcl, hrec⟩ => ?_) (measure_iUnion_null fun m => measure_iUnion_null fun s => los_null B m s)
  obtain ⟨D, hD, k₀, h1⟩ := loss_one B h hr hcl
  obtain ⟨m, hm⟩ := exists_nat_ge D
  have hm0 : (0 : ℝ) < m := hD.trans_le hm
  have ho0 := B.orb_ne h.hd h.hm
  have T : Tab (tb Θ c) := (B.pz h.hd h.hm.1).tab ho0 hrec fun i hi => by
    by_contra! h2; obtain ⟨p, hp⟩ := (B.pz h.hd h.hm.1).per_ren ho0 hi h2; exact h.hr p hp
  have h2 : ¬ Summable (gn Θ n m c) := fun h2 => crt_div T n (by
    refine (h2.mul_left (m : ℝ)).congr fun k => ?_
    unfold gn indicator
    split_ifs
    · field_simp
    · simp)
  obtain ⟨s, hs, h3⟩ := residue (gn_nonneg m) h2 hr k₀
  refine mem_iUnion₂.2 ⟨m, s, h, fun k hk hkt => ?_, h3⟩
  have hkt' : (f c)^[k] c ∈ P Θ n c 0 := by rw [Pz.w_succ]; exact hkt
  refine le_trans (mul_le_mul_left ?_ _) (h1 k (hs.le.trans hk) hkt')
  have e : gn Θ n m c k = 1 / ((m : ℝ) * 2 ^ crt (tb Θ c) n k) := indicator_of_mem (show k ∈ {k | tb Θ c (k + 1) n} from hkt) _
  rw [e]
  gcongr

/-- **away from `α`, the points in `P_n(0)` are in small pieces inside** -/
lemma Pz.exists_ret {α : ℂ} (Z : Pz Θ c α) (ho : ∀ n, (f c)^[n] 0 ≠ α) {k : ℕ} (hcS : c ∉ Sk Θ c α k) {O : Set ℂ} (hO : O ∈ 𝓝 α) (hoff : ∀ i, (f c)^[i] 0 ∉ O) (n : ℕ) :
    ∃ r, 1 ≤ r ∧ ∀ i, (f c)^[i] c ∈ P Θ n c 0 → closure (P Θ (n + r) c ((f c)^[i] c)) ⊆ P Θ n c 0 := by
  obtain ⟨N, hN⟩ := Z.star_shrinks hcS hO
  refine ⟨N + 1, by omega, fun i hi => ?_⟩
  rw [← Pz.P_same hi]
  by_contra h
  rw [Pz.w_succ] at h
  have h1 := Z.touch_iter (Nat.succ_pos N) (Prim.fill_iter Z.zero_fill (i + 1)) (fun m => by rw [← Function.iterate_add_apply]; exact ho _) h
  rw [← Function.iterate_add_apply] at h1
  exact hoff _ (hN (N + 1) (Nat.le_succ _) (subset_closure h1))

end MLC.Yoc
