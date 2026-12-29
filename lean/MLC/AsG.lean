module

public import MLC.AsF

@[expose] public section

/-! # The parameters of the puzzle that are not renormalizable have area zero

Three cases for the critical orbit:
* `non_adm`: `0` does not return to some `P_N(0)`. All `f^k` are univalent on `P_{N+k}(d)`;
* `alpha_adm`: `0` is recurrent and the orbit comes near `α`. `T` is the first time in the star `S_e`, `k` the first time after `T + e - n` in `P_{n+1}(0)`: `f^k` is univalent on `P_{n+k}(d)`;
* `0` is recurrent and the orbit stays away from `α`: `ta_null`.
In the first two cases `M` is porous at `d` (`uni_adm`). **`nonren_null`**: the area is zero. -/

open Set Filter Topology Metric Complex MeasureTheory Function

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR MLC.Ar
open MLC.Prim (fill)

namespace Pz
variable {Θ : Finset ℝ} {c α : ℂ} (Z : Pz Θ c α)
include Z

/-- a deeper piece of a point of a star is in the star -/
lemma sk_piece {x y : ℂ} {e m : ℕ} (hem : e ≤ m) (hx : x ∈ fill c) (hxS : x ∈ Sk Θ c α e) (hxG : x ∉ G Θ e c) (hy : y ∈ P Θ m c x) : y ∈ Sk Θ c α e := by
  have h1 := Z.P_anti hx hem hy
  have h2 : x ∈ P Θ e c x := P_mem hxG
  rw [Z.P_eq hx] at h1 h2
  exact meet_sk hxS h2 h1

/-- **rings of large depth**, in the recurrent case -/
lemma deep_ring (hr : ∀ p, ¬ Renorm c p) (ho : ∀ n, (f c)^[n] 0 ≠ α) (hrec : ∀ n K, ∃ i > K, (f c)^[i] 0 ∈ P Θ n c 0) (K : ℕ) : ∃ n ≥ K, closure (P Θ (n + 1) c 0) ⊆ P Θ n c 0 := by
  obtain ⟨n, hn⟩ := Z.exists_ring hr ho
  obtain ⟨i, hi, hin⟩ := hrec (n + 1) K
  refine ⟨n + i, by omega, ?_⟩
  have h0 := Z.zero_fill
  have h1 : IsPreconnected (closure (P Θ (n + i + 1) c 0)) := isPreconnected_connectedComponentIn.closure
  refine h1.subset_connectedComponentIn (subset_closure (P_mem (Z.orb_off h0 ho 0 _))) fun x hx hxG => ?_
  have h2 : (f c)^[i] x ∈ closure (P Θ (n + 1) c 0) := by
    rw [← P_same hin, ← Z.img_iter h0 ho, show n + 1 + i = n + i + 1 by omega]
    exact image_closure_subset_closure_image (iter_cont c i) (mem_image_of_mem _ hx)
  exact connectedComponentIn_subset _ _ (hn h2) (G_add.1 hxG)

end Pz

variable {Θ : Finset ℝ} {W : Set ℂ} {α : ℂ → ℂ} {d : ℂ} {n k : ℕ}

/-- univalence, seen at the critical point -/
lemma un_of (Z : Pz Θ d (α d)) (ho : ∀ n, (f d)^[n] 0 ≠ α d) (h : ∀ i < k, (0 : ℂ) ∉ P Θ (n + (k - i)) d ((f d)^[i] d)) : Un Θ d n k := fun j hj hjk hd => by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  refine h i (by omega) ?_
  have hdK : d ∈ fill d := by simpa [f] using Prim.fill_iter Z.zero_fill 1
  have hod : ∀ n, (f d)^[n] d ≠ α d := fun n => by rw [Pz.w_succ]; exact ho _
  have h1 : (0 : ℂ) ∈ P Θ (n + k - (i + 1) + 1) d ((f d)^[i] d) := by
    rw [Z.P_crit (Prim.fill_iter hdK i) (Z.orb_off hdK hod _ _), ← iterate_succ_apply' (f d)]; exact hd
  rwa [show n + k - (i + 1) + 1 = n + (k - i) by omega] at h1

/-- a sequence of times gives a point for `uni_adm` -/
lemma adm_of_seq (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep) (hcl : ∀ n, ∃ m, closure (Q Θ W m d) ⊆ Q Θ W n d) (hpt : ⋂ n, Q Θ W n d = {d}) {A : Set ℂ} (hAb : Bornology.IsBounded A) (hA : ∀ x ∈ closure A, x ∉ G Θ n d)
    (h : ∀ K, ∃ k ≥ K, Un Θ d n k ∧ (f d)^[k] d ∈ A) : ∃ κ > 0, Adm κ M d := by
  have Z := B.pz hd hm.1
  have hdK : d ∈ fill d := by simpa [f] using Prim.fill_iter Z.zero_fill 1
  choose k hk hU hkA using h
  have hcpt : IsCompact (closure A) := Metric.isCompact_of_isClosed_isBounded isClosed_closure hAb.closure
  obtain ⟨y, hy, s, hs, hlim⟩ := hcpt.tendsto_subseq fun K => subset_closure (hkA K)
  have hyK : y ∈ fill d := (fill_closed hm.1).mem_of_tendsto hlim (Eventually.of_forall fun _ => Prim.fill_iter hdK _)
  refine uni_adm B hd hm hcl hpt hyK (hA y hy) fun ρ hρ K => ?_
  obtain ⟨j, h1, h2⟩ := ((hs.tendsto_atTop.eventually_ge_atTop K).and (Metric.tendsto_nhds.1 hlim ρ hρ)).exists
  exact ⟨k (s j), h1.trans (hk _), hU _, h2⟩

/-- **`0` is not recurrent** -/
theorem non_adm (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep) (hren : ∀ p, ¬ Renorm d p) (hcl : ∀ n, ∃ m, closure (Q Θ W m d) ⊆ Q Θ W n d) (hpt : ⋂ n, Q Θ W n d = {d}) {N : ℕ} (hN : ∀ i, 0 < i → (f d)^[i] 0 ∉ P Θ N d 0) : ∃ κ > 0, Adm κ M d := by
  have Z := B.pz hd hm.1
  have ho := B.orb_ne hd hm
  have h0 := Z.zero_fill
  have hw : ∀ i, (f d)^[i] 0 ∈ fill d := fun i => Prim.fill_iter h0 i
  have hon : ∀ i n, (f d)^[n] ((f d)^[i] 0) ≠ α d := fun i n => by rw [← Function.iterate_add_apply]; exact ho _
  -- the orbit does not stay near `α`
  obtain ⟨r, hr⟩ : ∃ r, {i | closure (P Θ (N + r) d ((f d)^[i] 0)) ⊆ P Θ N d ((f d)^[i] 0)}.Infinite := by
    by_contra! hcon
    obtain ⟨k₀, hk₀⟩ := Z.exists_off hren
    have h1 : Tendsto (fun i => (f d)^[i] 0) atTop (𝓝 (α d)) := by
      refine tendsto_def.2 fun O hO => ?_
      obtain ⟨m, hm⟩ := Z.star_shrinks hk₀ hO
      obtain ⟨b, hb⟩ := (hcon (m + 1)).bddAbove
      filter_upwards [eventually_gt_atTop (b + N)] with i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = N + j := ⟨i - N, by omega⟩
      have h3 := Z.touch_iter (Nat.succ_pos m) (hw j) (hon j) (N := N) fun h => by
        have h4 : j ≤ b := hb h
        omega
      rw [← Function.iterate_add_apply] at h3
      exact hm (m + 1) (Nat.le_succ m) (subset_closure h3)
    obtain ⟨i, hi⟩ := rep_reach Z.fix Z.rep (fun i => Function.iterate_succ_apply' _ _ _) h1
    exact ho i hi
  -- the union of the pieces with a ring
  set 𝒬 : Set (Set ℂ) := {A | (∃ x ∈ fill d, x ∉ G Θ (N + r) d ∧ A = P Θ (N + r) d x) ∧ ∀ x ∈ closure A, x ∉ G Θ N d} with h𝒬
  have hfin : 𝒬.Finite := (Z.fin_pieces (N + r)).subset fun _ h => h.1
  refine adm_of_seq B hd hm hcl hpt (n := N) (A := ⋃₀ 𝒬) ((Bornology.isBounded_sUnion hfin).2 ?_) ?_ fun K => ?_
  · rintro _ ⟨⟨x, hx, -, rfl⟩, -⟩; exact Z.P_bdd hx
  · intro x hx
    rw [hfin.closure_sUnion] at hx
    obtain ⟨A, hA, hx⟩ := mem_iUnion₂.1 hx
    exact hA.2 x hx
  · obtain ⟨i, hi, hKi⟩ := hr.exists_gt K
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    refine ⟨k, by omega, un_of Z ho fun i hi h => ?_, ?_⟩
    · rw [Pz.w_succ] at h
      exact hN (i + 1) (Nat.succ_pos _) (Z.P_anti h0 (Nat.le_add_right _ _) (Pz.P_symm (Pz.P_mem (Z.orb_off h0 ho _ _)) h))
    · rw [Pz.w_succ]
      exact mem_sUnion.2 ⟨_, ⟨⟨_, hw _, Z.orb_off h0 ho _ _, rfl⟩, fun x hx => connectedComponentIn_subset _ _ (hi hx)⟩, Pz.P_mem (Z.orb_off h0 ho _ _)⟩

/-- **`0` is recurrent, and the orbit comes near `α`** -/
theorem alpha_adm (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep) (hren : ∀ p, ¬ Renorm d p) (hcl : ∀ n, ∃ m, closure (Q Θ W m d) ⊆ Q Θ W n d) (hpt : ⋂ n, Q Θ W n d = {d})
    (hrec : ∀ n K, ∃ i > K, (f d)^[i] 0 ∈ P Θ n d 0) (hα : ∀ O ∈ 𝓝 (α d), ∃ i, (f d)^[i] 0 ∈ O) : ∃ κ > 0, Adm κ M d := by
  classical
  have Z := B.pz hd hm.1
  have ho := B.orb_ne hd hm
  have h0 := Z.zero_fill
  have hdK : d ∈ fill d := by simpa [f] using Prim.fill_iter h0 1
  have hod : ∀ n, (f d)^[n] d ≠ α d := fun n => by rw [Pz.w_succ]; exact ho _
  have hw : ∀ i, (f d)^[i] d ∈ fill d := fun i => Prim.fill_iter hdK i
  have hG : ∀ i m, (f d)^[i] d ∉ G Θ m d := Z.orb_off hdK hod
  obtain ⟨k₀, hk₀⟩ := Z.exists_off hren
  obtain ⟨n, hn, hring⟩ := Z.deep_ring hren ho hrec k₀
  have h0S : (0 : ℂ) ∉ Sk Θ d (α d) (n + 1) := fun h => by
    have h1 := Z.sk_map h
    rw [show f d 0 = d by simp [f]] at h1
    exact hk₀ (Z.sk_anti hn h1)
  refine adm_of_seq B hd hm hcl hpt (n := n) (A := P Θ (n + 1) d 0) (Z.P_bdd h0) (fun x hx => connectedComponentIn_subset _ _ (hring hx)) fun K => ?_
  -- the first time in the star of depth `e`
  set e := n + 1 + K with he
  have hT : ∃ t, (f d)^[t] d ∈ Sk Θ d (α d) e := by
    obtain ⟨i, hi⟩ := hα _ (inter_mem (Z.sk_open.mem_nhds (Z.α_sk (k := e))) (isClosed_singleton.isOpen_compl.mem_nhds (show α d ∈ ({0} : Set ℂ)ᶜ from Z.α0)))
    rcases i with _ | i
    · exact (hi.2 rfl).elim
    · exact ⟨i, by rw [Pz.w_succ]; exact hi.1⟩
  set t := Nat.find hT with ht
  have hk : ∃ k, t + e - n ≤ k ∧ (f d)^[k] d ∈ P Θ (n + 1) d 0 := by
    obtain ⟨i, hi, h1⟩ := hrec (n + 1) (t + e)
    exact ⟨i - 1, by omega, by rw [Pz.w_succ, show i - 1 + 1 = i by omega]; exact h1⟩
  have hk1 := (Nat.find_spec hk).1
  refine ⟨Nat.find hk, by omega, un_of Z ho fun i hi h => ?_, (Nat.find_spec hk).2⟩
  set k := Nat.find hk with hkd
  have hk2 : t + e - n ≤ k := hk1
  rcases lt_or_ge i t with h1 | h1
  · -- before the star: `0` would come into the star earlier
    obtain ⟨l, hl⟩ : ∃ l, t = i + (l + 1) := ⟨t - i - 1, by omega⟩
    have h2 := mem_image_of_mem (f d)^[l + 1] h
    rw [show n + (k - i) = n + (k - t) + (l + 1) by omega, Z.img_iter (hw i) (fun m => by rw [← iterate_add_apply]; exact hod _), ← iterate_add_apply, show l + 1 + i = t by omega] at h2
    have h3 := Z.sk_piece (show e ≤ n + (k - t) by omega) (hw t) (Nat.find_spec hT) (hG _ _) h2
    rw [← Pz.w_succ] at h3
    exact Nat.find_min hT (show l < t by omega) h3
  · have h2 : (0 : ℂ) ∈ P Θ (n + 1) d ((f d)^[i] d) := Z.P_anti (hw i) (by omega) h
    rcases lt_or_ge i (t + e - n) with h3 | h3
    · -- in the star
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      have h4 : ∀ j m x, x ∈ Sk Θ d (α d) (m + j) → (f d)^[j] x ∈ Sk Θ d (α d) m := fun j => by
        induction j with
        | zero => exact fun m x hx => hx
        | succ j ih => exact fun m x hx => by rw [iterate_succ_apply]; exact ih m _ (Z.sk_map hx)
      have h5 : (f d)^[t + j] d ∈ Sk Θ d (α d) (n + 1) := by
        rw [Nat.add_comm t j, iterate_add_apply]
        exact h4 j _ _ (Z.sk_anti (show n + 1 + j ≤ e by omega) (Nat.find_spec hT))
      exact h0S (Z.sk_piece le_rfl (hw _) h5 (hG _ _) h2)
    · -- after the star, before the return
      exact Nat.find_min hk hi ⟨h3, Pz.P_symm (Pz.P_mem (hG _ _)) h2⟩

/-- **the nonrenormalizable parameters of one base have area zero** -/
theorem base_null (B : Base Θ W α) (hs : ∃ r, (∀ x ∈ M, x ∈ closure W → x ∈ W ∨ x = r) ∧ RootOff W r) : volume {c | c ∈ W ∧ c ∈ Mrep ∧ ∀ p, ¬ Renorm c p} = 0 := by
  have h1 : volume {c | c ∈ M ∧ ∃ κ > 0, Adm κ M c} = 0 := adm_null (S := M) (fun _ h => h.1) fun _ h => And.right h
  have h2 : volume (⋃ n : ℕ, ⋃ r : ℕ, {c | 1 ≤ r ∧ TA Θ W n r c ∧ (∀ n, ∃ m, closure (Q Θ W m c) ⊆ Q Θ W n c) ∧ ∀ n, ∃ i, 0 < i ∧ (f c)^[i] 0 ∈ P Θ n c 0}) = 0 :=
    measure_iUnion_null fun n => measure_iUnion_null fun r => by
      by_cases hr : 1 ≤ r
      · exact measure_mono_null (fun _ h => h.2) (ta_null B hr n)
      · exact measure_mono_null (fun _ h => (hr h.1).elim) measure_empty
  refine measure_mono_null (fun c (hc : c ∈ W ∧ c ∈ Mrep ∧ ∀ p, ¬ Renorm c p) => ?_) (measure_union_null h1 h2)
  obtain ⟨hd, hm, hren⟩ := hc
  have Z := B.pz hd hm.1
  have ho := B.orb_ne hd hm
  have hcl := (exh B hd hm hren hs).1
  have hpt : ⋂ n, Q Θ W n c = {c} := (core_of exh exTimes transfer B hd hm hren hs).eq_singleton_of_mem (mem_iInter.2 fun n => B.Q_mem hd hm n)
  by_cases hrec : ∀ n, ∃ i, 0 < i ∧ (f c)^[i] 0 ∈ P Θ n c 0
  · by_cases hα : ∀ O ∈ 𝓝 (α c), ∃ i, (f c)^[i] 0 ∈ O
    · refine .inl ⟨hm.1, alpha_adm B hd hm hren hcl hpt (fun n K => ?_) hα⟩
      have T : Tab (tb Θ c) := Z.tab ho hrec fun i hi => by
        by_contra! h2; obtain ⟨p, hp⟩ := Z.per_ren ho hi h2; exact hren p hp
      exact T.far K n
    · push Not at hα
      obtain ⟨O, hO, hoff⟩ := hα
      obtain ⟨k₀, hk₀⟩ := Z.exists_off hren
      obtain ⟨r, hr, hret⟩ := Z.exists_ret ho hk₀ hO hoff 0
      exact .inr (mem_iUnion₂.2 ⟨0, r, hr, ⟨hd, hm, hren, hret⟩, hcl, hrec⟩)
  · push Not at hrec
    obtain ⟨N, hN⟩ := hrec
    exact .inl ⟨hm.1, non_adm B hd hm hren hcl hpt hN⟩

/-- **the nonrenormalizable parameters with only repelling cycles have area zero** -/
theorem nonren_null : volume {c : ℂ | c ∈ Mrep ∧ ∀ p, ¬ Renorm c p} = 0 := by
  refine measure_null_of_locally_null _ fun c hc => ?_
  have hm : c ∈ Mrep := hc.1
  obtain ⟨Θ, W, α, B, hd, n, t, t', r, R⟩ := exists_base hm
  refine ⟨W ∩ {c : ℂ | c ∈ Mrep ∧ ∀ p, ¬ Renorm c p}, inter_mem (mem_nhdsWithin_of_mem_nhds (B.opn.mem_nhds hd)) self_mem_nhdsWithin, ?_⟩
  have h1 := base_null B ⟨r, R.clo, rootOff B R⟩
  have h2 : W ∩ {c : ℂ | c ∈ Mrep ∧ ∀ p, ¬ Renorm c p} ⊆ {c | c ∈ W ∧ c ∈ Mrep ∧ ∀ p, ¬ Renorm c p} := fun x hx => ⟨hx.1, hx.2.1, hx.2.2⟩
  exact measure_mono_null h2 h1

end MLC.Yoc
