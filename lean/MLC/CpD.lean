module

public import MLC.CpC
public import MLC.QbH

@[expose] public section

/-! # Repeated words

* **`center_lim`: the set of the centers and the points of `∂M` is closed**: near a parameter with an attracting cycle of period `q` all centers satisfy `f_c^q(0) = 0`; `idx_comp`: the tuning maps send it into itself;
* `pseq`: the periodic sequence of a word, `pre_pseq`; `spl`, `itin_spl`: the itinerary of a point of a copy;
* **`exists_fix`: the tuning map of a word `v ≠ []` has one fixed point**, and its itinerary is `v v v …`; `iter_lim`: all orbits converge to it;
* `exists_other`: for each point there is another one with an itinerary with bounded periods. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Centers and boundary points -/

lemma deriv_zero (c : ℂ) {q : ℕ} (hq : 0 < q) : deriv (f c)^[q] 0 = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have h1 : HasDerivAt (f c) 0 0 := by simpa using hasDerivAt_f' c 0
  have h2 : HasDerivAt (f c)^[q] (deriv (f c)^[q] (f c 0)) (f c 0) := ((Pseudo.f_iter_diff c q) _).hasDerivAt
  have h3 := (h2.comp (0 : ℂ) h1).deriv
  rw [← iterate_succ] at h3
  rw [h3]; simp

/-- a center with an attracting cycle of period `p` has a critical orbit of period dividing `p` -/
lemma center_per {c : ℂ} {p q : ℕ} (hc : c ∈ ParamFacts.AttP p) (hq : 0 < q) (h : (f c)^[q] 0 = 0) : (f c)^[p] 0 = 0 := by
  obtain ⟨z, m, C, hm⟩ := hc
  have h0 : 0 < minimalPeriod (f c) 0 := IsPeriodicPt.minimalPeriod_pos hq h
  have e : p = minimalPeriod (f c) 0 := Vertex.attracting_period C.pos h0 C.per rfl (by rw [Vertex.m, C.mult]; exact hm) (by rw [Vertex.m, deriv_zero c h0, norm_zero]; exact one_pos)
  rw [e]; exact iterate_minimalPeriod

/-- **limits of centers are centers or points of `∂M`** -/
theorem center_lim {y : ℕ → M} {y₀ : M} (h : ∀ j, ∃ q, 0 < q ∧ (f (y j : ℂ))^[q] 0 = 0) (hl : Tendsto y atTop (𝓝 y₀)) : y₀ ∈ Idx := by
  by_cases hf : (y₀ : ℂ) ∈ frontier M
  · exact .inl hf
  have hi : (y₀ : ℂ) ∈ interior M := by
    by_contra hi; exact hf ⟨subset_closure y₀.2, hi⟩
  obtain ⟨p, hp⟩ : ∃ p, (y₀ : ℂ) ∈ ParamFacts.AttP p := by
    refine Hyp.att_of_not_rep hi fun hr => ?_
    rw [Hyp.interior_eq] at hi
    obtain ⟨n, hn, z, hz, hd⟩ := hi
    exact absurd (hr n hn z hz) (not_lt.2 hd.le)
  have hp0 : 0 < p := by obtain ⟨z, m, C, -⟩ := hp; exact C.pos
  have hl' : Tendsto (fun j => (y j : ℂ)) atTop (𝓝 (y₀ : ℂ)) := (continuous_subtype_val.tendsto _).comp hl
  refine .inr ⟨p, hp0, ?_⟩
  have h1 : Continuous fun c : ℂ => (f c)^[p] 0 := continuous_orbit p
  refine tendsto_nhds_unique ((h1.tendsto _).comp hl') (tendsto_const_nhds.congr' ?_)
  filter_upwards [hl'.eventually ((ParamFacts.attP_open Qch.charts p).mem_nhds hp)] with j hj
  obtain ⟨q, hq, hq0⟩ := h j
  exact (center_per hj hq hq0).symm

/-- **the tuning maps send centers and points of `∂M` to such points** -/
theorem idx_comp (v : List (𝕋).P) {y : M} (hy : y ∈ Idx) : (𝕋).comp v y ∈ Idx := by
  rcases hy with hy | ⟨q, hq, h⟩
  · obtain ⟨w, q, h1, h2⟩ := centers hy
    exact center_lim (y := fun j => (𝕋).comp v (w j)) (fun j => comp_center v (h2 j).1 (h2 j).2.1) (((𝕋).continuous_comp v).tendsto y |>.comp h1)
  · exact .inr (comp_center v hq h)

lemma idx_iter (v : List (𝕋).P) {y : M} (hy : y ∈ Idx) (k : ℕ) : ((𝕋).comp v)^[k] y ∈ Idx := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [iterate_succ_apply']; exact idx_comp v ih

/-! ## 2. Itineraries -/

/-- the periodic sequence of a word -/
def pseq (v : List (𝕋).P) (hv : v ≠ []) (j : ℕ) : (𝕋).P := v.getD (j % v.length) (v.head hv)

lemma len_pos {α : Type*} {v : List α} (hv : v ≠ []) : 0 < v.length := List.length_pos_iff.2 hv

lemma pseq_mem {v : List (𝕋).P} (hv : v ≠ []) (j : ℕ) : pseq v hv j ∈ v := by
  rw [pseq, List.getD_eq_getElem _ _ (Nat.mod_lt _ (len_pos hv))]
  exact List.getElem_mem _

/-- the beginnings of the periodic sequence -/
lemma pre_pseq {v : List (𝕋).P} (hv : v ≠ []) (k : ℕ) : (𝕋).comp ((𝕋).pre (pseq v hv) (v.length * k)) = ((𝕋).comp v)^[k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : (𝕋).pre (pseq v hv) v.length = v := List.ext_getElem (by simp) fun j h1 h2 => by
      simp [TuningData.pre, pseq, Nat.mod_eq_of_lt h2, List.getElem?_eq_getElem h2]
    have h2 : (fun j => pseq v hv (v.length + j)) = pseq v hv := funext fun j => by rw [pseq, pseq, Nat.add_mod_left]
    rw [Nat.mul_succ, Nat.add_comm, (𝕋).pre_add, h1, h2, (𝕋).comp_append, ih, iterate_succ']

/-- `l` up to `N`, then `m` -/
def spl (N : ℕ) (l m : ℕ → (𝕋).P) (j : ℕ) : (𝕋).P := if j < N then l j else m (j - N)

lemma pre_spl (N : ℕ) (l m : ℕ → (𝕋).P) (n : ℕ) : (𝕋).pre (spl N l m) (N + n) = (𝕋).pre l N ++ (𝕋).pre m n := by
  rw [(𝕋).pre_add]
  congr 1
  · exact List.map_congr_left fun j hj => ite_eq_left (List.mem_range.1 hj)
  · refine List.map_congr_left fun j _ => ?_
    rw [spl, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- the itinerary of a point of a copy -/
lemma itin_spl {y : M} {m : ℕ → (𝕋).P} (h : (𝕋).Itin y m) (N : ℕ) (l : ℕ → (𝕋).P) : (𝕋).Itin ((𝕋).comp ((𝕋).pre l N) y) (spl N l m) := fun n => by
  refine pre_le (Nat.le_add_left n N) ?_
  rw [pre_spl]
  obtain ⟨z, hz⟩ := h n
  exact ⟨z, by rw [(𝕋).comp_append, comp_apply, hz]⟩

lemma itin_fix {v : List (𝕋).P} (hv : v ≠ []) {y : M} (h : (𝕋).comp v y = y) : (𝕋).Itin y (pseq v hv) := fun n => by
  refine pre_le (Nat.le_mul_of_pos_left n (len_pos hv)) ⟨y, ?_⟩
  rw [pre_pseq]
  exact iterate_fixed h n

/-- **the tuning map of a word has one fixed point** -/
theorem exists_fix {v : List (𝕋).P} (hv : v ≠ []) : ∃ x : M, (𝕋).comp v x = x ∧ (𝕋).Itin x (pseq v hv) ∧ ∀ y, (𝕋).comp v y = y → y = x := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ i ∈ v, (𝕋).period i ≤ b := ⟨(v.map (𝕋).period).sum, fun i hi => List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hi)⟩
  obtain ⟨x, hx, -⟩ := Mx.exists_feig (pseq v hv) fun k => hb _ (pseq_mem hv k)
  refine ⟨x, itin_eq hx ?_, hx, fun y hy => itin_eq hx (itin_fix hv hy)⟩
  have h1 := itin_spl hx (v.length * 1) (pseq v hv)
  rw [pre_pseq, iterate_one] at h1
  have e : spl (v.length * 1) (pseq v hv) (pseq v hv) = pseq v hv := funext fun j => by
    rw [spl, mul_one]
    split_ifs with h
    · rfl
    · rw [pseq, pseq, ← Nat.mod_eq_sub_mod (not_lt.1 h)]
  rwa [e] at h1

/-- all orbits of the tuning map of a word converge to the fixed point -/
lemma iter_lim {v : List (𝕋).P} (hv : v ≠ []) {x : M} (hx : (𝕋).comp v x = x) (w : M) : Tendsto (fun k => ((𝕋).comp v)^[k] w) atTop (𝓝 x) := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ i ∈ v, (𝕋).period i ≤ b := ⟨(v.map (𝕋).period).sum, fun i hi => List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hi)⟩
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨N, hN⟩ := copy_small b hη
  refine ⟨N, fun k hk => hN ((𝕋).pre (pseq v hv) (v.length * k)) (fun i hi => ?_) ?_ _ ⟨w, by rw [pre_pseq]⟩ _ ⟨x, by rw [pre_pseq]; exact iterate_fixed hx k⟩⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    exact hb _ (pseq_mem hv j)
  · rw [TuningData.pre_length]; exact hk.trans (Nat.le_mul_of_pos_left k (len_pos hv))

/-- there are two letters -/
lemma two_letters : ∃ i j : (𝕋).P, i ≠ j := by
  have A := ((Tn.sys Tn.dht).angleTuning Tn.dht TnI.tuneRay).all
  obtain ⟨i, -, hi⟩ := A 2 le_rfl
  obtain ⟨j, -, hj⟩ := A 3 (by norm_num)
  refine ⟨i, j, ?_⟩
  rintro rfl
  have h1 := hi.symm.trans hj
  have h2 : Chart.e (1 / (2 : ℕ)) = -1 := by
    rw [Chart.e, ← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
  have h3 : Chart.e (1 / (3 : ℕ)) ^ 3 = 1 := by
    rw [Chart.e, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]; congr 1; push_cast; ring
  rw [← h1, h2] at h3
  norm_num at h3

lemma exists_other (x : M) : ∃ (w : M) (l : ℕ → (𝕋).P) (b : ℕ), w ≠ x ∧ (𝕋).Itin w l ∧ ∀ k, (𝕋).period (l k) ≤ b := by
  obtain ⟨i, j, hij⟩ := two_letters
  obtain ⟨w, hw, -⟩ := Mx.exists_feig (fun _ => i) fun _ => le_rfl
  obtain ⟨w', hw', -⟩ := Mx.exists_feig (fun _ => j) fun _ => le_rfl
  by_cases h : w = x
  · exact ⟨w', _, _, fun h' => hij (congrFun (itin_uniq (h ▸ hw) (h' ▸ hw')) 0), hw', fun _ => le_rfl⟩
  · exact ⟨w, _, _, h, hw, fun _ => le_rfl⟩

end MLC.Ar
