module

public import MLC.JcC
public import MLC.ArZY
public import MLC.ArY

@[expose] public section

/-! # Finite cuts around the little sets

`notes-review/Julia-lc-plan.md`, section 2, (A). `H : Lvm b c …` are the levels of `c`, `Kn c (n k)` the little set of level `k`.
* `e4_fill`: the four rays of a level meet the filled Julia set in two points;
* `no_hit`: a point whose orbit meets the little set two levels deeper does not land at these two points;
* `cut_gen`: the cut of one level;
* **`cut_lvl`: the fibre of such a point of `Kn c (n (k + 1))` is in `Kn c (n (k + 1))`.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Jc
open MLC.HC MLC.Lit MLC.LitRen MLC.StarRot MLC.Tn
open MLC.Tun (Po Co Kn)
open MLC.Prim (fill)
open MLC.Btt (Phi Rb)
open MLC.Wd (Lvm)

variable {b : ℕ} {c : ℂ} {L₀ : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

lemma ry_fill (hc : c ∈ M) {y z : ℂ} {θ : ℝ} (hz : z ∈ fill c) (h : z ∈ ry (Rb c) y θ) : z = y := by
  rcases h with h | ⟨s, hs, rfl⟩
  · exact h
  · exact absurd hz (Wz.rb_fill hc θ hs)

lemma per_iter {m : ℕ} {z : ℂ} (h : (f c)^[m] z = z) (j : ℕ) : (f c)^[m * j] z = z := by
  rw [iterate_mul]; exact iterate_fixed h j

/-- a point whose orbit meets the little set of level `k + 3` does not land at a point of period `n (k + 1)` -/
lemma no_hit (H : Lvm b c L₀ n t t' ρ y) (k : ℕ) {x v : ℂ} (hx : ∃ s, (f c)^[s] x ∈ Kn c (n (k + 3))) (hv : (f c)^[n (k + 1)] v = v) (j : ℕ) : (f c)^[j] x ≠ v := by
  rintro rfl
  obtain ⟨s, hs⟩ := hx
  obtain ⟨-, K, -, T⟩ := Ar.pet H (k + 2)
  have hp := H.pos (k + 3)
  -- the orbit is in the deep little set at a late time
  have h1 : (f c)^[n (k + 3) * j + s] x ∈ Kn c (n (k + 3)) := by
    rw [iterate_add_apply]
    have := Ar.lit_mod T (n (k + 3) * j)
    rw [Nat.mul_mod_right, iterate_zero, image_id] at this
    exact this.symm ▸ mem_image_of_mem _ hs
  have hj : j ≤ n (k + 3) * j := Nat.le_mul_of_pos_left j hp
  obtain ⟨i, hi⟩ : ∃ i, n (k + 3) * j + s = i + j := ⟨n (k + 3) * j + s - j, by omega⟩
  rw [hi, iterate_add_apply] at h1
  set z := (f c)^[i] ((f c)^[j] x)
  have hz : (f c)^[n (k + 1)] z = z := by
    simp only [z]; rw [← iterate_add_apply, add_comm, iterate_add_apply, hv]
  have h2 : z ∈ Kn c (n (k + 2)) := Ar.kn_sub H (k + 2) h1
  have hlt : n (k + 1) < n (k + 2) := H.mono (Nat.lt_succ_self _)
  refine Ar.no_touch H (k + 1) (i := 0) (j := n (k + 1)) (z := z) ?_ ⟨z, h2, rfl⟩ ⟨z, h2, hz⟩ 0 ⟨z, h1, rfl⟩
  rw [Nat.zero_mod, Nat.mod_eq_of_lt hlt]
  exact (H.pos (k + 1)).ne

/-- **finite cuts around a little set**, for points that do not land at points of its period -/
theorem cut_gen (hc : c ∈ M) {m : ℕ} {s s' : ℝ} {r : ℂ} (P : Po m s s' r) (hco : c ∈ Co m s s' r) (hr : c ≠ r) {x : fill c} (hper : ∀ v, (f c)^[m] v = v → ∀ j, (f c)^[j] x ≠ v) (hxK : (x : ℂ) ∈ Kn c m) :
    ∀ w ∈ fib x, (w : ℂ) ∈ Kn c m := by
  have hw := ((co_iff P hc hr).1 hco).1
  obtain ⟨y₀, y₁, α, U', U, e, D, -, -, -, -, hE, -⟩ := data4 P hc hw
  set E := E4 m s s' c
  set S := S4 m s s' c
  have hEc : IsClosed E := e4_closed P hc hw
  have hSo : IsOpen S := hEc.isOpen_compl.connectedComponentIn
  have hSE : ∀ z ∈ S, z ∉ E := fun z hz => connectedComponentIn_subset _ _ hz
  have hclos : ∀ z ∈ closure S, z ∉ E → z ∈ S := fun z hz hzE => Funnel.clos_comp hEc hz hzE
  have hEf : ∀ z ∈ fill c, z ∈ E → z = y₀ ∨ z = y₁ := fun z hz hzE => by
    rw [hE] at hzE
    rcases hzE with (h | h) | (h | h)
    · exact .inl (ry_fill hc hz h)
    · exact .inl (ry_fill hc hz h)
    · exact .inr (ry_fill hc hz h)
    · exact .inr (ry_fill hc hz h)
  have hfix : (f c)^[m] y₀ = y₀ := D.crit.fix
  have hno : ∀ j, (f c)^[j] x ∉ E := fun j hj => by
    rcases hEf _ (F_iter j x ▸ ((F c)^[j] x).2) hj with h | h
    · exact hper _ hfix j h
    · exact hper _ hfix (m + j) (by rw [iterate_add_apply, h]; exact D.pull.map')
  intro w hwf
  by_contra hcon
  rw [kn_iff P hco hr] at hxK hcon
  push Not at hcon
  obtain ⟨j, hj⟩ := hcon (fill_f w.2)
  have h1 := hxK.2 j
  have e1 : ∀ u : fill c, ((f c)^[m])^[j] (f c u) = (((F c)^[m * j + 1] u : fill c) : ℂ) := fun u => by rw [F_iter, ← iterate_mul, iterate_succ_apply]
  rw [e1] at h1 hj
  have h2 : (((F c)^[m * j + 1] x : fill c) : ℂ) ∈ S := hclos _ h1 (by rw [F_iter]; exact hno _)
  refine fib_iter hwf (m * j + 1) ⟨Subtype.val ⁻¹' (E ∩ closure S), Subtype.val ⁻¹' S, Subtype.val ⁻¹' (closure S)ᶜ, ?_, hSo.preimage continuous_subtype_val, isClosed_closure.isOpen_compl.preimage continuous_subtype_val, ?_, ?_, h2, hj⟩
  · refine ((toFinite {y₀, y₁}).preimage Subtype.val_injective.injOn).subset fun z hz => ?_
    exact hEf _ z.2 hz.1
  · exact disjoint_left.2 fun z hz hz' => hz' (subset_closure hz)
  · ext z
    constructor
    · rintro (h | h) ⟨h3, h4⟩
      · exact hSE _ h h3
      · exact h h4
    · intro h
      by_cases h3 : (z : ℂ) ∈ closure S
      · exact .inl (hclos _ h3 fun h4 => h ⟨h4, h3⟩)
      · exact .inr h3

theorem cut_lvl (H : Lvm b c L₀ n t t' ρ y) (k : ℕ) {x : fill c} (hx : ∃ s, (f c)^[s] x ∈ Kn c (n (k + 3))) (hxK : (x : ℂ) ∈ Kn c (n (k + 1))) :
    ∀ w ∈ fib x, (w : ℂ) ∈ Kn c (n (k + 1)) :=
  cut_gen H.mem (H.po k) (H.co k).1 (H.co k).2 (fun _ hv j => no_hit H k hx hv j) hxK

end MLC.Jc
