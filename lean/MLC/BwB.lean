module

public import MLC.BwA
public import MLC.UbF

@[expose] public section

/-! # Little sets of quadratic-like maps

[DL, Theorem 7.1] for quadratic-like maps, `notes-review/Bushes.md`, section 2.
* `Kg g U p`: **the little set of period `p` of `g : U → V`**, the filled set of any quadratic-like restriction of `g^p` with orbits in `U` and connected filled set. It is defined without choices, as `Tun.Kn` for polynomials;
* `kg_push`: a conjugacy to `f_x` maps it to `Kn x p`; `kg_eq`: it does not depend on the restriction; `kg_img`: the same for its images;
* `Gd`: **a good disk of a level**: a quadratic-like restriction between Jordan disks, whose range contains no other little sets of the deeper levels, and none of its own level if the level is primitive. -/

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.Bw
open MLC.HC MLC.Ck
open MLC.Mx (ModGe)
open MLC.Tun (Kn)
open MLC.Ar (Stay lp ql_push ql_small stay_dom kf_stay)
open MLC.Ly (Gl)

local notation "𝕋" => Tn.TT Tn.dht

/-- the little set of period `p` of the map `g` on `U` -/
def Kg (g : ℂ → ℂ) (U : Set ℂ) (p : ℕ) : Set ℂ :=
  {z | ∃ X Y, QL g^[p] X Y ∧ (∀ w ∈ X, ∀ i < p, g^[i] w ∈ U) ∧ 0 ∈ Kf g^[p] X ∧ IsConnected (Kf g^[p] X) ∧ z ∈ Kf g^[p] X}

variable {g : ℂ → ℂ} {U V X Y O : Set ℂ} {x : M} {p : ℕ} {H : ℂ ≃ₜ ℂ}

/-- the filled set of a restriction of `g^p` is in that of `g` -/
lemma kf_sub (hp : 1 ≤ p) (ho : ∀ w ∈ X, ∀ i < p, g^[i] w ∈ U) : Kf g^[p] X ⊆ Kf g U := fun z hz n => by
  rw [← Nat.mod_add_div n p, iterate_add_apply, iterate_mul]
  exact ho _ (hz _) _ (Nat.mod_lt _ hp)

/-- **a conjugacy maps the little set to that of the polynomial** -/
theorem kg_push (hQ : QL g U V) (h0 : 0 ∈ Kf g U) (L : Gl g U x H O) (hp : 1 ≤ p) (hX : QL g^[p] X Y) (ho : ∀ w ∈ X, ∀ i < p, g^[i] w ∈ U) (h0' : 0 ∈ Kf g^[p] X) (hc : IsConnected (Kf g^[p] X)) :
    H '' Kf g^[p] X = Kn (x : ℂ) p := by
  obtain ⟨E, F, a1, -, a3, a4⟩ := ql_small hQ h0 L.openO L.sub
  have h0E : 0 ∈ Kf g E := by rw [a4]; exact h0
  obtain ⟨E', F', b1, b2, b3, b4⟩ := ql_small hX h0' (stay_dom a1 h0E p).1 (((kf_sub hp ho).trans a4.symm.subset).trans (kf_stay p))
  obtain ⟨c1, c2⟩ := ql_push (y := x) (W := O) isOpen_univ H.continuous.continuousOn H.injective.injOn L.zero L.dyn hp b1 (subset_univ _) fun z hz i hi => a3 (b3 hz i hi.le)
  rw [b4] at c2
  rw [Tn.kn_of hp c1 (by rw [c2]; exact ⟨0, h0', L.zero⟩) (by rw [c2]; exact hc.image _ H.continuous.continuousOn), c2]

/-- the little set is the filled set of any restriction -/
theorem kg_eq (hQ : QL g U V) (hc : Cls x g U) (hp : 1 ≤ p) (hX : QL g^[p] X Y) (ho : ∀ w ∈ X, ∀ i < p, g^[i] w ∈ U) (h0' : 0 ∈ Kf g^[p] X) (hcn : IsConnected (Kf g^[p] X)) : Kg g U p = Kf g^[p] X := by
  obtain ⟨y, H, O, L⟩ := Ly.glob0 hQ hc.1
  ext z; constructor
  · rintro ⟨X', Y', a1, a2, a3, a4, a5⟩
    have h1 := (kg_push hQ hc.1 L hp a1 a2 a3 a4).trans (kg_push hQ hc.1 L hp hX ho h0' hcn).symm
    rwa [H.injective.image_injective h1] at a5
  · exact fun hz => ⟨X, Y, hX, ho, h0', hcn, hz⟩

/-- the conjugacy in the class -/
lemma exists_gl (hQ : QL g U V) (hc : Cls x g U) : ∃ (H : ℂ ≃ₜ ℂ) (O : Set ℂ), Gl g U x H O := by
  obtain ⟨y, H, O, L⟩ := Ly.glob0 hQ hc.1
  obtain rfl : y = x := Str.strUnique _ _ _ y x hQ ⟨hc.1, hc.2.1, L.hyb hQ⟩ hc
  exact ⟨H, O, L⟩

lemma gl_img (L : Gl g U x H O) {A : Set ℂ} (hA : A ⊆ Kf g U) (m : ℕ) : H '' (g^[m] '' A) = (f (x : ℂ))^[m] '' (H '' A) := by
  rw [image_image, image_image]
  exact image_congr fun z hz => Ar.gl_orb L (hA hz) m

/-! ## 2. Good disks -/

/-- **a good disk of the level `n`** of the map `g` on `U` with the letters `l`: a restriction `X → Y` of modulus `≥ ν`; the little sets of the deeper levels meet `Y` only inside the little set of `0`, those of the level itself too if the level is primitive -/
structure Gd (g : ℂ → ℂ) (U : Set ℂ) (l : ℕ → (𝕋).P) (n : ℕ) (ν : ℝ) (X Y : Set ℂ) : Prop where
  jql : JQL g^[lp l n] X Y
  mod : ModGe X Y ν
  orb : ∀ w ∈ X, ∀ i < lp l n, g^[i] w ∈ U
  zero : 0 ∈ Kf g^[lp l n] X
  conn : IsConnected (Kf g^[lp l n] X)
  sub : Y ⊆ U
  off : ∀ K m z, n < K → z ∈ Y → z ∈ g^[m] '' Kg g U (lp l K) → z ∈ Kf g^[lp l n] X
  own : ¬ (𝕋).satellite (l n) → ∀ m z, z ∈ Y → z ∈ g^[m] '' Kg g U (lp l n) → z ∈ Kf g^[lp l n] X

lemma Gd.eq {l : ℕ → (𝕋).P} {n : ℕ} {ν : ℝ} (D : Gd g U l n ν X Y) (hQ : QL g U V) (hc : Cls x g U) : Kg g U (lp l n) = Kf g^[lp l n] X :=
  kg_eq hQ hc (Ar.lp_pos l n) D.jql.ql D.orb D.zero D.conn

end MLC.Bw
