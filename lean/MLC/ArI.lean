module

public import MLC.ArF
public import MLC.ArG

@[expose] public section

/-! # Area of the boundary of `M`, IX: invariant properties along a family of conjugates

`Φ` is an invariant property of curves (`Inv`), for example that a set of parameters is null.
* `has_step`: if the normalized conjugates `Gm y (Es n)` converge to `Gm y E`, then for large `n` the property holds at `Gm y (Es n)` if and only if it holds at `Gm y E`: all of them are in one slice;
* `has_congr`: the property depends only on the germ of the map at its filled Julia set. -/

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Ly MLC.Lg MLC.TnE

variable {Φ : (ℂ → M → Prop) → Prop} {y : M} {N A V₁ : Set ℂ} {E : ℂ ≃ₜ ℂ} {Es : ℕ → ℂ ≃ₜ ℂ}

lemma kf_f (hA : QL (f y) A V₁) (hK : FJ y ⊆ A) : Kf (f y) A = FJ y := by
  have h1 : Gm (y : ℂ) (Homeomorph.refl ℂ) = f y := rfl
  have := kf_gm (y' := (y : ℂ)) (E := Homeomorph.refl ℂ) (S := A) (hA.2.1.isBounded.subset subset_closure) (by simpa using hK)
  rw [h1] at this; simpa using this

/-- **invariant properties at the limit and along the sequence** -/
theorem has_step (I : Inv y Φ) (hy : (y : ℂ) ∈ frontier M) (hc : ∀ n, Cj y N (Es n) ∧ Nrm (Gm y (Es n))) (hE : Cj y N E) (hn : Nrm (Gm y E)) (hN : IsOpen N) (hA : QL (f y) A V₁) (hAN : closure A ⊆ N) (hK : FJ y ⊆ A)
    (j1 : ∀ z, Jt (fun n => Es n) E z) (j2 : ∀ z, Jt (fun n => (Es n).symm) E.symm z) : ∀ᶠ n in atTop, (Has Φ y (Gm y (Es n)) (Es n '' A) ↔ Has Φ y (Gm y E) (E '' A)) := by
  have hyM : (y : ℂ) ∈ M := y.2
  have hg := hE.ql hA hAN
  have hcl := hE.cls hyM hA hAN hK
  have hKg := hE.kf hA hAN hK
  have hAo := hA.isOpen
  have hKA := kf_f hA hK
  have hclE : ∀ B : Set ℂ, closure (E '' B) = E '' closure B := fun B => (E.image_closure B).symm
  obtain ⟨A₁, V₂, d1, d2, d3⟩ := hA.deep (by rw [hKA]; exact hyM) hAo (by rw [hKA]; exact hK)
  have hA₁ : A₁ ⊆ A := fun z hz => (d2 (subset_closure hz)).1
  obtain ⟨N₀, n1, n2, n3⟩ := graphs_all matingF uniqLine hy hg hn hcl
  obtain ⟨U, Q, h', ψ, φ, R, S', -, b1, -, b3⟩ := exists_slice hg hn hcl (N := N₀ ∩ E '' A₁) (n1.inter (E.isOpenMap _ d1.isOpen))
    (subset_inter n2 (by rw [hKg]; exact image_mono (hKA ▸ d3)))
  obtain ⟨T, e, ρ, r, Λ, t1, t2, G⟩ := n3 U Q h' (fun z hz => ⟨(b1 (subset_closure hz)).1.1, (b1 (subset_closure hz)).2⟩) (fun z hz => b3 z (subset_closure hz)) S'
  have hρ : 0 < ρ / 8 := by have := G.hρ; positivity
  have hAc : IsCompact (E '' closure A) := hA.2.1.image E.continuous
  have hin : ∀ z ∈ E '' closure A, E.symm z ∈ N := by rintro _ ⟨w, hw, rfl⟩; rw [E.symm_apply_apply]; exact hAN hw
  -- uniform convergence
  have hun : TendstoUniformlyOn (fun n => Gm y (Es n)) (Gm y E) atTop (E '' A) :=
    (jt_unif hAc (gm_cont E).continuousOn fun z _ => gm_jt (p := fun _ => (y : ℂ)) tendsto_const_nhds j1 j2 z).mono (image_mono subset_closure)
  have e1 : ∀ᶠ n in atTop, ∀ z ∈ E '' closure A, DifferentiableAt ℂ (Gm y (Es n)) z :=
    tube (P := fun n z => DifferentiableAt ℂ (Gm y (Es n)) z) hAc fun z hz => cj_ev (fun n => (hc n).1) hN j2 (hin z hz)
  have e2 : ∀ᶠ n in atTop, ∀ z ∈ E '' closure A₁, (Es n).symm z ∈ A := by
    refine tube (P := fun n z => (Es n).symm z ∈ A) (d1.2.1.image E.continuous) ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 : Tendsto (fun u : ℕ × ℂ => (Es u.1).symm u.2) (atTop ×ˢ 𝓝 (E w)) (𝓝 (E.symm (E w))) := j2 (E w)
    rw [E.symm_apply_apply] at h1
    exact h1.eventually (hAo.mem_nhds (d2 hw).1)
  have hm := mate_eq (G := fun n => Gm y (Es n)) hg (image_mono hA₁) Subset.rfl hun (e1.mono fun n h => ⟨fun z hz => (h z (image_mono subset_closure hz)).differentiableWithinAt, (hc n).2⟩) S'
    (E.isOpenMap _ hAo) (fun z hz => (b1 hz).1.2) (fun z hz => b3 z (subset_closure hz)) hρ
  have hsub : ball h' (ρ / 8) ⊆ ball h' ρ := ball_subset_ball (by linarith)
  have C₀ : Curve y (Gm y E) (E '' A) Q fun t => h' + t • e := by
    have hcU : cs (fn h') U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
    have he : EqOn (fn h') (Gm y E) (cs (fn h') U Q) := fun z hz => b3 z (subset_closure (hcU hz))
    refine line S' t1 t2 G (hsub (mem_ball_self hρ)) S'.cls b3 ?_
    rw [Kf_congr he]
    exact (McM.mcm511 _ _ _ _ _ hg (S'.ql.congr he) fun z hz => (b1 (subset_closure (hcU hz))).2).symm
  filter_upwards [hm, e2] with n ⟨m, m1, m2, m3⟩ a2
  obtain ⟨k1, k2⟩ := m3 _ _ ((hc n).1.ql hA hAN) (by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(Es n).symm (E w), a2 _ (mem_image_of_mem _ (subset_closure hw)), (Es n).apply_symm_apply _⟩)
  have hcn := (hc n).1.cls hyM hA hAN hK
  have C₁ : Curve y (Gm y (Es n)) (Es n '' A) Q fun t => m + t • e := line S' t1 t2 G (hsub m1) (k2 _ hcn) m2 k1.symm
  rw [C₁.has_iff I hy ((hc n).1.ql hA hAN) (hc n).2 hcn, C₀.has_iff I hy hg hn hcl]
  have i1 : m + (0 : ℂ) • e ∈ ball h' (ρ / 8) := by simpa using m1
  have i0 : h' + (0 : ℂ) • e ∈ ball h' (ρ / 8) := by simpa using hρ
  exact ⟨I.near G C₁ C₀ i1 i0, I.near G C₀ C₁ i0 i1⟩

/-- **an invariant property depends only on the germ** -/
theorem has_congr (I : Inv y Φ) {g g' : ℂ → ℂ} {V' V W' W N : Set ℂ} (hg : QL g V' V) (hn : Nrm g) (hc : Cls y g V') (hg' : QL g' W' W) (hN : IsOpen N) (hKN : Kf g V' ⊆ N) (he : EqOn g g' N) (hK : Kf g V' = Kf g' W') 
    (h : Has Φ y g V') : Has Φ y g' W' := by
  obtain ⟨U, Q, γ, C, h1⟩ := h
  obtain ⟨U', Q', h', ψ, φ, R, S', -, b1, -, b3⟩ := exists_slice hg hn hc (N := N ∩ ((U ∩ Q) ∩ W')) (hN.inter ((C.uo.inter C.Qo).inter hg'.isOpen))
    (subset_inter hKN (subset_inter C.kf_sub (by rw [hK]; exact Kf_subset)))
  have hs : U' ⊆ N ∩ ((U ∩ Q) ∩ W') ∩ V' := subset_closure.trans b1
  obtain ⟨γ', -, a1, a2, a3⟩ := C.res hg S' (fun z hz => (hs hz).1.2.1.1) (fun z hz => (hs hz).2) (fun z hz => (hs (S'.subQ (subset_closure hz))).1.2.1.2) b3
  exact ⟨U', Q', γ', { a2 with eq := fun z hz => (a2.eq z hz).trans (he (b1 hz).1.1), kf := hK ▸ a2.kf }, (I.iff a3).1 h1⟩

end MLC.Ar
