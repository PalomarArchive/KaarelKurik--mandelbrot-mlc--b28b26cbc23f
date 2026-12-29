module

public import MLC.ArJ
public import MLC.ArC
public import MLC.TnAD
public import MLC.LtA

@[expose] public section

/-! # Area of the boundary of `M`, XI: near a copy, renormalizations of its period come from the copy

* `rep_stay`: an orbit that stays near a repelling fixed point is the continued fixed point;
* `ren_near`: near a parameter `c₀` of a copy of period `n`, other than the root, `f_c` is simply renormalizable of period `n` as soon as `f_c^n` has a quadratic-like restriction with connected filled set near the one of `c₀`;
* `pt_near`: **such a `c` is a point of the copy** (every word, primitive or satellite). -/

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.StarRot MLC.Tn MLC.WakeD MLC.MilS MLC.DynR MLC.ParamFacts
open MLC.Tun (Po Co Kn Tuned q4)
open MLC.Pseudo (Lands)

variable {n : ℕ} {t t' : ℝ} {r c₀ b : ℂ}

/-- **an orbit that stays near a repelling fixed point is the continued fixed point** -/
theorem rep_stay (hd : 1 < ‖deriv (f c₀)^[n] b‖) : ∃ ρ > 0, ∀ c ∈ ball c₀ ρ, ∀ z v : ℂ, v ∈ ball b ρ → (f c)^[n] v = v → (∀ k, ((f c)^[n])^[k] z ∈ ball b ρ) → z = v := by
  obtain ⟨κ, h1, h2⟩ := exists_between hd
  obtain ⟨ρ, hρ, h⟩ := lower (F := fun x : ℂ × ℂ => (f x.1)^[n] x.2) (c₀ := c₀) (w := b) (iter_an n (c₀, b)) (iter_hd n c₀ b) h2
  refine ⟨ρ, hρ, fun c hc z v hv hfix hz => ?_⟩
  have h3 : ∀ k, κ ^ k * ‖z - v‖ ≤ ‖((f c)^[n])^[k] z - v‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h c hc _ (hz k) v hv
      simp only [hfix] at this
      rw [Function.iterate_succ_apply']
      calc κ ^ (k + 1) * ‖z - v‖ = κ * (κ ^ k * ‖z - v‖) := by ring
        _ ≤ κ * ‖((f c)^[n])^[k] z - v‖ := by gcongr
        _ ≤ _ := this
  by_contra hne
  have h4 : 0 < ‖z - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * ρ / ‖z - v‖) h1
  rw [div_lt_iff₀ h4] at hk
  have h5 := hz k
  rw [mem_ball_iff_norm] at h5 hv
  have h6 := norm_sub_le (((f c)^[n])^[k] z - b) (v - b)
  rw [sub_sub_sub_cancel_right] at h6
  linarith [h3 k]

/-- points of two images of a compact set are near the common points of the images, also for nearby parameters -/
lemma meet_near {K B : Set ℂ} (hK : IsCompact K) (hB : IsOpen B) {i k : ℕ} (h : ∀ z ∈ (f c₀)^[i] '' K ∩ (f c₀)^[k] '' K, z ∈ B) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ᶠ c in 𝓝 c₀, ∀ z ∈ (f c)^[i] '' O ∩ (f c)^[k] '' O, z ∈ B := by
  set S : Set (ℂ × ℂ × ℂ) := {x | (f x.1)^[i] x.2.1 ≠ (f x.1)^[k] x.2.2} ∪ {x | (f x.1)^[i] x.2.1 ∈ B} with hS
  have c1 : Continuous fun x : ℂ × ℂ × ℂ => (f x.1)^[i] x.2.1 := (joint i).comp (by fun_prop : Continuous fun x : ℂ × ℂ × ℂ => (x.1, x.2.1))
  have c2 : Continuous fun x : ℂ × ℂ × ℂ => (f x.1)^[k] x.2.2 := (joint k).comp (by fun_prop : Continuous fun x : ℂ × ℂ × ℂ => (x.1, x.2.2))
  have hSo : IsOpen S := (isOpen_ne_fun c1 c2).union (hB.preimage c1)
  have hsub : ({c₀} : Set ℂ) ×ˢ (K ×ˢ K) ⊆ S := by
    rintro ⟨c, u, w⟩ ⟨rfl, hu, hw⟩
    by_cases e : (f c)^[i] u = (f c)^[k] w
    · exact .inr (h _ ⟨⟨u, hu, rfl⟩, ⟨w, hw, e.symm⟩⟩)
    · exact .inl e
  obtain ⟨P, W, hP, hW, hcP, hKW, hPW⟩ := generalized_tube_lemma isCompact_singleton (hK.prod hK) hSo hsub
  obtain ⟨O₁, O₂, h1, h2, h3, h4, h5⟩ := generalized_tube_lemma hK hK hW hKW
  refine ⟨O₁ ∩ O₂, h1.inter h2, subset_inter h3 h4, ?_⟩
  filter_upwards [hP.mem_nhds (hcP rfl)] with c hc
  rintro z ⟨⟨u, hu, rfl⟩, ⟨w, hw, e⟩⟩
  rcases hPW (show (c, u, w) ∈ P ×ˢ W from ⟨hc, h5 ⟨hu.1, hw.2⟩⟩) with h6 | h6
  · exact absurd e.symm h6
  · exact h6

/-- **Near a parameter of a copy of period `n`, a restriction of `f_c^n` with connected filled set near the old one is a simple renormalization.** -/
theorem ren_near (P : Po n t t' r) (hc : c₀ ∈ Co n t t' r) (hr : c₀ ≠ r) {O₀ : Set ℂ} (hO₀ : IsOpen O₀) (hKO₀ : Kn c₀ n ⊆ O₀) :
    ∃ O, IsOpen O ∧ Kn c₀ n ⊆ O ∧ ∀ᶠ c in 𝓝 c₀, ∀ U V, QL (f c)^[n] U V → (0 : ℂ) ∈ Kf (f c)^[n] U → IsConnected (Kf (f c)^[n] U) → O₀ ⊆ U → Kf (f c)^[n] U ⊆ O → Renorm c n := by
  have hn := npos P
  have hM : c₀ ∈ M := hc.1
  have H := hyps
  have X := H.dyn hM
  obtain ⟨m, hm⟩ := P.per
  obtain ⟨y, hy, -⟩ := H.rays.land_per c₀ hM t n hn ⟨m, hm⟩
  have hy : Lands Btt.Rb c₀ t y := hy
  obtain ⟨U₀, V₀, hQ, h0, hK, hKn, b1, b2, b3, b4, hD, hB⟩ := resOff_beta P hc hr hy rfl
  set β := (f c₀)^[n - 1] y with hβ
  set K := Kf (f c₀)^[n] U₀ with hKdef
  rw [hKn] at hKO₀ ⊢
  have hKc : IsCompact K := hQ.isCompact_Kf
  have hmeet : ∀ i k, i < k → k < n → ∀ z ∈ (f c₀)^[i] '' K ∩ (f c₀)^[k] '' K, z = (f c₀)^[i] β ∧ z = (f c₀)^[k] β := fun i k hik hk z hz => by
    by_cases hs : SameOrb t t'
    · exact (hB hs).meet i k hik hk z hz
    · exact (disjoint_left.1 (hD hs i k hik hk) hz.1 hz.2).elim
  -- the continuation of `β`
  set θ := 2 ^ (n - 1) * t with hθ
  have hθm : 2 ^ n * θ = θ + ((2 ^ (n - 1) * m : ℤ) : ℝ) := by rw [hθ]; push_cast; linear_combination (2 : ℝ) ^ (n - 1) * hm
  have hl : Lands Btt.Rb c₀ θ β := X.ld_iter hy (n - 1)
  obtain ⟨v, va, v0, v1, -⟩ := stab_per itf.boe hn ⟨_, hθm⟩ (def_conn itf.boe (FinOrb.Gr_eq_zero hM) θ) ((lands_M itf.boe itf.eq hM).2 hl) b3
  -- the radius
  have hst : ∀ i, ∃ ρ > 0, ∀ c ∈ ball c₀ ρ, ∀ z v : ℂ, v ∈ ball ((f c₀)^[i] β) ρ → (f c)^[n] v = v → (∀ k, ((f c)^[n])^[k] z ∈ ball ((f c₀)^[i] β) ρ) → z = v := fun i =>
    rep_stay (by rw [mult_shift hn b2]; exact b3)
  choose ρ hρ hst using hst
  have hO : ∀ i k, ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ᶠ c in 𝓝 c₀, i < k → k < n → ∀ z ∈ (f c)^[i] '' O ∩ (f c)^[k] '' O, z ∈ ball ((f c₀)^[i] β) (ρ i) ∩ ball ((f c₀)^[k] β) (ρ k) := fun i k => by
    by_cases h : i < k ∧ k < n
    · obtain ⟨O, o1, o2, o3⟩ := meet_near (c₀ := c₀) (i := i) (k := k) (B := ball ((f c₀)^[i] β) (ρ i) ∩ ball ((f c₀)^[k] β) (ρ k)) hKc (isOpen_ball.inter isOpen_ball) fun z hz => by
        obtain ⟨e1, e2⟩ := hmeet i k h.1 h.2 z hz
        exact ⟨by rw [e1]; exact mem_ball_self (hρ i), by rw [e2]; exact mem_ball_self (hρ k)⟩
      exact ⟨O, o1, o2, o3.mono fun c hc _ _ => hc⟩
    · exact ⟨univ, isOpen_univ, subset_univ _, Eventually.of_forall fun c a b => absurd ⟨a, b⟩ h⟩
  choose O o1 o2 o3 using hO
  have hvi : ∀ i, ∀ᶠ c in 𝓝 c₀, (f c)^[i] (v c) ∈ ball ((f c₀)^[i] β) (ρ i) := fun i => by
    have h1 : ContinuousAt (fun c => (f c)^[i] (v c)) c₀ := (joint i).continuousAt.comp (f := fun c => (c, v c)) (continuousAt_id.prodMk va.continuousAt)
    exact h1.preimage_mem_nhds (by simp only [v0]; exact ball_mem_nhds _ (hρ i))
  refine ⟨⋂ i ∈ Finset.range n, ⋂ k ∈ Finset.range n, O i k, isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun k _ => o1 i k, subset_iInter₂ fun i _ => subset_iInter₂ fun k _ => o2 i k, ?_⟩
  have hfin : ∀ᶠ c in 𝓝 c₀, ∀ i ∈ Finset.range n, (f c)^[i] (v c) ∈ ball ((f c₀)^[i] β) (ρ i) ∧ c ∈ ball c₀ (ρ i) ∧
      ∀ k ∈ Finset.range n, i < k → k < n → ∀ z ∈ (f c)^[i] '' O i k ∩ (f c)^[k] '' O i k, z ∈ ball ((f c₀)^[i] β) (ρ i) ∩ ball ((f c₀)^[k] β) (ρ k) :=
    (Finset.eventually_all _).2 fun i _ => (hvi i).and ((show ∀ᶠ c in 𝓝 c₀, c ∈ ball c₀ (ρ i) from ball_mem_nhds _ (hρ i)).and ((Finset.eventually_all _).2 fun k _ => o3 i k))
  filter_upwards [hfin, v1, va.continuousAt.preimage_mem_nhds (by rw [v0]; exact hO₀.mem_nhds (hKO₀ b1))] with c h1 h2 h3 U V hq h0' hK' hU hKO
  have hT := topQL hq
  have hcM := mem_M_of hn hT h0'
  have hvK : v c ∈ Kf (f c)^[n] U := QE.fix_mem (hU h3) h2.2.1
  obtain ⟨b, hb, hfb, hbc, hbu⟩ := H.one_point Str.strExists hn hT hK'
  have hvb : v c = b := hbu θ ⟨_, hθm⟩ (v c) hvK ((lands_M itf.boe itf.eq hcM).1 h2.2.2.2)
  subst hvb
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hT
  refine ⟨P.two_le, U, V, v c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hK', hb, hfb, hbc, fun i k hik hk z hz => ?_⟩
  have hi : i ∈ Finset.range n := Finset.mem_range.2 (hik.trans hk)
  have hk' : k ∈ Finset.range n := Finset.mem_range.2 hk
  have hz : z ∈ (f c)^[i] '' Kf (f c)^[n] U ∩ (f c)^[k] '' Kf (f c)^[n] U := hz
  have hKO' : Kf (f c)^[n] U ⊆ O i k := fun w hw => mem_iInter₂.1 (mem_iInter₂.1 (hKO hw) i hi) k hk'
  have hinv : ∀ j, ∀ w ∈ (f c)^[j] '' Kf (f c)^[n] U, ∀ l, ((f c)^[n])^[l] w ∈ (f c)^[j] '' Kf (f c)^[n] U := fun j w hw l => by
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨_, Lg.kf_iter hu l, by rw [← Function.iterate_mul, comm_iter]⟩
  have hall : ∀ l, ((f c)^[n])^[l] z ∈ ball ((f c₀)^[i] β) (ρ i) ∩ ball ((f c₀)^[k] β) (ρ k) := fun l =>
    (h1 i hi).2.2 k hk' hik hk _ ⟨image_mono hKO' (hinv i z hz.1 l), image_mono hKO' (hinv k z hz.2 l)⟩
  have hfx : ∀ j, (f c)^[n] ((f c)^[j] (v c)) = (f c)^[j] (v c) := fun j => by rw [comm_iter, hfb]
  exact ⟨hst i c (h1 i hi).2.1 z _ (h1 i hi).1 (hfx i) fun l => (hall l).1, hst k c (h1 k hk').2.1 z _ (h1 k hk').1 (hfx k) fun l => (hall l).2⟩

local notation "𝕋" => TT Tn.dht

/-- **Near a point of a copy, a renormalization of its period, near the old one, belongs to the copy.** -/
theorem pt_near (w : List (𝕋).P) (i : (𝕋).P) {y₀ : M} (hy : y₀ ≠ q4) {O₀ : Set ℂ} (hO₀ : IsOpen O₀) (hKO₀ : Kn (pt 𝕋 w i y₀) (per 𝕋 w i) ⊆ O₀) :
    ∃ O, IsOpen O ∧ Kn (pt 𝕋 w i y₀) (per 𝕋 w i) ⊆ O ∧ ∀ᶠ c in 𝓝 (pt 𝕋 w i y₀), ∀ U V, QL (f c)^[per 𝕋 w i] U V → O₀ ⊆ U → Kf (f c)^[per 𝕋 w i] U ⊆ O → ∀ x : M, Cls x (f c)^[per 𝕋 w i] U → c = pt 𝕋 w i x := by
  obtain ⟨s, s', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht w i
  have hin : ∀ x, pt 𝕋 w i x ∈ Co (per 𝕋 w i) s s' ((𝕋).root (w ++ [i])) := fun x => by rw [per, ← T.img]; exact ⟨_, ⟨x, rfl⟩, rfl⟩
  have hne : ∀ x, x ≠ q4 → pt 𝕋 w i x ≠ (𝕋).root (w ++ [i]) := fun x hx h => hx (T.inj (Subtype.ext (by rw [T.root]; exact h)))
  have hF := Bd.fin_of (sizeF Tn.dht)
  obtain ⟨O, o1, o2, o3⟩ := ren_near P (hin y₀) (hne y₀ hy) hO₀ hKO₀
  refine ⟨O, o1, o2, ?_⟩
  filter_upwards [o3, Ly.near_word hF w i y₀, isOpen_ne.mem_nhds (hne y₀ hy)] with c h1 h2 h3 U V hq hU hK x hx
  obtain ⟨u, y, hu, hp, hc⟩ := Lit.ren_copy Hyp.out.ren (h1 U V hq hx.1 hx.2.1 hU hK)
  rcases List.eq_nil_or_concat u with rfl | ⟨w', i', rfl⟩
  · exact absurd rfl hu
  rw [List.concat_eq_append] at hp hc
  have hcy : c = pt 𝕋 w i y := h2 w' i' y hp hc.symm
  have hyq : y ≠ q4 := by
    rintro rfl
    exact h3 (hcy.trans (T.root))
  obtain ⟨U', V', hq', hc'⟩ := T.cls y (.inl hyq)
  rw [show (((𝕋).comp (w ++ [i]) y : M) : ℂ) = c from hcy.symm] at hq' hc'
  have hKK : Kf (f c)^[per 𝕋 w i] U = Kf (f c)^[per 𝕋 w i] U' := McL.mcM71 _ c U V U' V' (npos P) hq hq' hx.1 hx.2.1 hc'.1
  have hx' : Cls x (f c)^[per 𝕋 w i] U' := by rw [Cls] at hx ⊢; rwa [← hKK]
  rw [Ly.cls_inj hq' hx' hc']; exact hcy

end MLC.Ar
