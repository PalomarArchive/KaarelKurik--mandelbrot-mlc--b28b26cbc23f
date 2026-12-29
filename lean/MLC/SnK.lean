module

public import MLC.SnJ
public import MLC.SmE

@[expose] public section

/-! # Escaping maps, VIII: the levels in the parameter plane

`Nesc r ε τ j L`: the parameters `c` near `x` in `Idx` whose first `L` levels are near the levels of `x`, and whose critical point does not escape at the level `L`. These sets decrease with `L`, they are in the copy of depth `L + 1` (`Nesc.copy`), and contain the parameters of `Idx` in a copy of a fixed larger depth (`nesc_deep`). -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ} {r : ℕ} {ε B' δ' θ' τ : ℝ}

abbrev Tr.X : Tr b B δ θ → M := fun j => j.x
abbrev Tr.L : Tr b B δ θ → ℕ → (𝕋).P := fun j => j.l
abbrev Tr.Z : Tr b B δ θ → ℕ → Co := fun j => j.S
abbrev Tr.D : Tr b B δ θ → ℕ → M := fun j => j.d

def Nesc (r : ℕ) (ε τ : ℝ) (j : Tr b B δ θ) (L : ℕ) : Set ℂ :=
  {c | c ∈ On Tr.L Tr.Z r ε Tr.X τ j L ∧ 0 ∈ Kf (Ret (lp j.l L) c) (Stay (G (j.S L)) (src (j.S L)) r) ∧ ∃ w : M, (w : ℂ) = c ∧ w ∈ Idx}

section
variable (K : Ct b B δ θ r ε B' δ' θ' τ (Tr.X : Tr b B δ θ → M) Tr.L Tr.Z Tr.D)
include K

lemma Nesc.cls {j : Tr b B δ θ} {L : ℕ} {c : ℂ} (h : c ∈ Nesc r ε τ j L) : ∃ w : M, Cls w (Ret (lp j.l L) c) (Stay (G (j.S L)) (src (j.S L)) r) :=
  K.cn.exists_cls (j.tw.lv.box L) (j.tw.lv.cls L) (Om.nr h.1 le_rfl) (Om.nrm h.1 le_rfl) h.2.1

lemma nesc_succ (j : Tr b B δ θ) (L : ℕ) : Nesc r ε τ j (L + 1) ⊆ Nesc r ε τ j L := fun c h => by
  obtain ⟨w, hw⟩ := Nesc.cls K h
  have hA := (h.1.2 L (Nat.le_succ _)).1
  have hA' := (h.1.2 (L + 1) le_rfl).1
  have h1 : Rn b B δ θ r ε (j.l (L + 1)) (j.S L) (j.S (L + 1)) (j.d L) (j.d (L + 1)) (Ret (lp j.l L) c) (Ret (lp j.l (L + 1)) c) :=
    ⟨⟨_, j.tw.pr L⟩, Om.nr h.1 (Nat.le_succ _), Om.nr h.1 le_rfl, Om.nrm h.1 (Nat.le_succ _), Om.nrm h.1 le_rfl, fun z _ => congrFun (ret_ren hA hA').2 z⟩
  exact ⟨om_mono (Nat.le_succ _) h.1, (h1.dyn K.hθ K.cn hw).1, h.2.2⟩

lemma nesc_anti (j : Tr b B δ θ) {L L' : ℕ} (h : L ≤ L') : Nesc r ε τ j L' ⊆ Nesc r ε τ j L := by
  induction L', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact (nesc_succ K j n).trans ih

lemma nesc_copy {j : Tr b B δ θ} {L : ℕ} {c : ℂ} (h : c ∈ Nesc r ε τ j L) : ∃ w : M, c = ((𝕋).comp ((𝕋).pre j.l (L + 1)) w : M) := by
  obtain ⟨w, hw⟩ := Nesc.cls K h
  exact ⟨w, om_param K L h.1 hw⟩

lemma nesc_self (j : Tr b B δ θ) (L : ℕ) : (j.x : ℂ) ∈ Nesc r ε τ j L := by
  have h1 := om_self (n := L) (r := r) j.tw K.cn.pos K.hτ
  refine ⟨h1, ?_, j.x, rfl, .inl (itin_frontier j.tw.it)⟩
  have hq := ql_G K.hθ (j.tw.lv.box L)
  have e1 : EqOn (G (j.S L)) (Ret (lp j.l L) j.x) (src (j.S L)) := j.tw.lv.eq L
  have e2 : EqOn (G (j.S L)) (Ret (lp j.l L) j.x) (Stay (G (j.S L)) (src (j.S L)) r) := fun z hz => e1 (hz 0 (Nat.zero_le _))
  rw [← Kf_congr e2, kf_stay_eq]
  exact (j.tw.lv.cls L).1

end

section
variable {u : ℕ → Tr b B δ θ} {n : ℕ → ℕ} {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ} {κ : ℝ} {ψ : ℕ → ℂ → ℂ}
  (W : Wi b B δ θ r ε B' δ' θ' τ Tr.X Tr.L Tr.Z Tr.D u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃)
include W

/-- escape in the slice and at the level is the same -/
lemma Wi.kf0 : ∀ᶠ k in atTop, ∀ c ∈ On Tr.L Tr.Z r ε Tr.X τ (u k) (n k), Kf (fn (hR (lp (u k).l (n k)) U c)) (cs (fn (hR (lp (u k).l (n k)) U c)) U Q) = Kf (Ret (lp (u k).l (n k)) c) (Stay (G ((u k).S (n k))) (src ((u k).S (n k))) r) := by
  filter_upwards [W.near', W.sub, W.hte] with k k1 k2 k3 c hc
  exact kf_slice (fun z hz => W.fnR (hc.2 _ le_rfl).1 hz) W.tq (Graph.good' W.gr (k1 c hc)) k2 ((W.dp _ ((W.K.tw _).lv.box _) _ ((W.K.tw _).lv.cls _) _ (Om.nr hc le_rfl) (Om.nrm hc le_rfl)).trans k3) W.qu

/-- **deep copies are in the coordinate disks**, and their points in `Idx` do not escape -/
theorem Wi.deep (hψ : ∀ᶠ k in atTop, Crd Tr.X Tr.L Tr.Z Tr.D u n r ε τ Λ κ (ψ k) k) {η : ℝ} (hη : 0 < η) (hηκ : η < κ) : ∃ m, ∀ᶠ k in atTop, ∀ y ∈ Idx, ∃ t ∈ closedBall (0 : ℂ) η, ψ k t = ((𝕋).comp ((𝕋).pre (u k).l (n k + 1 + m)) y : M) ∧ ψ k t ∈ Nesc r ε τ (u k) (n k) := by
  obtain ⟨V, hV, h3⟩ := W.pts hη hηκ hψ
  obtain ⟨η', hη', hVs⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨N, hN⟩ := copy_small b (half_pos hη')
  refine ⟨N, ?_⟩
  filter_upwards [h3, W.hd.eventually (ball_mem_nhds _ (half_pos hη')), W.zero, hψ] with k k1 k2 k3 k4 y hy
  set j := u k with hj
  set v := (𝕋).pre (fun i => j.l (n k + 1 + i)) N with hv
  have hvb : ∀ i ∈ v, (𝕋).period i ≤ b := fun i hi => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi; exact j.tw.bd _
  have hdv : j.d (n k) ∈ (𝕋).copy v := by
    have := j.tw.lv.itin (n k) N
    refine (iff_of_eq ?_).1 this
    rw [hv]; congr 3; funext i; congr 1; omega
  have hvV : (𝕋).comp v y ∈ V := hVs (by
    have h4 := hN v hvb (by rw [hv, TuningData.pre_length]) _ ⟨y, rfl⟩ _ hdv
    rw [mem_ball]
    linarith [dist_triangle ((𝕋).comp v y) (j.d (n k)) y₀, mem_ball.1 k2])
  have hvI := idx_comp v hy
  obtain ⟨hG, t, t1, t2, t3⟩ := k1 _ hvV hvI
  have htO := k4.2.2.1 (closedBall_subset_ball hηκ t1)
  have e : (𝕋).pre j.l (n k + 1 + N) = (𝕋).pre j.l (n k + 1) ++ v := (𝕋).pre_add _ _ _
  refine ⟨t, t1, by rw [e, (𝕋).comp_append]; exact t3, htO, ((k3 _ htO _ hG).1 t2).1, ⟨_, t3.symm, idx_comp _ hvI⟩⟩

/-- the points of the closure of `Nesc` in the coordinate disks do not escape -/
theorem Wi.esc (hψ : ∀ᶠ k in atTop, Crd Tr.X Tr.L Tr.Z Tr.D u n r ε τ Λ κ (ψ k) k) {ε₀ : ℝ} (hε : ε ≤ ε₀) : ∀ᶠ k in atTop, ∀ t ∈ ball (0 : ℂ) κ, ψ k t ∈ closure (Nesc r ε₀ τ (u k) (n k)) →
    0 ∈ Kf (fn (hR (lp (u k).l (n k)) U (ψ k t))) (cs (fn (hR (lp (u k).l (n k)) U (ψ k t))) U Q) := by
  filter_upwards [hψ, W.kf0, W.near'] with k k1 k2 k3 t ht hc
  have ho : IsOpen (ψ k '' ball 0 κ) := Pt.inj_open k1.1 k1.2.1 isOpen_ball
  have hc' : ψ k t ∈ closure (Nesc r ε₀ τ (u k) (n k) ∩ ψ k '' ball 0 κ) := by
    rw [mem_closure_iff_nhds] at hc ⊢
    intro N hN
    obtain ⟨c, c1, c2⟩ := hc _ (inter_mem hN (ho.mem_nhds (mem_image_of_mem _ ht)))
    exact ⟨c, c1.1, c2, c1.2⟩
  obtain ⟨c, h1, h2⟩ := mem_closure_iff_seq_limit.1 hc'
  have hcO : ∀ i, c i ∈ On Tr.L Tr.Z r ε Tr.X τ (u k) (n k) := fun i => by obtain ⟨s, hs, e⟩ := (h1 i).2; rw [← e]; exact k1.2.2.1 hs
  have htO := k1.2.2.1 ht
  refine Good.zero_lim W.uo W.qu W.tc W.tq (Graph.good' W.gr (k3 _ htO)) (fun i => Graph.good' W.gr (k3 _ (hcO i))) (((hR_diff _ U (htO.2 _ le_rfl).1).continuousAt.tendsto).comp h2) fun i => ?_
  show 0 ∈ Kf (fn (hR (lp (u k).l (n k)) U (c i))) (cs (fn (hR (lp (u k).l (n k)) U (c i))) U Q)
  rw [k2 _ (hcO i)]
  exact (h1 i).1.2.1

end

end MLC.Ar
