module

public import MLC.ArZA

@[expose] public section

/-! # Chains to a zero, and their lifts

* `Lw.extra`: every level map has a zero `p ≠ 0` in its filled set, outside the cycle of the next little set;
* `Cha g U J z r ζ`: chains from `z` to a zero of `g`, in `U`, off the critical orbit; `chains₀`: with `J` steps and radius `≥ 1 / (J + 1)`, uniformly;
* `lift_orb`, **`lift_chain`: the last disk of the chain is lifted by `g^n` to a disk near the start, with bounds on the derivative and the distance** (Koebe). -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {b N : ℕ} {B δ θ : ℝ}

/-! ## 1. The zero -/

lemma ql_roots {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) {w : ℂ} (hw : w ∈ V) : ∃ v v', v ∈ U ∧ v' ∈ U ∧ g v = w ∧ g v' = w ∧ (∀ z ∈ U, g z = w → z = v ∨ z = v') ∧ (v = v' → v = 0) := by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := h
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ ball (0 : ℂ) 1, φ u = w := by rwa [← h2.image] at hw
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u two_pos
  have ht : t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow] at hu
    rw [mem_ball_zero_iff]; exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hu
  have ht' : -t ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
  have hm : ∀ t ∈ ball (0 : ℂ) 1, ψ t ∈ U := fun t ht => by rw [← h1.image]; exact mem_image_of_mem ψ ht
  refine ⟨ψ t, ψ (-t), hm t ht, hm _ ht', h3 t ht, by rw [h3 _ ht', neg_sq], fun z hz hz' => ?_, fun e => ?_⟩
  · obtain ⟨s, hs, rfl⟩ : ∃ s ∈ ball (0 : ℂ) 1, ψ s = z := by rwa [← h1.image] at hz
    rw [h3 s hs] at hz'
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h2.inj (sq_mem_ball hs) (sq_mem_ball ht) hz') with e | e
    exacts [.inl (by rw [e]), .inr (by rw [e])]
  · have : t = -t := h1.inj ht ht' e
    rw [show t = 0 by linear_combination (1 / 2 : ℂ) * this]; exact h1.zero

theorem Lw.extra {s : ℕ → Co} {a : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P} (H : Lw b B δ θ N s a y ι) (hθ : θ < 1) (L : ℕ) :
    ∃ p ∈ Kf (G (s L)) (src (s L)), G (s L) p = 0 ∧ p ∉ Cyc s a L ∧ deriv (G (s L)) p ≠ 0 := by
  obtain ⟨O, D, h, o1, o2, C⟩ := H.cnj hθ L
  obtain ⟨t, t', ρ, v, T⟩ := H.lvm L
  have e1 := H.push hθ o1 o2 C 1
  have s1 : sca a L 1 = a L := by simp [sca]
  have h0 := (H.cls L).1
  have hQ := ql_G hθ (H.box L)
  have hg0 : G (s L) 0 ≠ 0 := fun h1 => by
    have h2 : h (G (s L) 0) = f (y L : ℂ) (h 0) := C.dyn _ (o2 h0)
    rw [h1, C.zero] at h2
    exact aper T 0 one_pos (by rw [iterate_zero_apply, iterate_one]; exact h2.symm)
  -- the cycle in the plane of the polynomial
  have hcy : ∀ w ∈ Cyc s a L, ∃ m, h w ∈ (f (y L : ℂ))^[m] '' Tun.Kn (y L) ((𝕋).lvlPeriod (fun k => ι (L + k)) (0 + 1)) := by
    rintro _ ⟨j, u, hu, rfl⟩
    refine ⟨j, ?_⟩
    rw [push_iter C.dyn j fun i _ => o2 (kf_iter (H.sub₁ hu) i), zero_add, e1]
    exact mem_image_of_mem _ (mem_image_of_mem h (by rw [mem_ofPred_eq, s1]; exact hu))
  -- a zero in the cycle
  obtain ⟨v₁, -, hv₁, -, hv₁0, -⟩ := ql_roots (ql_G hθ (H.box (L + 1))) ((ql_G hθ (H.box (L + 1))).subset ((H.cls (L + 1)).1 0))
  have hvK : v₁ ∈ Kf (G (s (L + 1))) (src (s (L + 1))) := fun n => by
    rcases n with _ | n
    · exact hv₁
    · rw [iterate_succ_apply, hv₁0]; exact (H.cls (L + 1)).1 n
  have hq := (𝕋).two_le_period (ι L)
  set u := (G (s L))^[(𝕋).period (ι L) - 1] (v₁ / a L) with hu
  have hva : v₁ / a L * a L = v₁ := div_mul_cancel₀ _ (H.ne L)
  have huC : u ∈ Cyc s a L := ⟨_, _, by rw [hva]; exact hvK, rfl⟩
  have hu0 : G (s L) u = 0 := by
    have h1 : (G (s L))^[(𝕋).period (ι L)] (v₁ / a L) = 0 := by
      have h2 := H.nest_orb L hvK 1
      rw [mul_one] at h2
      rw [h2]; exact (congrArg (· / a L) hv₁0).trans (zero_div _)
    rw [hu, ← iterate_succ_apply' (G (s L)), show ((𝕋).period (ι L) - 1).succ = (𝕋).period (ι L) by omega]; exact h1
  have hune : u ≠ 0 := fun e => hg0 (by have h1 := hu0; rw [e] at h1; exact h1)
  obtain ⟨p, hp, hp0, hpu⟩ : ∃ p ∈ src (s L), G (s L) p = 0 ∧ p ≠ u := by
    obtain ⟨w, w', b1, b2, b3, b4, b5, b6⟩ := ql_roots hQ (hQ.subset (h0 0))
    have huU := H.cyc_sub L huC 0
    by_cases hwu : w = u
    · exact ⟨w', b2, b4, fun e => hune (hwu ▸ b6 (hwu.trans e.symm))⟩
    · exact ⟨w, b1, b3, hwu⟩
  have hpK : p ∈ Kf (G (s L)) (src (s L)) := fun n => by
    rcases n with _ | n
    · exact hp
    · rw [iterate_succ_apply, hp0]; exact h0 n
  have hpn : p ≠ 0 := fun e => hg0 (by have h1 := hp0; rw [e] at h1; exact h1)
  refine ⟨p, hpK, hp0, fun hpC => ?_, G_crit (H.box L) hp hpn⟩
  have huK := H.cyc_sub L huC
  have c1 : f (y L : ℂ) (h u) = 0 := by rw [← C.dyn _ (o2 huK), hu0, C.zero]
  have c2 : f (y L : ℂ) (h p) = 0 := by rw [← C.dyn _ (o2 hpK), hp0, C.zero]
  have c3 : h p = -h u := by
    have h4 : h p ^ 2 = h u ^ 2 := add_right_cancel (show h p ^ 2 + (y L : ℂ) = h u ^ 2 + y L from c2.trans c1.symm)
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 h4).resolve_left fun e => hpu (C.inj (C.sub (o2 hpK)) (C.sub (o2 huK)) e)
  obtain ⟨m, hm⟩ := hcy u huC
  obtain ⟨m', hm'⟩ := hcy p hpC
  rw [c3] at hm'
  exact zero_out T 0 m m' hm c1 hm'

/-! ## 2. Uniform chains to a zero -/

/-- chains from `z` to a zero of `g` -/
structure Cha (g : ℂ → ℂ) (U : Set ℂ) (J : ℕ) (z : ℂ) (r : ℝ) (ζ : ℕ → ℂ) : Prop where
  low : 1 / ((J : ℝ) + 1) ≤ r
  start : ζ 0 = z
  zero : g (ζ J) = 0
  sub : ∀ i ≤ J, ball (ζ i) r ⊆ U
  avoid : ∀ i ≤ J, ∀ m, g^[m] 0 ∉ ball (ζ i) r
  step : ∀ i < J, ‖ζ (i + 1) - ζ i‖ ≤ r / 4

lemma Cha.pos {g : ℂ → ℂ} {U : Set ℂ} {J : ℕ} {z : ℂ} {r : ℝ} {ζ : ℕ → ℂ} (h : Cha g U J z r ζ) : 0 < r := lt_of_lt_of_le (by positivity) h.low

/-- the critical orbit is in the cycle -/
lemma Lw.crit_cyc {s : ℕ → Co} {a : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P} (H : Lw b B δ θ N s a y ι) (L m : ℕ) : ∃ j ≤ b, ∃ u, u * a L ∈ Kf (G (s (L + 1))) (src (s (L + 1))) ∧ (G (s L))^[m] 0 = (G (s L))^[j] u := by
  have h0 := (H.cls (L + 1)).1
  have h1 := H.nest_orb L h0 (m / (𝕋).period (ι L))
  have hq : 0 < (𝕋).period (ι L) := two_pos.trans_le ((𝕋).two_le_period _)
  rw [zero_div] at h1
  refine ⟨m % (𝕋).period (ι L), (Nat.mod_lt _ hq).le.trans (H.per L), _, ?_, by conv_lhs => rw [← Nat.mod_add_div m ((𝕋).period (ι L)), iterate_add_apply, h1]⟩
  rw [div_mul_cancel₀ _ (H.ne L)]; exact kf_iter h0 _

theorem chains₀ (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) (q n₂ : ℕ) : ∃ J : ℕ, ∀ (R : ℕ → ℂ → ℂ) (S : ℕ → Co) (d : ℕ → M) (i : ℕ → (𝕋).P), Lv b B δ θ R S d i → ∀ L : ℕ,
    ∀ z ∈ Stay (G (S L)) (src (S L)) (q + 3), z ∉ Stay (G (S L)) (src (S L)) n₂ → ∃ r ζ, Cha (G (S L)) (Stay (G (S L)) (src (S L)) q) J z r ζ := by
  obtain ⟨N, hN, hlim⟩ := lv_lim (B := B) b hδ hθ
  by_contra! hcon
  choose R S d i H L z hz hz' hne using hcon
  have H' := fun k => (H k).shift (L k)
  obtain ⟨φ, s, a, y, ι, hφ, W, hl⟩ := hlim _ _ _ _ H'
  have W' := fun k => hN _ _ _ _ (H k)
  obtain ⟨σ, z₀, -, -, hσ, m1, -, -⟩ := sub_seq (r := B) (m := 0) (fun k => z (φ k)) (fun k => z (φ k)) (fun k => 0) (fun k => src_bdd hθ ((H _).box _) (hz _ 0 (Nat.zero_le _))) (fun k => src_bdd hθ ((H _).box _) (hz _ 0 (Nat.zero_le _))) fun k => le_rfl
  set ψ : ℕ → ℕ := fun k => φ (σ k)
  have hσt := hσ.tendsto_atTop
  have hψt : Tendsto ψ atTop atTop := hφ.tendsto_atTop.comp hσt
  have l0 : ∀ m, Tendsto (fun k => S (ψ k) (L (ψ k) + m)) atTop (𝓝 (s m)) := fun m => (hl m).1.comp hσt
  have a0 : Tendsto (fun k => ar ((𝕋).period (i (ψ k) (L (ψ k)))) (R (ψ k) (L (ψ k)))) atTop (𝓝 (a 0)) := (hl 0).2.2.2.comp hσt
  have hbox : ∀ m k, S (ψ k) (L (ψ k) + m) ∈ Box B δ θ := fun m k => (H _).box _
  have hz₀ : z₀ ∈ Stay (G (s 0)) (src (s 0)) (q + 2) := orb_bwd hδ hθ (hbox 0) (W.box 0) (l0 0) m1 (q + 2) (.of_forall fun k j hj => hz _ j hj)
  have hzK : z₀ ∉ Kf (G (s 0)) (src (s 0)) := fun h => by
    obtain ⟨k, hk⟩ := (orb_ev hδ (hbox 0) (W.box 0) (l0 0) m1 n₂ fun j _ => h j).exists
    exact hz' _ hk
  have h00 := (W.cls 0).1
  obtain ⟨p, hpK, hp0, hpC, hpd⟩ := W.extra hθ 0
  set E := Stay (G (s 0)) (src (s 0)) (q + 1)
  have hE := stay_dom (ql_G hθ (W.box 0)) h00 (q + 1)
  have hcy := W.cyc_full hθ 0
  obtain ⟨ζ, r, J, hr, hJ, z0, zJ, hb, hs⟩ := chn_ex (hE.1.sdiff hcy.1.isClosed) (W.cyc_conn hθ 0 (q + 1)) (a := z₀) (p := p)
    ⟨fun j hj => hz₀ j (by omega), fun h => hzK (W.cyc_sub 0 h)⟩ ⟨kf_stay _ hpK, hpC⟩
  have hr32 : 0 < r / 32 := by positivity
  -- zeros of the finite stages
  have hzero : ∀ᶠ k in atTop, ∃ p', ‖p' - p‖ ≤ r / 32 ∧ G (S (ψ k) (L (ψ k))) p' = 0 := by
    have hsrc := W.isOpen_src 0
    obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (hsrc.mem_nhds (hpK 0))
    have hcp := box_cpt hδ (hbox 0) (W.box 0) (l0 0) (closedBall p ρ) hρs (isCompact_closedBall _ _)
    obtain ⟨η, hη, h1⟩ := MLC.Quad.NT.hurwitz (F := atTop) (V := ball p ρ) isOpen_ball (h := fun k => G (S (ψ k) (L (ψ k)))) (g := G (s 0))
      (hcp.1.mono fun k hk => (G_diff ((H _).box _)).mono (ball_subset_closedBall.trans hk)) (hcp.2.mono ball_subset_closedBall).tendstoLocallyUniformlyOn (mem_ball_self hρ) hpd hr32
    filter_upwards [h1] with k hk
    obtain ⟨p', hp', e⟩ := hk (by rw [hp0]; exact mem_ball_self hη : (0 : ℂ) ∈ _)
    exact ⟨p', by rw [← dist_eq_norm]; exact hp'.1, e⟩
  -- the disks stay, and avoid the cycle
  set C : Set ℂ := ⋃ i ∈ Finset.range (J + 1), closedBall (ζ i) r with hC
  have hCc : IsCompact C := (Finset.range (J + 1)).isCompact_biUnion fun i _ => isCompact_closedBall _ _
  have hCE : C ⊆ E \ Cyc s a 0 := iUnion₂_subset fun i hi => hb i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hev : ∀ᶠ k in atTop, ∀ w ∈ C, w ∈ Stay (G (S (ψ k) (L (ψ k)))) (src (S (ψ k) (L (ψ k)))) q ∧ ∀ m, (G (S (ψ k) (L (ψ k))))^[m] 0 ≠ w := by
    by_contra hcon
    obtain ⟨τ, hτ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    push Not at h1
    choose w hw hwQ using h1
    obtain ⟨w₀, hw₀, τ', hτ', hwl⟩ := hCc.tendsto_subseq hw
    have hττ : Tendsto (fun k => τ (τ' k)) atTop atTop := hτ.tendsto_atTop.comp hτ'.tendsto_atTop
    have h2 := orb_ev hδ (fun k => hbox 0 (τ (τ' k))) (W.box 0) ((l0 0).comp hττ) hwl q fun j hj => (hCE hw₀).1 j (by omega)
    obtain ⟨n, hn⟩ := eventually_atTop.1 h2
    choose m hm using fun k => hwQ (τ' (k + n)) (hn (k + n) (Nat.le_add_left _ _))
    choose j hj u hu hwu using fun k => (W' (ψ (τ (τ' (k + n))))).crit_cyc (L (ψ (τ (τ' (k + n))))) (m k)
    have hu0 := fun k => (W' (ψ (τ (τ' (k + n))))).sub₁ (hu k)
    obtain ⟨χ, u₀, -, j₀, hχ, q1, -, q3⟩ := sub_seq (r := B) (m := b) u u j (fun k => src_bdd hθ ((H _).box _) (hu0 k 0)) (fun k => src_bdd hθ ((H _).box _) (hu0 k 0)) hj
    have hχt : Tendsto (fun k => χ k + n) atTop atTop := (tendsto_add_atTop_nat n).comp hχ.tendsto_atTop
    have ht : Tendsto (fun k => τ (τ' (χ k + n))) atTop atTop := hττ.comp hχt
    have r1 : u₀ * a 0 ∈ Kf (G (s 1)) (src (s 1)) := kf_lim hδ hθ (fun k => hbox 1 _) (W.box 1) ((l0 1).comp ht) (q1.mul (a0.comp ht)) (.of_forall fun k => hu _)
    have r2 := orb_fwd hδ (fun k => hbox 0 _) (W.box 0) ((l0 0).comp ht) q1 (W.sub₁ r1) j₀
    refine (hCE hw₀).2 ⟨j₀, u₀, r1, tendsto_nhds_unique (hwl.comp hχt) (r2.congr' ?_)⟩
    filter_upwards [q3] with k hk
    rw [← hk]; exact (hwu _).symm.trans (hm _)
  -- the chain at a finite stage
  have hsm : ∀ᶠ k in atTop, 1 / ((ψ k : ℝ) + 1) < r / 2 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψt).eventually_lt_const (by positivity)
  obtain ⟨k, k1, k2, ⟨p', k3, k3'⟩, k4, k5⟩ := (hev.and ((Metric.tendsto_nhds.1 m1 _ hr32).and (hzero.and ((hψt.eventually_ge_atTop J).and hsm)))).exists
  set ζ' : ℕ → ℂ := fun i => if i = 0 then z (ψ k) else if J ≤ i then p' else ζ i with hζ
  have hJ0 : J ≠ 0 := by omega
  have hd : ∀ i ≤ J, ‖ζ' i - ζ i‖ ≤ r / 32 := fun i hi => by
    simp only [hζ]
    split_ifs with h1 h2
    · rw [h1, z0, ← dist_eq_norm]; exact k2.le
    · rw [hi.antisymm h2, zJ]; exact k3
    · rw [sub_self, norm_zero]; positivity
  have hbig : ∀ i, J ≤ i → ζ' i = p' := fun i hi => by simp only [hζ]; rw [ite_eq_right (by omega), ite_eq_left hi]
  have hbz : ∀ i, ball (ζ' i) (r / 2) ⊆ C := fun i w hw => by
    have key : ∀ i ≤ J, ball (ζ' i) (r / 2) ⊆ C := fun i hi w hw => by
      refine mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), ?_⟩
      rw [mem_closedBall, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hw
      calc ‖w - ζ i‖ ≤ ‖w - ζ' i‖ + ‖ζ' i - ζ i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ r := by linarith [hd i hi]
    rcases le_total i J with h | h
    · exact key i h hw
    · rw [hbig i h, ← hbig J le_rfl] at hw; exact key J le_rfl hw
  refine hne (ψ k) (r / 2) ζ' ⟨k5.le, by simp [hζ], by rw [hbig _ k4]; exact k3', fun i _ w hw => (k1 w (hbz i hw)).1, fun i _ m hm => (k1 _ (hbz i hm)).2 m rfl, fun i _ => ?_⟩
  rcases Nat.lt_or_ge i J with hi | hi
  · have h1 := hs i hi; have h2 := hd i hi.le; have h3 := hd (i + 1) hi
    have e : ζ' (i + 1) - ζ' i = (ζ' (i + 1) - ζ (i + 1)) + (ζ (i + 1) - ζ i) - (ζ' i - ζ i) := by ring
    rw [e]
    calc _ ≤ ‖ζ' (i + 1) - ζ (i + 1)‖ + ‖ζ (i + 1) - ζ i‖ + ‖ζ' i - ζ i‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ _ := by linarith
  · rw [hbig i hi, hbig (i + 1) (by omega), sub_self, norm_zero]; positivity

/-! ## 3. Lifts -/

/-- lifts of disks that avoid the critical orbit -/
lemma lift_orb {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1)) (hm : MapsTo k (ball 0 1) V) (hK : ∀ t ∈ ball (0 : ℂ) 1, ∀ i, k t ≠ g^[i + 1] 0) (n : ℕ) :
    ∀ y, (∀ j < n, g^[j] y ∈ U) → g^[n] y = k 0 →
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ MapsTo H (ball 0 1) V ∧ (∀ t ∈ ball (0 : ℂ) 1, (∀ i, H t ≠ g^[i + 1] 0) ∧ (∀ j < n, g^[j] (H t) ∈ U) ∧ g^[n] (H t) = k t) ∧ H 0 = y := by
  have hQ : QE g U V 0 := h
  induction n with
  | zero => exact fun y _ hy => ⟨k, hk, hm, fun t ht => ⟨hK t ht, fun j hj => absurd hj (Nat.not_lt_zero j), rfl⟩, hy.symm⟩
  | succ n ih =>
    intro y hy hy0
    obtain ⟨H, h1, h2, h3, h4⟩ := ih (g y) (fun j hj => by rw [← iterate_succ_apply]; exact hy _ (by omega)) (by rw [← iterate_succ_apply]; exact hy0)
    obtain ⟨L, l1, l2, l3, l4⟩ := McL.QE.lift hQ h1 h2 (fun t ht h5 => (h3 t ht).1 0 h5) (hy 0 (by omega)) h4.symm
    refine ⟨L, l1, fun t ht => h.subset (l2 ht), fun t ht => ⟨fun i h5 => (h3 t ht).1 (i + 1) ?_, fun j hj => ?_, by rw [iterate_succ_apply, l3 t ht]; exact (h3 t ht).2.2⟩, l4⟩
    · rw [← l3 t ht, h5, ← iterate_succ_apply' g]
    · rcases j with _ | j
      · exact l2 ht
      · rw [iterate_succ_apply, l3 t ht]; exact (h3 t ht).2.1 j (by omega)

/-- an inverse branch of `g^n` on a disk -/
structure Br (g : ℂ → ℂ) (U : Set ℂ) (n : ℕ) (c : ℂ) (r : ℝ) (H : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ H (ball c r)
  orb : ∀ w ∈ ball c r, ∀ j < n, g^[j] (H w) ∈ U
  right : ∀ w ∈ ball c r, g^[n] (H w) = w

lemma Br.inj {g : ℂ → ℂ} {U : Set ℂ} {n : ℕ} {c : ℂ} {r : ℝ} {H : ℂ → ℂ} (h : Br g U n c r H) : InjOn H (ball c r) := fun a ha b hb e => by rw [← h.right a ha, e, h.right b hb]

lemma Br.deriv_mul {g : ℂ → ℂ} {U : Set ℂ} {n : ℕ} {c : ℂ} {r : ℝ} {H : ℂ → ℂ} (h : Br g U n c r H) (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) {w : ℂ} (hw : w ∈ ball c r) : deriv g^[n] (H w) * deriv H w = 1 := by
  have d1 := (h.diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have d2 := deriv_iter_on hU hg n (z := H w) (h.orb w hw)
  have d3 := (d2.comp w d1).congr_of_eventuallyEq (f₁ := fun w => w) (by filter_upwards [isOpen_ball.mem_nhds hw] with v hv using (h.right v hv).symm)
  rw [d2.deriv]; exact d3.unique (hasDerivAt_id w)

lemma exists_br {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ball c r ⊆ V) (ha : ∀ m, g^[m] 0 ∉ ball c r) {n : ℕ} {y : ℂ} (hy : ∀ j < n, g^[j] y ∈ U) (hy0 : g^[n] y = c) :
    ∃ H, Br g U n c r H ∧ H c = y := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : ∀ t ∈ ball (0 : ℂ) 1, c + r * t ∈ ball c r := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 ht)
  have hm' : ∀ w ∈ ball c r, (w - c) / r ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]; exact hw
  obtain ⟨H, h1, -, h3, h4⟩ := lift_orb h (k := fun t => c + r * t) (by fun_prop) (fun t ht => hc (hm t ht)) (fun t ht i e => ha (i + 1) (e ▸ hm t ht)) n y hy (by simpa using hy0)
  refine ⟨fun w => H ((w - c) / r), ⟨h1.comp (by fun_prop) hm', fun w hw => (h3 _ (hm' w hw)).2.1, fun w hw => ?_⟩, by simpa using h4⟩
  rw [(h3 _ (hm' w hw)).2.2]; field_simp; ring

/-- **the lift along a chain** -/
theorem lift_chain {g : ℂ → ℂ} {U V U' : Set ℂ} (h : QL g U V) (hg : DifferentiableOn ℂ g U) (hU' : U' ⊆ V) {J : ℕ} {z : ℂ} {r : ℝ} {ζ : ℕ → ℂ} (C : Cha g U' J z r ζ) {n : ℕ} {y : ℂ} (hy : ∀ j < n, g^[j] y ∈ U) (hy0 : g^[n] y = z) :
    ∀ i ≤ J, ∃ H, Br g U n (ζ i) r H ∧ ‖deriv g^[n] y‖⁻¹ ≤ 8192 ^ i * ‖deriv H (ζ i)‖ ∧ ‖deriv H (ζ i)‖ ≤ 8192 ^ i * ‖deriv g^[n] y‖⁻¹ ∧ ‖H (ζ i) - y‖ ≤ i * 8192 ^ i * r * ‖deriv g^[n] y‖⁻¹ := by
  have hr := C.pos
  have hU := h.isOpen
  have hself : ∀ i, ζ i ∈ ball (ζ i) r := fun i => mem_ball_self hr
  have dinv : ∀ {c : ℂ} {H : ℂ → ℂ}, Br g U n c r H → ∀ w ∈ ball c r, ‖deriv H w‖ = ‖deriv g^[n] (H w)‖⁻¹ := fun hB w hw => by
    have h1 := congrArg norm (hB.deriv_mul hU hg hw)
    rw [norm_mul, norm_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨H, h1, h2⟩ := exists_br h hr ((C.sub 0 (Nat.zero_le _)).trans hU') (C.avoid 0 (Nat.zero_le _)) hy (hy0.trans C.start.symm)
    have h3 := dinv h1 _ (hself 0)
    rw [h2] at h3
    exact ⟨H, h1, by rw [h3]; simp, by rw [h3]; simp, by rw [h2]; simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨H, h1, h2, h3, h4⟩ := ih (by omega)
    have hst := C.step i (by omega)
    have hw : ζ (i + 1) ∈ ball (ζ i) (r / 2) := by rw [mem_ball, dist_eq_norm]; linarith
    have hw' : ζ (i + 1) ∈ ball (ζ i) r := ball_subset_ball (by linarith) hw
    obtain ⟨H', k1, k2⟩ := exists_br h hr ((C.sub (i + 1) hi).trans hU') (C.avoid (i + 1) hi) (h1.orb _ hw') (h1.right _ hw')
    have e : ‖deriv H' (ζ (i + 1))‖ = ‖deriv H (ζ (i + 1))‖ := by rw [dinv k1 _ (hself _), dinv h1 _ hw', k2]
    have e2 : 2 * (r / 2) = r := by ring
    obtain ⟨m1, m2⟩ := Quad.NT.koebe_two (half_pos hr) (e2.symm ▸ h1.diff) (e2.symm ▸ h1.inj) (mem_ball_self (half_pos hr)) hw
    obtain ⟨m3, -⟩ := Quad.NT.koebe_two (half_pos hr) (e2.symm ▸ h1.diff) (e2.symm ▸ h1.inj) hw (mem_ball_self (half_pos hr))
    set D := ‖deriv g^[n] y‖⁻¹
    have hD : 0 ≤ D := by positivity
    have p1 : (1 : ℝ) ≤ 8192 ^ i := one_le_pow₀ (by norm_num)
    refine ⟨H', k1, ?_, ?_, ?_⟩
    · rw [e, pow_succ]
      calc D ≤ 8192 ^ i * ‖deriv H (ζ i)‖ := h2
        _ ≤ 8192 ^ i * (4096 * ‖deriv H (ζ (i + 1))‖) := by gcongr
        _ ≤ 8192 ^ i * (8192 * ‖deriv H (ζ (i + 1))‖) := by gcongr; norm_num
        _ = _ := by ring
    · rw [e, pow_succ]
      calc _ ≤ 4096 * ‖deriv H (ζ i)‖ := m1
        _ ≤ 8192 * (8192 ^ i * D) := by gcongr; norm_num
        _ = _ := by ring
    · rw [k2]
      push_cast
      calc _ ≤ ‖H (ζ (i + 1)) - H (ζ i)‖ + ‖H (ζ i) - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 8192 * (r / 2) * (8192 ^ i * D) + i * 8192 ^ i * r * D := by gcongr; exact m2.trans (by gcongr)
        _ ≤ 8192 * (8192 ^ i * r * D) + 8192 * (i * 8192 ^ i * r * D) := by
            have q1 : 0 ≤ 8192 ^ i * r * D := by positivity
            have q2 : 0 ≤ (i : ℝ) * 8192 ^ i * r * D := by positivity
            nlinarith
        _ = _ := by ring

end MLC.Ar
