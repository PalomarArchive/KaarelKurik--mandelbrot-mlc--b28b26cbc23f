module

public import MLC.ArY

@[expose] public section

/-! # Chains to the extra point, uniformly in all levels

* `chn_ex`: chains of disks in a domain;
* `chains`: **points that stay `n₁ + 3` but not `n₂` steps at a level are joined to `-g(0)` by a chain of `J` steps that avoids the deeper little sets**, `J` depends on `b`, `n₁`, `n₂` only;
* `Tw.cyc_of`, `chain_out`: the same in the plane of `f_x`. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ} {B δ θ : ℝ}

lemma Chn.le {Ω : Set ℂ} {J J' : ℕ} (h : J ≤ J') {a p : ℂ} (H : Chn Ω J a p) : Chn Ω J' a p := by
  obtain ⟨z, r, hr, z0, zJ, hb, hs⟩ := H
  refine ⟨fun i => z (min i J), r, hr, by simpa using z0, by simpa [min_eq_right h] using zJ, fun i _ => hb _ (min_le_right _ _), fun i _ => ?_⟩
  rcases Nat.lt_or_ge i J with h1 | h1
  · simp only [min_eq_left h1.le, min_eq_left (Nat.succ_le_of_lt h1)]; exact hs i h1
  · simp only [min_eq_right h1, min_eq_right (h1.trans (Nat.le_succ i)), sub_self, norm_zero]; positivity

/-- a chain with room in a domain -/
lemma chn_ex {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) {a p : ℂ} (ha : a ∈ Ω) (hp : p ∈ Ω) :
    ∃ (z : ℕ → ℂ) (r : ℝ) (J : ℕ), 0 < r ∧ 1 ≤ J ∧ z 0 = a ∧ z J = p ∧ (∀ i ≤ J, closedBall (z i) r ⊆ Ω) ∧ ∀ i < J, ‖z (i + 1) - z i‖ ≤ r / 32 := by
  obtain ⟨γ, hγ⟩ := (hΩ.isConnected_iff_isPathConnected.1 ⟨⟨a, ha⟩, hc⟩).joinedIn a ha p hp
  obtain ⟨r, hr, h1⟩ := (isCompact_range γ.continuous).exists_cthickening_subset_open hΩ (range_subset_iff.2 hγ)
  have hu : UniformContinuous γ.extend := by
    have := CompactSpace.uniformContinuous_of_continuous γ.continuous
    exact this.comp (LipschitzWith.projIcc zero_le_one).uniformContinuous
  obtain ⟨η, hη, h2⟩ := Metric.uniformContinuous_iff.1 hu (r / 32) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  refine ⟨fun i => γ.extend (i / (n + 1)), r, n + 1, hr, by omega, by simp, by push_cast; rw [div_self hn0.ne']; simp, fun i _ => ?_, fun i _ => ?_⟩
  · refine (closedBall_subset_cthickening ?_ r).trans h1
    rw [← γ.extend_range]; exact mem_range_self _
  · rw [← dist_eq_norm]
    refine (h2 ?_).le
    rw [Real.dist_eq, ← sub_div]; push_cast
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact hn

theorem chains (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) (n₁ n₂ : ℕ) : ∃ J : ℕ, ∀ (R : ℕ → ℂ → ℂ) (S : ℕ → Co) (d : ℕ → M) (i : ℕ → (𝕋).P), Lv b B δ θ R S d i → ∀ (L : ℕ) (Q : Set ℂ),
    (∀ w ∈ Q, w ∈ Stay (G (S L)) (src (S L)) n₁ → ∃ j ≤ b, ∃ u, u * ar ((𝕋).period (i L)) (R L) ∈ Kf (G (S (L + 1))) (src (S (L + 1))) ∧ w = (G (S L))^[j] u) →
    ∀ z ∈ Stay (G (S L)) (src (S L)) (n₁ + 3), z ∉ Stay (G (S L)) (src (S L)) n₂ → Chn Qᶜ J z (-(G (S L) 0)) ∧ ball z (1 / (J + 1)) ⊆ Qᶜ := by
  obtain ⟨N, hN, hlim⟩ := lv_lim (B := B) b hδ hθ
  by_contra! hcon
  choose R S d i H L Q hQ z hz hz' hne using hcon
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
  have hz₀ : z₀ ∈ Stay (G (s 0)) (src (s 0)) (n₁ + 2) := orb_bwd hδ hθ (hbox 0) (W.box 0) (l0 0) m1 (n₁ + 2) (.of_forall fun k j hj => hz _ j hj)
  have hzK : z₀ ∉ Kf (G (s 0)) (src (s 0)) := fun h => by
    obtain ⟨k, hk⟩ := (orb_ev hδ (hbox 0) (W.box 0) (l0 0) m1 n₂ fun j _ => h j).exists
    exact hz' _ hk
  have h00 := (W.cls 0).1
  have hv : Tendsto (fun k => -(G (S (ψ k) (L (ψ k))) 0)) atTop (𝓝 (-(G (s 0) 0))) := (g_lim hδ (W.box 0) (box_nw (hbox 0) (l0 0)) tendsto_const_nhds (h00 0)).neg
  -- the chain in the limit
  set E := Stay (G (s 0)) (src (s 0)) (n₁ + 1)
  have hE := stay_dom (ql_G hθ (W.box 0)) h00 (n₁ + 1)
  have hcy := W.cyc_full hθ 0
  obtain ⟨ζ, r, J, hr, hJ, z0, zJ, hb, hs⟩ := chn_ex (hE.1.sdiff hcy.1.isClosed) (W.cyc_conn hθ 0 (n₁ + 1)) (a := z₀) (p := -(G (s 0) 0))
    ⟨fun j hj => hz₀ j (by omega), fun h => hzK (W.cyc_sub 0 h)⟩ ⟨kf_stay _ (W.neg 0).1, W.neg_ne hθ 0⟩
  -- the disks avoid the deeper sets
  set C : Set ℂ := ⋃ i ∈ Finset.range (J + 1), closedBall (ζ i) r with hC
  have hCc : IsCompact C := (Finset.range (J + 1)).isCompact_biUnion fun i _ => isCompact_closedBall _ _
  have hCE : C ⊆ E \ Cyc s a 0 := iUnion₂_subset fun i hi => hb i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hev : ∀ᶠ k in atTop, Disjoint C (Q (ψ k)) := by
    by_contra hcon
    obtain ⟨τ, hτ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    choose w hw hwQ using fun k => not_disjoint_iff.1 (h1 k)
    obtain ⟨w₀, hw₀, τ', hτ', hwl⟩ := hCc.tendsto_subseq hw
    have hττ : Tendsto (fun k => τ (τ' k)) atTop atTop := hτ.tendsto_atTop.comp hτ'.tendsto_atTop
    have h2 := orb_ev hδ (fun k => hbox 0 (τ (τ' k))) (W.box 0) ((l0 0).comp hττ) hwl n₁ fun j hj => (hCE hw₀).1 j (by omega)
    obtain ⟨n, hn⟩ := eventually_atTop.1 h2
    choose j hj u hu hwu using fun k => hQ _ _ (hwQ (τ' (k + n))) (hn (k + n) (Nat.le_add_left _ _))
    have hu0 := fun k => (W' (ψ (τ (τ' (k + n))))).sub₁ (hu k)
    obtain ⟨χ, u₀, -, j₀, hχ, q1, -, q3⟩ := sub_seq (r := B) (m := b) u u j (fun k => src_bdd hθ ((H _).box _) (hu0 k 0)) (fun k => src_bdd hθ ((H _).box _) (hu0 k 0)) hj
    have hχt : Tendsto (fun k => χ k + n) atTop atTop := (tendsto_add_atTop_nat n).comp hχ.tendsto_atTop
    have ht : Tendsto (fun k => τ (τ' (χ k + n))) atTop atTop := hττ.comp hχt
    have r1 : u₀ * a 0 ∈ Kf (G (s 1)) (src (s 1)) := kf_lim hδ hθ (fun k => hbox 1 _) (W.box 1) ((l0 1).comp ht) (q1.mul (a0.comp ht)) (.of_forall fun k => hu _)
    have r2 := orb_fwd hδ (fun k => hbox 0 _) (W.box 0) ((l0 0).comp ht) q1 (W.sub₁ r1) j₀
    refine (hCE hw₀).2 ⟨j₀, u₀, r1, tendsto_nhds_unique (hwl.comp hχt) (r2.congr' ?_)⟩
    filter_upwards [q3] with k hk
    rw [← hk]; exact (hwu _).symm
  -- the chain at a finite stage
  have hr16 : 0 < r / 16 := by positivity
  have hsm : ∀ᶠ k in atTop, 1 / ((ψ k : ℝ) + 1) < r / 2 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψt).eventually_lt_const (by positivity)
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := (hev.and ((Metric.tendsto_nhds.1 m1 _ hr16).and ((Metric.tendsto_nhds.1 hv _ hr16).and ((hψt.eventually_ge_atTop J).and hsm)))).exists
  set ζ' : ℕ → ℂ := fun i => if i = 0 then z (ψ k) else if i = J then -(G (S (ψ k) (L (ψ k))) 0) else ζ i with hζ
  have hd : ∀ i, ‖ζ' i - ζ i‖ ≤ r / 16 := fun i => by
    simp only [hζ]
    split_ifs with h1 h2
    · rw [h1, z0, ← dist_eq_norm]; exact k2.le
    · rw [h2, zJ, ← dist_eq_norm]; exact k3.le
    · rw [sub_self, norm_zero]; positivity
  have hbz : ∀ i ≤ J, ball (ζ' i) (r / 2) ⊆ (Q (ψ k))ᶜ := fun i hi w hw hwQ => by
    refine disjoint_left.1 k1 (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), ?_⟩) hwQ
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hw
    calc ‖w - ζ i‖ ≤ ‖w - ζ' i‖ + ‖ζ' i - ζ i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ r := by linarith [hd i]
  have hz0 : ζ' 0 = z (ψ k) := by simp [hζ]
  refine hne (ψ k) (Chn.le k4 ⟨ζ', r / 2, by positivity, hz0, by simp [hζ, show J ≠ 0 by omega], hbz, fun i hi => ?_⟩) ((ball_subset_ball k5.le).trans (hz0 ▸ hbz 0 (Nat.zero_le _)))
  · have h1 := hs i hi; have h2 := hd i; have h3 := hd (i + 1)
    have e : ζ' (i + 1) - ζ' i = (ζ' (i + 1) - ζ (i + 1)) + (ζ (i + 1) - ζ i) - (ζ' i - ζ i) := by ring
    rw [e]
    calc _ ≤ ‖ζ' (i + 1) - ζ (i + 1)‖ + ‖ζ (i + 1) - ζ i‖ + ‖ζ' i - ζ i‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ _ := by linarith

/-- the deeper little sets near a level, in the coordinate of the level -/
lemma Tw.cyc_of {x : M} {l : ℕ → (𝕋).P} {S : ℕ → Co} {d : ℕ → M} (T : Tw b B δ θ x l S d) {L K m : ℕ} (hK : L + 2 ≤ K) {w : ℂ} (hw : w ∈ Kf (G (S L)) (src (S L)))
    (hm : w / A ((𝕋).lvlPeriod l (L + 1)) x ∈ (f (x : ℂ))^[m] '' Tun.Kn x ((𝕋).lvlPeriod l K)) :
    ∃ j ≤ b, ∃ u, u * ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x) ∈ Kf (G (S (L + 1))) (src (S (L + 1))) ∧ w = (G (S L))^[j] u := by
  obtain ⟨t, t', ρ, v', H⟩ := T.lvm
  obtain ⟨v, hv, hvz⟩ := hm
  have hv2 := T.anti hK hv
  have hoff : m % (𝕋).lvlPeriod l (L + 1) = 0 := by
    by_contra hcon
    refine no_touch H L (i := 0) (j := m) (z := w / A ((𝕋).lvlPeriod l (L + 1)) x) ?_ ?_ ?_ m ?_
    · rw [Nat.zero_mod]; exact fun h => hcon h.symm
    · rw [iterate_zero, image_id]; exact (T.kn L _).1 hw
    · rw [← hvz]; exact mem_image_of_mem _ (T.anti (by omega) hv)
    · rw [← hvz]; exact mem_image_of_mem _ hv2
  have hm3 : w / A ((𝕋).lvlPeriod l (L + 1)) x ∈ (f (x : ℂ))^[m % (𝕋).lvlPeriod l (L + 1 + 1)] '' Tun.Kn x ((𝕋).lvlPeriod l (L + 1 + 1)) := by
    rw [T.modk (L + 1) m, ← hvz]; exact mem_image_of_mem _ hv2
  obtain ⟨v₁, hv₁, hvz₁⟩ := hm3
  have hd : (𝕋).lvlPeriod l (L + 1) ∣ (𝕋).lvlPeriod l (L + 1 + 1) := H.dvd (by omega)
  obtain ⟨j, hj⟩ : (𝕋).lvlPeriod l (L + 1) ∣ m % (𝕋).lvlPeriod l (L + 1 + 1) := (Nat.dvd_mod_iff hd).2 (Nat.dvd_of_mod_eq_zero hoff)
  refine ⟨j, ?_, v₁ * A ((𝕋).lvlPeriod l (L + 1)) x, ?_, ?_⟩
  · have h1 : (𝕋).lvlPeriod l (L + 1) * j ≤ (𝕋).lvlPeriod l (L + 1) * b := by
      rw [← hj, mul_comm _ b]; exact (Nat.mod_lt m (H.pos _)).le.trans (T.lvl_le (L + 1))
    exact Nat.le_of_mul_le_mul_left h1 (H.pos _)
  · rw [mul_assoc, ← T.mul L, T.kn (L + 1), mul_div_cancel_right₀ _ (T.ne (L + 1))]; exact hv₁
  · have huK : v₁ * A ((𝕋).lvlPeriod l (L + 1)) x ∈ Kf (G (S L)) (src (S L)) := by
      rw [T.kn L, mul_div_cancel_right₀ _ (T.ne L)]; exact T.anti (by omega) hv₁
    have h6 := T.iter huK j
    rw [mul_div_cancel_right₀ _ (T.ne L), ← hj, hvz₁] at h6
    exact ((div_left_inj₀ (T.ne L)).1 h6).symm

/-- **chains in the plane of `f_x`** -/
theorem chain_out (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ n₁ : ℕ, ∀ n₂ : ℕ, ∃ J : ℕ, ∀ (x : M) (l : ℕ → (𝕋).P) (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d → ∀ L K, L + 2 ≤ K →
    ∀ z ∈ Stay (G (S L)) (src (S L)) n₁, z ∉ Stay (G (S L)) (src (S L)) n₂ →
      ∃ p, f (x : ℂ) p ∈ PBw.Lit x ((𝕋).lvlPeriod l K) ∧ Chn (PBw.Lit x ((𝕋).lvlPeriod l K))ᶜ J (z / A ((𝕋).lvlPeriod l (L + 1)) x) p ∧
        ball (z / A ((𝕋).lvlPeriod l (L + 1)) x) (1 / (J + 1) / ‖A ((𝕋).lvlPeriod l (L + 1)) x‖) ⊆ (PBw.Lit x ((𝕋).lvlPeriod l K))ᶜ := by
  obtain ⟨n₁, h1⟩ := unbranched (B := B) b hδ hθ
  refine ⟨n₁ + 3, fun n₂ => ?_⟩
  obtain ⟨J, h2⟩ := chains (B := B) b hδ hθ n₁ n₂
  refine ⟨J, fun x l S d T L K hK z hz hz' => ?_⟩
  set P := (𝕋).lvlPeriod l K
  set al := A ((𝕋).lvlPeriod l (L + 1)) x
  have hal : al ≠ 0 := T.ne L
  obtain ⟨t, t', ρ, v', H⟩ := T.lvm
  have hP : 0 < P := H.pos K
  have hlit : ∀ m, ∀ v ∈ Tun.Kn (x : ℂ) P, (f (x : ℂ))^[m] v ∈ PBw.Lit x P := fun m v hv => by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have h3 := mem_image_of_mem (f (x : ℂ))^[m] hv
    rw [← T.modk K' m] at h3
    exact mem_iUnion₂.2 ⟨_, Finset.mem_range.2 (Nat.mod_lt _ hP), h3⟩
  have h0K : (0 : ℂ) ∈ Tun.Kn (x : ℂ) P := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have := (T.kn K' 0).1 (T.lv.cls K').1
    rwa [zero_div] at this
  obtain ⟨c1, c2⟩ := h2 _ _ _ _ T.lv L {w | w / al ∈ PBw.Lit x P} (fun w hw hws => by
    obtain ⟨m, -, hm⟩ := mem_iUnion₂.1 hw
    exact T.cyc_of hK (h1 x l S d T L K w m hK hws hm) hm) z hz hz'
  refine ⟨-(G (S L) 0) / al, ?_, c1.scale hal fun w hw => hw, fun w hw hwQ => ?_⟩
  · have h3 : (0 : ℂ) ∈ src (S L) := (T.lv.cls L).1 0
    have e : G (S L) 0 / al = (f (x : ℂ))^[(𝕋).lvlPeriod l (L + 1)] 0 := by rw [T.lv.eq L h3, Ret_apply, mul_div_cancel_left₀ _ hal, zero_div]
    have e2 : f (x : ℂ) (-(G (S L) 0) / al) = f (x : ℂ) (G (S L) 0 / al) := by
      rw [neg_div]; change (-_) ^ 2 + (x : ℂ) = _ ^ 2 + (x : ℂ); rw [neg_sq]
    rw [e2, e, ← iterate_succ_apply' (f (x : ℂ))]
    exact hlit _ _ h0K
  · have hal' := norm_pos_iff.2 hal
    have h3 : w * al / al = w := mul_div_cancel_right₀ _ hal
    have h4 : w * al ∈ ball z (1 / (J + 1)) := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have e : w * al - z = (w - z / al) * al := by field_simp
      rw [e, norm_mul]; exact (lt_div_iff₀ hal').1 hw
    have h5 := c2 h4
    rw [mem_compl_iff, mem_ofPred_eq, h3] at h5
    exact h5 hwQ

end MLC.Ar
