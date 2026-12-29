module

public import MLC.BwB
public import MLC.MxI

@[expose] public section

/-! # Good disks, I: polynomials

* `prim_jql`: at a primitive level of any period there is a restriction with an absolute modulus whose range contains no point of the other little sets of the level ([Jas26a, Proposition 6.1]);
* **`cmp`: a compactness lemma.** Two quadratic-like restrictions of one map with one filled set, of moduli `≥ ν₀` and `≥ ν'`: the points that stay `N` steps in (a smaller copy of) the first domain are in the second, with one `N`;
* **`good`: near the deep levels of the polynomials of type `≤ b` there are good disks in `{G_x < ε}`, with one modulus.** -/

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.Bw
open MLC.HC MLC.Ck
open MLC.Mx (ModGe)
open MLC.Tun (Kn Po Co)
open MLC.LitRen (SameOrb)
open MLC.Ar (Stay lp Bty Tw)
open MLC.FinOrb (Gr Gr_iter Gr_nonneg)

local notation "𝕋" => Tn.TT Tn.dht

/-- **primitive levels** -/
theorem prim_jql : ∃ μ > 0, ∀ {n : ℕ} {t t' : ℝ} {r c : ℂ}, Po n t t' r → ¬ SameOrb t t' → c ∈ Co n t t' r → c ≠ r →
    ∃ X Y, JQL (f c)^[n] X Y ∧ Kf (f c)^[n] X = Kn c n ∧ ModGe X Y μ ∧ ∀ i, 1 ≤ i → i < n → Disjoint ((f c)^[i] '' Kn c n) Y := by
  obtain ⟨m₀, h1, b, h2, D, -, h3⟩ := Mx.prim_rec
  refine ⟨m₀ / 2, by positivity, fun {n t t' r c} P hs hc hr => ?_⟩
  obtain ⟨V, V', R⟩ := h3 P hs hc
  have hn : 0 < n := by have := P.two_le; omega
  obtain ⟨U, W, β, hQ, h0, hK, -⟩ := Tn.resOff n t t' r P c hc hr
  have e : Kn c n = Kf (f c)^[n] U := Tn.kn_of hn hQ h0 hK
  have h0' : (0 : ℂ) ∈ Kn c n := e ▸ h0
  have A := Primitive.adm_pseudo Fbr.base.riemann (by omega) (Pseudo.adm_of_recovered hn h2.le R h0' (by rw [e]; exact HC.Kf_maps h0))
  have hk : ∀ k : ℕ, ((f c)^[n])^[k] 0 ∈ Kn c n := fun k => by
    rw [e]; exact fun j => by rw [← Function.iterate_add_apply]; exact h0 (j + k)
  have hsub : Kn c n ⊆ V' := fun z hz => R.nbhd (by
    change infDist _ _ ≤ _
    rw [infDist_zero_of_mem hz]; exact mul_nonneg h2.le diam_nonneg)
  have h0K : (0 : ℂ) ∈ Kf (f c)^[n] V' := fun k => hsub (hk k)
  have hKc : IsConnected (Kf (f c)^[n] V') := ⟨⟨0, h0K⟩, McL.QE.conn A.ql (Pseudo.f_iter_diff c n).continuous (Pseudo.isOpenMap_iter c n) h0K⟩
  obtain ⟨X, Y, a1, a2, a3, a4⟩ := Mx.jql_mod A.ql (isBounded_ball.subset A.sub) h1 R.mod_ge
  exact ⟨X, Y, a1, by rw [a2, Tn.kn_of hn A.ql h0K hKc], a3, fun i h1 h2 => (R.disj i h1 h2).mono (image_mono hsub) a4⟩

/-- **one depth for a box**: the points that stay `N` steps are in any other domain with the same filled set and modulus `≥ ν'` -/
theorem cmp₀ (b : ℕ) {B δ θ : ℝ} (hδ : 0 < δ) (hθ : θ < 1) {ν' : ℝ} (hν' : 0 < ν') : ∃ N : ℕ, ∀ (s : Co) (d : M), s ∈ Box B δ θ → Cls d (G s) (src s) → Bty b d →
    ∀ (F : ℂ → ℂ) (X₂ Y₂ : Set ℂ), G s =ᶠ[𝓝 0] F → QL F X₂ Y₂ → ModGe X₂ Y₂ ν' → Kf F X₂ = Kf (G s) (src s) → Stay (G s) (src s) N ⊆ X₂ := by
  obtain ⟨B', δ', θ', hδ', hθ', hbox'⟩ := Ar.box_of hν'
  obtain ⟨N, hN⟩ : ∃ N, ∀ (s s' : Co) (y : M), s ∈ Box B δ θ → s' ∈ Box B' δ' θ' → Cls y (G s) (src s) → Bty b y → Kf (G s) (src s) ⊆ Kf (G s') (src s') → Stay (G s) (src s) N ⊆ src s' := by
    by_contra! hcon
    choose s s' y h1 h2 h3 h4 h5 h6 using hcon
    obtain ⟨n, hn⟩ := Ar.stay_unif (b := b) (B := max B B') (δ := min δ δ') (θ := max θ θ') (lt_min hδ hδ') (max_lt hθ hθ')
      (fun m => Ar.box_mono (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (h1 m)) (fun m => Ar.box_mono (le_max_right _ _) (min_le_right _ _) (le_max_right _ _) (h2 m)) h3 h4 h5
    exact h6 n (hn n)
  refine ⟨N, fun s d hs hc hb F X₂ Y₂ he hQ ⟨m, hm, hm'⟩ hK => ?_⟩
  obtain ⟨s', hs', t1, -, -, t4⟩ := hbox' _ _ _ m hQ (Ar.Nrm.congr (nrm_G hδ hs) he) hm' hm (by rw [hK]; exact hc.1)
  exact (hN s s' d hs hs' hc hb (by rw [t4, hK])).trans t1

/-- **two restrictions of one map** -/
theorem cmp (b : ℕ) {ν₀ : ℝ} (hν₀ : 0 < ν₀) : ∃ ν₁ > 0, ∀ ν' > 0, ∃ N : ℕ, ∀ (F : ℂ → ℂ) (X Y : Set ℂ) (d : M), QL F X Y → ModGe X Y ν₀ → Cls d F X → Bty b d →
    ∃ X₁ Y₁, JQL F X₁ Y₁ ∧ ModGe X₁ Y₁ ν₁ ∧ X₁ ⊆ X ∧ Kf F X₁ = Kf F X ∧ ∀ X₂ Y₂, QL F X₂ Y₂ → ModGe X₂ Y₂ ν' → Kf F X₂ = Kf F X → Stay F X₁ N ⊆ X₂ := by
  obtain ⟨B, δ, θ, hδ, hθ, hbox⟩ := Ar.box_of hν₀
  obtain ⟨ν₁, hν₁, hJ⟩ := Ar.box_jql (B := B) hδ hθ
  refine ⟨ν₁, hν₁, fun ν' hν' => ?_⟩
  obtain ⟨N, hN⟩ := cmp₀ b (B := B) hδ hθ hν'
  refine ⟨N, fun F X Y d hQ hM hd hb => ?_⟩
  obtain ⟨a, ha, hnr⟩ := Ar.exists_nrm hQ
  have hi := inv_ne_zero ha
  have hda := hd.sc ha
  obtain ⟨m, hm, hm'⟩ := Ar.modGe_pre ha hM
  obtain ⟨s, hs, s1, s2, s3, s4⟩ := hbox _ _ _ m (hQ.sc ha) hnr hm' hm hda.1
  have hcs : Cls d (G s) (src s) := hda.transfer s4 (isOpen_unif (unif_src hs)) (by rw [← s4]; exact Kf_subset) s3.symm
  obtain ⟨X', Y', J, j1, j2, j3⟩ := hJ s hs d hcs
  have hback : sc a⁻¹ (sc a F) = F := funext fun z => by rw [sc, sc, inv_inv, mul_inv_cancel_left₀ ha, mul_inv_cancel_left₀ ha]
  have hpp : ∀ A : Set ℂ, pre a⁻¹ (pre a A) = A := fun A => by ext z; show a * (a⁻¹ * z) ∈ A ↔ _; rw [mul_inv_cancel_left₀ ha]
  have hXY := J.ql.subset
  have J2 := Ar.jql_sc hi (Ar.jql_congr J fun z hz => s3 (j3 hz))
  rw [hback] at J2
  have hK1 : Kf (sc a F) X' = Kf (sc a F) (pre a X) := by
    rw [← s4, ← j1]; exact (Kf_congr fun z hz => s3 (j3 (hXY hz))).symm
  have hK : Kf F (pre a⁻¹ X') = Kf F X := by
    have h1 := Kf_sc hi (sc a F) X'
    rw [hback, hK1, Kf_sc ha, hpp] at h1; exact h1
  refine ⟨_, _, J2, Ar.modGe_pre hi j2, fun z hz => ?_, hK, fun X₂ Y₂ hQ₂ hM₂ hK₂ z hz => ?_⟩
  · have h1 : a * (a⁻¹ * z) ∈ X := s1 (j3 (hXY hz))
    rwa [mul_inv_cancel_left₀ ha] at h1
  have h1 := hN s d hs hcs hb _ _ _ (s3.eventuallyEq_of_mem ((isOpen_unif (unif_src hs)).mem_nhds (hcs.1 0))) (hQ₂.sc ha) (Ar.modGe_pre ha hM₂) (by rw [s4, Kf_sc ha, Kf_sc ha, hK₂])
  have h2 : a⁻¹ * z ∈ Stay (G s) (src s) N := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rw [← Ar.iter_eqOn s3 k fun j hj => ih j hj (by omega), sc_iterate ha, mul_inv_cancel_left₀ ha]
      exact j3 (hXY (hz k hk))
  have h3 : a * (a⁻¹ * z) ∈ X₂ := h1 h2
  rwa [mul_inv_cancel_left₀ ha] at h3

/-- **good disks for polynomials** -/
theorem good (b : ℕ) : ∃ ν > 0, ∀ ε > 0, ∃ n₀ : ℕ, ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ L ≥ n₀,
    ∃ X Y, JQL (f x)^[lp l L] X Y ∧ Kf (f x)^[lp l L] X = Kn x (lp l L) ∧ ModGe X Y ν ∧ Y ⊆ {z | Gr x z < ε} ∧ 0 ∈ Kn (x : ℂ) (lp l L) ∧ IsConnected (Kn (x : ℂ) (lp l L)) ∧
      (∀ K m z, L < K → z ∈ Y → z ∈ (f (x : ℂ))^[m] '' Kn x (lp l K) → z ∈ Kn (x : ℂ) (lp l L)) ∧
      (¬ (𝕋).satellite (l L) → ∀ m z, z ∈ Y → z ∈ (f (x : ℂ))^[m] '' Kn x (lp l L) → z ∈ Kn (x : ℂ) (lp l L)) := by
  obtain ⟨B, δ, θ, hδ, hθ, hex⟩ := Ar.exists_lv b
  obtain ⟨n₁, h1⟩ := Ar.unbranched (B := B) b hδ hθ
  obtain ⟨r₀, h2⟩ := stay_gr (B := B) b hδ hθ one_pos
  obtain ⟨μ₁, hμ₁, h3⟩ := prim_jql
  obtain ⟨N, hN⟩ := cmp₀ b (B := B) hδ hθ hμ₁
  obtain ⟨η, hη, r₃, ν, hν, hR⟩ := Ar.near_rs (B := B) hδ hθ (n₁ + (r₀ + 1) + N)
  refine ⟨ν, hν, fun ε hε => ?_⟩
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (1 / ε) one_lt_two
  refine ⟨n₀, fun x l hl hb L hL => ?_⟩
  obtain ⟨S, d, T⟩ := hex x l hl hb
  have hs := T.lv.box L
  have hcl := T.lv.cls L
  have hA : A (lp l L) x ≠ 0 := T.ne L
  have hQ := ql_G hθ hs
  obtain ⟨U, V, -, hU, hU', hV, X, Y, J, hK, hM, hY⟩ := hR _ hs _ hcl (G (S L))
    ⟨hQ.diff.mono fun z hz => hz 0 (Nat.zero_le _), fun z _ => by rw [sub_self, norm_zero]; exact hη.le⟩ (nrm_G hδ hs)
  have hst : ∀ z ∈ pre (A (lp l L) x) Y, A (lp l L) x * z ∈ Stay (G (S L)) (src (S L)) (n₁ + (r₀ + 1) + N) := fun z hz => hV (hY hz)
  have hdiv : ∀ z : ℂ, A (lp l L) x * z / A (lp l L) x = z := fun z => mul_div_cancel_left₀ _ hA
  have he : ∀ z, A (lp l L) x * z ∈ src (S L) → sc (A (lp l L) x) (G (S L)) z = (f x)^[lp l L] z := fun z hz => by
    rw [sc, T.lv.eq L hz]
    show (A (lp l L) x)⁻¹ * Ret (lp l L) x (A (lp l L) x * z) = _
    rw [Ret_apply, inv_mul_cancel_left₀ hA, mul_div_cancel_left₀ _ hA]
  have hY0 : ∀ z ∈ pre (A (lp l L) x) Y, A (lp l L) x * z ∈ src (S L) := fun z hz => hst z hz 0 (Nat.zero_le _)
  have J' := Ar.jql_congr (Ar.jql_sc hA J) fun z hz => he z (hY0 z hz)
  have hXY := J.ql.subset
  have hS0 : Stay (G (S L)) (src (S L)) (n₁ + (r₀ + 1) + N) ⊆ src (S L) := fun z hz => hz 0 (Nat.zero_le _)
  have hKX : Kf (G (S L)) X = Kf (G (S L)) (src (S L)) := hK.trans (Ar.kf_eq_of ((Ar.kf_stay _).trans hU) (hU'.trans hS0))
  have hkn : pre (A (lp l L) x) (Kf (G (S L)) (src (S L))) = Kn x (lp l L) := by
    ext z
    have := T.kn L (A (lp l L) x * z)
    show A (lp l L) x * z ∈ Kf (G (S L)) (src (S L)) ↔ _
    rwa [show A ((𝕋).lvlPeriod l (L + 1)) x = A (lp l L) x from rfl, hdiv] at this
  have hk : Kf (f x)^[lp l L] (pre (A (lp l L) x) X) = Kn x (lp l L) := by
    rw [← hkn, ← hKX, ← Kf_sc hA]; exact (Kf_congr (U' := pre (A (lp l L) x) X) fun z hz => he z (hY0 z (hXY hz))).symm
  obtain ⟨t, t', ρ, y, H, hsat, -⟩ := Mx.lvm_run hl hb
  obtain ⟨y', K', L', T'⟩ := Ar.pet H L
  refine ⟨_, _, J', hk, Ar.modGe_pre hA hM, fun z hz => ?_, T'.zero, T'.conn, fun K m z hLK hz hm => ?_, fun hns m z hz hm => ?_⟩
  · -- the potential
    have k1 := h2 x l S d T L (G (S L) (A (lp l L) x * z)) fun k hk => by rw [← iterate_succ_apply]; exact hst z hz _ (by omega)
    have k2 : G (S L) (A (lp l L) x * z) / A (lp l L) x = (f x)^[lp l L] z := by rw [← he z (hY0 z hz), sc, div_eq_inv_mul]
    have k1' : Gr x (G (S L) (A (lp l L) x * z) / A (lp l L) x) < 1 := k1
    rw [k2, Gr_iter] at k1'
    have hL2 : n₀ ≤ lp l L := hL.trans ((Nat.le_succ L).trans ((Wr.lvl_mono l).le_apply))
    rw [div_lt_iff₀ hε] at hn₀
    have k3 : 1 < 2 ^ lp l L * ε := hn₀.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hL2) hε.le)
    exact lt_of_mul_lt_mul_left (k1'.trans k3) (by positivity)
  · have := h1 x l S d T L (K + 1) _ m (by omega) (fun k hk => hst z hz k (by omega)) (by
      show A (lp l L) x * z / A (lp l L) x ∈ _
      rw [hdiv]; exact hm)
    have := (T.kn L _).1 this
    rwa [show A ((𝕋).lvlPeriod l (L + 1)) x = A (lp l L) x from rfl, hdiv] at this
  · -- a primitive level
    have hs' : ¬ SameOrb (t (L + 1)) (t' (L + 1)) := fun h => hns ((hsat L).1 h)
    obtain ⟨X₂, Y₂, a1, a2, a3, a4⟩ := h3 (H.po L) hs' (H.co L).1 (H.co L).2
    have hi := inv_ne_zero hA
    have hin := hN _ _ hs hcl ⟨_, T.lv.itin L, fun k => hb _⟩ (sc (A (lp l L) x)⁻¹ (f x)^[lp l L]) _ _
      ((T.lv.eq L).eventuallyEq_of_mem ((isOpen_unif (unif_src hs)).mem_nhds (hcl.1 0)) |>.trans (.of_eq (funext fun z => by
        show Ret (lp l L) x z = _
        rw [Ret_apply, sc, inv_inv, ← div_eq_inv_mul])))
      (a1.ql.sc hi) (Ar.modGe_pre hi a3) (by
        rw [Kf_sc hi]
        show pre _ (Kf (f x)^[lp l L] X₂) = _
        rw [show Kf (f x)^[lp l L] X₂ = Kn x (lp l L) from a2, ← hkn]
        ext z; show A (lp l L) x * ((A (lp l L) x)⁻¹ * z) ∈ Kf (G (S L)) (src (S L)) ↔ _
        rw [mul_inv_cancel_left₀ hA])
    have k1 : z ∈ Y₂ := by
      have k2 : (A (lp l L) x)⁻¹ * (A (lp l L) x * z) ∈ X₂ := hin fun k hk => hst z hz k (by omega)
      rw [inv_mul_cancel_left₀ hA] at k2
      exact a1.ql.subset k2
    have k3 := T.modk L m
    rcases Nat.eq_zero_or_pos (m % (𝕋).lvlPeriod l (L + 1)) with h0 | h0
    · rw [h0, iterate_zero, image_id] at k3
      show z ∈ Kn (x : ℂ) ((𝕋).lvlPeriod l (L + 1))
      rw [k3]; exact hm
    · exact (disjoint_left.1 (a4 _ h0 (Nat.mod_lt _ (H.pos _))) (by rw [k3]; exact hm) k1).elim

end MLC.Bw
