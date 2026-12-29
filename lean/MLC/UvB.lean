module

public import MLC.UvA
public import MLC.HyO

@[expose] public section

/-! # Universality, II: the class of a map and the class of its renormalization

* `Ngd U Q T k`: the maps of the slice near `k` have quadratic-like restrictions over `Q`; `Ngd.stay_low`, `Ngd.stay_up`: the sets `Stay` of these restrictions are nearly continuous in the map;
* `ren_ql`: the restrictions of the iterate that belong to a restriction of the renormalization `Rop q U h`;
* **`cls_up`: for all maps `h` near `k`: if `Rop q U h` has the class `y`, then `h` has the class `pt w i y`**, the image of `y` under the tuning map;
* **`Curve.ren`: the renormalizations of the maps of a curve are a curve**, with the same parameters. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Restrictions of the maps of a slice -/

/-- the maps near `k` have quadratic-like restrictions over `Q` -/
structure Ngd (U Q T : Set ℂ) (k : Tan U) : Prop where
  uo : IsOpen U
  z0 : (0 : ℂ) ∈ U
  sub : Q ⊆ U
  tc : IsCompact T
  tq : T ⊆ Q
  good : ∀ᶠ h in 𝓝 k, Good U Q T h

section
variable {U Q T : Set ℂ} {k : Tan U}

lemma Ngd.qo (G : Ngd U Q T k) : IsOpen Q := by obtain ⟨⟨-, φ, -, h2, -⟩, -⟩ := G.good.self_of_nhds.ql; exact isOpen_unif h2

lemma Ngd.so (G : Ngd U Q T k) : IsOpen (cs (fn k) U Q) := G.good.self_of_nhds.ql.isOpen

/-- the sources are open, jointly in the map and the point -/
lemma Ngd.src_ev (G : Ngd U Q T k) {w : ℂ} (hw : w ∈ cs (fn k) U Q) : ∀ᶠ p : Tan U × ℂ in 𝓝 (k, w), p.2 ∈ cs (fn p.1) U Q := by
  have hG := G.good.self_of_nhds
  have hj := (iter_an G.uo k (z := w) 1 fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact (cs_subset _ _ _ hw).1).continuousAt
  have h1 := hj.eventually_mem (G.qo.mem_nhds (by simpa using hG.ql.mapsTo hw))
  filter_upwards [h1, continuousAt_fst.eventually G.good, continuousAt_snd.eventually_mem (G.so.mem_nhds hw)] with p p1 p2 p3
  exact p2.full _ (hG.sub (subset_closure p3)) (by simpa using p1)

/-- the orbits near an orbit in the source stay in the sources -/
lemma Ngd.orb_ev (G : Ngd U Q T k) {ι : Type*} {l : Filter ι} {H : ι → Tan U} {Z : ι → ℂ} {z : ℂ} {m : ℕ} (hH : Tendsto H l (𝓝 k)) (hZ : Tendsto Z l (𝓝 z)) (h : ∀ j ≤ m, (fn k)^[j] z ∈ cs (fn k) U Q) :
    ∀ᶠ i in l, ∀ j ≤ m, (fn (H i))^[j] (Z i) ∈ cs (fn (H i)) U Q := by
  refine (Set.finite_Iic m).eventually_all.2 fun j hj => ?_
  have h1 := (iter_an G.uo k (z := z) j fun i hi => (cs_subset _ _ _ (h i (hi.le.trans hj))).1).continuousAt.tendsto.comp (hH.prodMk_nhds hZ)
  exact (hH.prodMk_nhds h1).eventually (G.src_ev (h j hj))

theorem Ngd.stay_low (G : Ngd U Q T k) {C : Set ℂ} (hC : IsCompact C) {m : ℕ} (h : C ⊆ Stay (fn k) (cs (fn k) U Q) m) : ∀ᶠ h in 𝓝 k, C ⊆ Stay (fn h) (cs (fn h) U Q) m :=
  (tube hC (P := fun h z => z ∈ Stay (fn h) (cs (fn h) U Q) m) fun _ hz => G.orb_ev tendsto_fst tendsto_snd (h hz)).mono fun _ h _ hz => h _ hz

theorem Ngd.stay_up (G : Ngd U Q T k) {O : Set ℂ} (hO : IsOpen O) {m : ℕ} (hm : Stay (fn k) (cs (fn k) U Q) m ⊆ O) : ∀ᶠ h in 𝓝 k, Stay (fn h) (cs (fn h) U Q) (m + 1) ⊆ O := by
  by_contra hcon
  obtain ⟨h, hl, hs⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hcon).and_eventually G.good)
  have h3 : ∀ n, ∃ z ∈ Stay (fn (h n)) (cs (fn (h n)) U Q) (m + 1), z ∉ O := fun n => not_subset.1 (hs n).1
  choose z hz hzO using h3
  have hzT : ∀ n, ∀ j ≤ m + 1, (fn (h n))^[j] (z n) ∈ T := fun n j hj => (hs n).2.sub (subset_closure (hz n j hj))
  obtain ⟨w, hw, φ, hφ, hlim⟩ := G.tc.tendsto_subseq fun n => hzT n 0 (Nat.zero_le _)
  have hl' := hl.comp hφ.tendsto_atTop
  have key : ∀ j ≤ m + 1, (fn k)^[j] w ∈ T ∧ Tendsto (fun n => (fn (h (φ n)))^[j] (z (φ n))) atTop (𝓝 ((fn k)^[j] w)) := fun j => by
    induction j with
    | zero => exact fun _ => ⟨hw, hlim⟩
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have h4 := eval_lim G.uo hl' (G.sub (G.tq ih.1)) ih.2
      simp only [iterate_succ_apply']
      refine ⟨G.tc.isClosed.mem_of_tendsto h4 (.of_forall fun n => ?_), h4⟩
      have := hzT (φ n) (j + 1) hj
      rwa [iterate_succ_apply'] at this
  have hwK : w ∈ Stay (fn k) (cs (fn k) U Q) m := fun j hj => G.good.self_of_nhds.full _ (key j (by omega)).1 (by have := G.tq (key (j + 1) (by omega)).1; rwa [iterate_succ_apply'] at this)
  obtain ⟨n, hn⟩ := (hlim.eventually_mem (hO.mem_nhds (hm hwK))).exists
  exact hzO _ hn

end

/-! ## 2. The renormalization and the iterate -/

section
variable {V P S U Q T : Set ℂ} {q : ℕ} {h : Tan V}

lemma rop_sc (hB : Bornology.IsBounded U) (zU : (0 : ℂ) ∈ U) (oV : IsOpen V) (zV : (0 : ℂ) ∈ V) (hq : 0 < q) (H : Dop q U h) {z : ℂ} (hz : z ∈ closure U) : (fn h)^[q] (z / cf (fn h)^[q]) = fn (Rop q U h) z / cf (fn h)^[q] := by
  rw [rn_eq hB zU oV zV hq H z hz, nm, mul_div_cancel_left₀ _ H.1]

/-- the filled set of the renormalization is in the filled set of the map -/
lemma kf_up (hB : Bornology.IsBounded U) (zU : (0 : ℂ) ∈ U) (oV : IsOpen V) (zV : (0 : ℂ) ∈ V) (hq : 0 < q) (hcf : cf (fn h)^[q] ≠ 0) (horb : ∀ z ∈ closure U, ∀ j < q, (fn h)^[j] (z / cf (fn h)^[q]) ∈ cs (fn h) V P)
    {W : Set ℂ} (hW : W ⊆ U) {z : ℂ} (hz : z ∈ Kf (fn (Rop q U h)) W) : z / cf (fn h)^[q] ∈ Kf (fn h) (cs (fn h) V P) := by
  have H : Dop q U h := ⟨hcf, fun z hz j hj => (cs_subset _ _ _ (horb z hz j hj)).1⟩
  have key : ∀ m, ((fn h)^[q])^[m] (z / cf (fn h)^[q]) = (fn (Rop q U h))^[m] z / cf (fn h)^[q] := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply', ih, rop_sc hB zU oV zV hq H (subset_closure (hW (hz m))), iterate_succ_apply']
  intro n
  have e : (fn h)^[n] (z / cf (fn h)^[q]) = (fn h)^[n % q] (((fn h)^[q])^[n / q] (z / cf (fn h)^[q])) := by rw [← iterate_mul, ← iterate_add_apply, Nat.mod_add_div]
  rw [e, key]
  exact horb _ (subset_closure (hW (hz _))) _ (Nat.mod_lt _ hq)

/-- the restrictions of the iterate -/
lemma ren_ql (hB : Bornology.IsBounded U) (zU : (0 : ℂ) ∈ U) (oV : IsOpen V) (zV : (0 : ℂ) ∈ V) (hq : 0 < q) (H : Dop q U h) {W : Set ℂ} (hW : W ⊆ U) (hQ : QL (fn (Rop q U h)) W Q) (h0 : 0 ∈ Kf (fn (Rop q U h)) W) (n : ℕ) :
    QL (fn h)^[q] (pre (cf (fn h)^[q]) (Stay (fn (Rop q U h)) W (n + 1))) (pre (cf (fn h)^[q]) (Stay (fn (Rop q U h)) W n)) ∧
      Kf (fn h)^[q] (pre (cf (fn h)^[q]) (Stay (fn (Rop q U h)) W (n + 1))) = pre (cf (fn h)^[q]) (Kf (fn (Rop q U h)) W) ∧
      ∀ y : M, Cls y (fn (Rop q U h)) W → Cls y (fn h)^[q] (pre (cf (fn h)^[q]) (Stay (fn (Rop q U h)) W (n + 1))) := by
  set a := cf (fn h)^[q] with ha
  have ha0 : a ≠ 0 := H.1
  have he : EqOn (sc a (fn (Rop q U h))) (fn h)^[q] (pre a (Stay (fn (Rop q U h)) W (n + 1))) := fun z hz => by
    have h1 := rop_sc hB zU oV zV hq H (subset_closure (hW (hz 0 (Nat.zero_le _))))
    rw [iterate_zero_apply, ← ha, mul_div_cancel_left₀ _ ha0] at h1
    rw [h1, HC.sc, inv_mul_eq_div]
  have h2 := (stay_ql hQ h0 n).sc ha0
  refine ⟨h2.congr he, by rw [← Kf_congr he, Kf_sc ha0, kf_stay_eq], fun y hy => ?_⟩
  have h3 := Cls.sc ha0 (hy.transfer (kf_stay_eq _ _ (n + 1)) hQ.isOpen Kf_subset fun _ _ => rfl)
  exact h3.transfer (Kf_congr he).symm h2.isOpen Kf_subset he

end

/-! ## 3. The class -/

/-- the orbits of the points of a compact set under the maps `h n → k`, up to the scaling, are in an open set `O` if those of `k` are -/
lemma orb_cpt {V : Set ℂ} (oV : IsOpen V) {k : Tan V} {h : ℕ → Tan V} (hh : Tendsto h atTop (𝓝 k)) {a : ℕ → ℂ} {α : ℂ} (ha : Tendsto a atTop (𝓝 α)) (hα : α ≠ 0) {q : ℕ} {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O)
    (h1 : ∀ z ∈ K, ∀ j < q, (fn k)^[j] (z / α) ∈ V ∩ O) : ∃ O', IsOpen O' ∧ K ⊆ O' ∧ ∀ᶠ n in atTop, ∀ z ∈ O', ∀ j < q, (fn (h n))^[j] (z / a n) ∈ O :=
  joint_cpt (p := fun u : ℕ × ℂ => ∀ j < q, (fn (h u.1))^[j] (u.2 / a u.1) ∈ O) hK fun z hz => (Set.finite_Iio q).eventually_all.2 fun j hj => by
    have h2 : Tendsto (fun u : ℕ × ℂ => u.2 / a u.1) (atTop ×ˢ 𝓝 z) (𝓝 (z / α)) := tendsto_snd.div (ha.comp tendsto_fst) hα
    have h3 := (iter_an oV k (z := z / α) j fun i hi => (h1 z hz i (hi.trans hj)).1).continuousAt.tendsto.comp ((hh.comp tendsto_fst).prodMk_nhds h2)
    exact h3.eventually (hO.mem_nhds (h1 z hz j hj).2)

/-- **The class of a map from the class of its renormalization**, for all maps near `k` -/
theorem cls_up {V P S U Q T : Set ℂ} {k : Tan V} {w : List (𝕋).P} {i : (𝕋).P} {q : ℕ} (hqp : q = per 𝕋 w i) (Gk : Ngd V P S k) (hB : Bornology.IsBounded U) (G₁ : Ngd U Q T (Rop q U k)) {y₀ y₁ : M} (c₀ : Cls y₀ (fn k) (cs (fn k) V P))
    (c₁ : Cls y₁ (fn (Rop q U k)) (cs (fn (Rop q U k)) U Q)) (hq4 : y₁ ≠ Tun.q4) (hdyn : (y₀ : ℂ) = pt 𝕋 w i y₁) (hcf : cf (fn k)^[q] ≠ 0) (horb : ∀ z ∈ closure U, ∀ j < q, (fn k)^[j] (z / cf (fn k)^[q]) ∈ cs (fn k) V P) :
    ∀ᶠ h in 𝓝 k, ∀ y : M, Cls y (fn (Rop q U h)) (cs (fn (Rop q U h)) U Q) → ∃ z : M, Cls z (fn h) (cs (fn h) V P) ∧ (z : ℂ) = pt 𝕋 w i y := by
  have hq : 0 < q := by
    obtain ⟨s, s', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht w i
    rw [hqp]; exact Tn.npos P
  have D : Dop q U k := ⟨hcf, fun z hz j hj => (cs_subset _ _ _ (horb z hz j hj)).1⟩
  have ha₀ : Tendsto (fun h : Tan V => cf (fn h)^[q]) (𝓝 k) (𝓝 (cf (fn k)^[q])) := (cf_an Gk.uo k (D.crit G₁.z0)).continuousAt
  have hR₀ : Tendsto (Rop q U : Tan V → Tan U) (𝓝 k) (𝓝 (Rop q U k)) := (rn_diff G₁.uo hB G₁.z0 Gk.uo Gk.z0 hq D).continuousAt
  have e1 : ∀ᶠ h in 𝓝 k, ∀ z ∈ closure U, ∀ j < q, (fn h)^[j] (z / cf (fn h)^[q]) ∈ cs (fn h) V P := tube hB.isCompact_closure fun z hz => by
    have h1 := Gk.orb_ev (m := q - 1) (l := 𝓝 k ×ˢ 𝓝 z) tendsto_fst (tendsto_snd.div (ha₀.comp tendsto_fst) hcf) fun j hj => horb z hz j (by omega)
    exact h1.mono fun p hp j hj => hp j (by omega)
  by_contra hcon
  obtain ⟨h, hl, hs⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hcon).and_eventually (e1.and ((ha₀.eventually_ne hcf).and (Gk.good.and (hR₀.eventually G₁.good)))))
  have h3 : ∀ n, ∃ y : M, Cls y (fn (Rop q U (h n))) (cs (fn (Rop q U (h n))) U Q) ∧ ¬∃ z : M, Cls z (fn (h n)) (cs (fn (h n)) V P) ∧ (z : ℂ) = pt 𝕋 w i y := fun n => by
    have := (hs n).1; push Not at this ⊢; exact this
  choose y hy hne using h3
  have hcU : ∀ m : Tan U, cs (fn m) U Q ⊆ U := fun m z hz => (cs_subset _ _ _ hz).1
  have hcV : cs (fn k) V P ⊆ V := fun z hz => (cs_subset _ _ _ hz).1
  have hD : ∀ n, Dop q U (h n) := fun n => ⟨(hs n).2.2.1, fun z hz j hj => (cs_subset _ _ _ ((hs n).2.1 z hz j hj)).1⟩
  have h0 : ∀ n, 0 ∈ Kf (fn (h n)) (cs (fn (h n)) V P) := fun n => by
    have := kf_up hB G₁.z0 Gk.uo Gk.z0 hq (hs n).2.2.1 (hs n).2.1 (hcU _) (hy n).1
    rwa [zero_div] at this
  choose z hz using fun n => Lg.exists_cls (hs n).2.2.2.1.ql (h0 n)
  have hzl : Tendsto z atTop (𝓝 y₀) := tendsto_def.2 fun N hN => (hl.eventually (near_cls Gk.uo Gk.sub Gk.tc Gk.tq Gk.good c₀ hN)).mono fun n hn => hn _ (hz n)
  have ha := ha₀.comp hl
  have hR := hR₀.comp hl
  set a : ℕ → ℂ := fun n => cf (fn (h n))^[q] with had
  set α := cf (fn k)^[q] with hαd
  have ha : Tendsto a atTop (𝓝 α) := ha
  have ha0 : ∀ n, a n ≠ 0 := fun n => (hs n).2.2.1
  set W := cs (fn (Rop q U k)) U Q with hWd
  have hQ₁ : QL (fn (Rop q U k)) W Q := G₁.good.self_of_nhds.ql
  set K₁ := Kf (fn (Rop q U k)) W with hK₁
  have hKc : IsCompact K₁ := hQ₁.isCompact_Kf
  have hup : ∀ z ∈ K₁, z / α ∈ Kf (fn k) (cs (fn k) V P) := fun z hz => kf_up hB G₁.z0 Gk.uo Gk.z0 hq hcf horb (hcU _) hz
  have hKα : IsCompact (pre α K₁) := by
    have := (ren_ql hB G₁.z0 Gk.uo Gk.z0 hq D (hcU _) hQ₁ c₁.1 0)
    rw [← this.2.1]; exact this.1.isCompact_Kf
  refine absurd (copy_lim w i hq4 (g := fun n => fn (h n)) (g₀ := fn k) (X := fun n => cs (fn (h n)) V P) (Y := fun _ => P) (X₀ := cs (fn k) V P) (Y₀ := P) (z := z) (x := y) hdyn (fun n => (hs n).2.2.2.1.ql) hz Gk.good.self_of_nhds.ql c₀.1 hzl
    (fun C hC hCc => ⟨?_, ?_⟩) fun O hO hKO => ?_).exists ?_
  · refine (hl.eventually (Gk.stay_low hCc (m := 0) fun z hz j hj => ?_)).mono fun n hn z hz => hn hz 0 le_rfl
    rw [Nat.le_zero.1 hj]; exact hC hz
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hl ε hε] with n hn z hz
    rw [dist_comm, dist_eq_norm]
    exact (fn_sub_le _ _ (subset_closure (hcV (hC hz)))).trans_lt (by rwa [← dist_eq_norm])
  · rw [← hqp]
    have h1 : ∀ z ∈ K₁, ∀ j < q, (fn k)^[j] (z / α) ∈ V ∩ O := fun z hz j _ => ⟨hcV (hup z hz j), hKO (kf_iter (hup z hz) j)⟩
    obtain ⟨O₁, a1, a2, a3⟩ := orb_cpt Gk.uo (h := fun _ => k) tendsto_const_nhds (a := fun _ => α) tendsto_const_nhds hcf hKc hO h1
    obtain ⟨O₂, b1, b2, b3⟩ := orb_cpt Gk.uo hl ha hcf hKc hO h1
    have a3 := a3.exists.choose_spec
    obtain ⟨n, hn⟩ := stay_small hQ₁ (a1.inter b1) (subset_inter a2 b2)
    have hn := hn n le_rfl
    obtain ⟨p1, p2, p3⟩ := ren_ql hB G₁.z0 Gk.uo Gk.z0 hq D (hcU _) hQ₁ c₁.1 n
    have so : IsOpen (Stay (fn (Rop q U k)) W (n + 2)) := (stay_ql hQ₁ c₁.1 (n + 1)).isOpen
    obtain ⟨C, c1, c2, c3⟩ := exists_compact_between hKc so (kf_stay (n + 2))
    obtain ⟨O₀, d1, d2, d3⟩ := joint_cpt (p := fun u : ℕ × ℂ => a u.1 * u.2 ∈ interior C) hKα fun z hz =>
      ((ha.comp tendsto_fst).mul tendsto_snd : Tendsto (fun u : ℕ × ℂ => a u.1 * u.2) (atTop ×ˢ 𝓝 z) (𝓝 (α * z))).eventually (isOpen_interior.mem_nhds (c2 hz))
    refine ⟨_, _, fun m => pre (a m) (Stay (fn (Rop q U (h m))) (cs (fn (Rop q U (h m))) U Q) (n + 2)), fun m => pre (a m) (Stay (fn (Rop q U (h m))) (cs (fn (Rop q U (h m))) U Q) (n + 1)), O₀,
      p1, (p3 y₁ c₁).1, (p3 y₁ c₁).2.1, fun z hz => ?_, fun z hz j hj => ?_, d1, by rw [p2]; exact d2, ?_, fun O' o1 o2 => ?_⟩
    · have := a3 (α * z) (hn hz).1 0 hq
      rwa [mul_div_cancel_left₀ _ hcf] at this
    · have := a3 (α * z) (hn (stay_mono (Nat.le_succ _) hz)).1 j hj
      rwa [mul_div_cancel_left₀ _ hcf] at this
    · filter_upwards [b3, d3, hR.eventually (G₁.stay_up (a1.inter b1) hn), hR.eventually (G₁.stay_low c1 c3)] with m m1 m2 m3 m4
      obtain ⟨r1, r2, r3⟩ := ren_ql hB G₁.z0 Gk.uo Gk.z0 hq (hD m) (hcU _) (hs m).2.2.2.2.ql (hy m).1 (n + 1)
      refine ⟨r1, r3 _ (hy m), fun z hz => ?_, fun z hz j hj => ?_, fun z hz => m4 (interior_subset (m2 z hz))⟩
      · have := m1 (a m * z) (m3 hz).2 0 hq
        rwa [mul_div_cancel_left₀ _ (ha0 m)] at this
      · have := m1 (a m * z) (m3 (stay_mono (Nat.le_succ _) hz)).2 j hj
        rwa [mul_div_cancel_left₀ _ (ha0 m)] at this
    · rw [p2] at o2
      obtain ⟨O₃, f1, f2, f3⟩ := joint_cpt (p := fun u : ℕ × ℂ => u.2 / a u.1 ∈ O') hKc fun z hz => by
        have h5 : Tendsto (fun u : ℕ × ℂ => u.2 / a u.1) (atTop ×ˢ 𝓝 z) (𝓝 (z / α)) := tendsto_snd.div (ha.comp tendsto_fst) hcf
        refine h5.eventually (o1.mem_nhds (o2 ?_))
        show α * (z / α) ∈ K₁
        rwa [mul_div_cancel₀ _ hcf]
      filter_upwards [f3, hR.eventually (kf_near G₁.uo G₁.sub G₁.tc G₁.tq G₁.good f1 f2)] with m m1 m2
      rw [(ren_ql hB G₁.z0 Gk.uo Gk.z0 hq (hD m) (hcU _) (hs m).2.2.2.2.ql (hy m).1 (n + 1)).2.1]
      intro z hz
      have := m1 _ (m2 hz)
      rwa [mul_div_cancel_left₀ _ (ha0 m)] at this
  · rintro ⟨n, hn⟩
    exact hne n ⟨z n, hz n, hn⟩

/-! ## 4. Curves -/

lemma Curve.gd {y₀ : M} {g : ℂ → ℂ} {V V' P : Set ℂ} {u : ℂ → Tan V} (C : Curve y₀ g V' P u) (zV : (0 : ℂ) ∈ V) : ∃ S, Ngd V P S (u 0) := by
  obtain ⟨S, h1, h2, h3⟩ := C.good
  exact ⟨S, C.uo, zV, C.sub, h1, h2, h3⟩

/-- **the renormalizations of the maps of a curve are a curve, with the same parameters**: if the renormalization of `u t` has the class `y`, then `u t` has the class `pt w i y` -/
theorem Curve.ren {y₀ y₁ : M} {g : ℂ → ℂ} {V V' P U Q T : Set ℂ} {u : ℂ → Tan V} {w : List (𝕋).P} {i : (𝕋).P} {q : ℕ} (C : Curve y₀ g V' P u) (zV : (0 : ℂ) ∈ V) (hqp : q = per 𝕋 w i) (hB : Bornology.IsBounded U) (G₁ : Ngd U Q T (Rop q U (u 0)))
    (c₁ : Cls y₁ (fn (Rop q U (u 0))) (cs (fn (Rop q U (u 0))) U Q)) (hq4 : y₁ ≠ Tun.q4) (hdyn : (y₀ : ℂ) = pt 𝕋 w i y₁) (hcf : cf (fn (u 0))^[q] ≠ 0) (horb : ∀ z ∈ closure U, ∀ j < q, (fn (u 0))^[j] (z / cf (fn (u 0))^[q]) ∈ cs (fn (u 0)) V P) :
    Curve y₁ (fn (Rop q U (u 0))) (cs (fn (Rop q U (u 0))) U Q) Q (fun t => (Rop q U (u t) : Tan U)) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ y : M, mrk Q (fun t => (Rop q U (u t) : Tan U)) t y → ∃ z : M, mrk P u t z ∧ (z : ℂ) = pt 𝕋 w i y := by
  obtain ⟨S, Gk⟩ := C.gd zV
  have hq : 0 < q := by
    obtain ⟨s, s', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht w i
    rw [hqp]; exact Tn.npos P
  have D : Dop q U (u 0) := ⟨hcf, fun z hz j hj => (cs_subset _ _ _ (horb z hz j hj)).1⟩
  have key := C.cont.eventually (cls_up hqp Gk hB G₁ C.cls c₁ hq4 hdyn hcf horb)
  refine ⟨⟨G₁.uo, G₁.sub, ?_, ⟨T, G₁.tc, G₁.tq, G₁.good⟩, fun _ _ => rfl, rfl, c₁, ?_⟩, key⟩
  · filter_upwards [C.diff, C.cont.eventually (dn_open Gk.uo hB G₁.z0 D)] with t t1 t2
    exact (rn_diff G₁.uo hB G₁.z0 Gk.uo Gk.z0 hq t2).comp t t1
  · have k1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), _ := continuousAt_fst.eventually key
    have k2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), _ := continuousAt_snd.eventually key
    filter_upwards [k1, k2, C.inj] with p p1 p2 p3 y hy h1 h2
    obtain ⟨z, z1, z2⟩ := p1 y h1
    obtain ⟨z', z1', z2'⟩ := p2 y h2
    obtain rfl : z = z' := Subtype.ext (z2.trans z2'.symm)
    refine p3 z ?_ z1 z1'
    have : z = (𝕋).comp (w ++ [i]) y := Subtype.ext z2
    rw [this]; exact idx_comp _ hy

end MLC.Ar
