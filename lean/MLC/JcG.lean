module

public import MLC.JcF
public import MLC.MxG
public import MLC.MxI
public import MLC.RgG

@[expose] public section

/-! # The Julia set is locally connected if there are infinitely many primitive levels

[Jas26a, Corollary 1.5], by `Levels.lc`. At a primitive level `n` there are disks `V' ⋐ V` around the little set, of bounded shape, and `V` meets no `f^i(V')`, `0 < i < n` (`Mx.prim_rec`, [Jas26a, Proposition 6.1]).
* `Dk c n r φ V V'`: such a level with a chart `φ` of `V`; `exists_dk`: they exist, with one `r < 1` for all;
* **`julia_lc_prim`, `julia_locallyConnected_prim`: [Jas26a, Corollary 1.5]**. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Jc
open MLC.HC MLC.LitRen
open MLC.Tun (Po Co Kn)
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-- a primitive level with its disks and a chart; `β` is the shape constant -/
structure Dk (c : ℂ) (n : ℕ) (β r : ℝ) (φ : ℂ → ℂ) (V V' : Set ℂ) : Prop where
  two : 2 ≤ n
  op : IsOpen V'
  cl : closure V' ⊆ V
  sub8 : V ⊆ ball 0 8
  img : (f c)^[n] '' V' = V
  disj : ∀ i, 1 ≤ i → i < n → Disjoint ((f c)^[i] '' V') V
  kn : Kn c n = Kf (f c)^[n] V'
  zero : (0 : ℂ) ∈ Kn c n
  nbhd : ∀ z ∈ Kn c n, ball z (β * diam (Kn c n)) ⊆ V'
  chart : ∃ a, Unif φ V a
  sub : Kn c n ⊆ φ '' closedBall 0 r
  pet : ∃ v Q, Rg.Pet c n v Q
  cut : ∀ x : fill c, (∀ v, (f c)^[n] v = v → ∀ j, (f c)^[j] x ≠ v) → (x : ℂ) ∈ Kn c n → ∀ w ∈ fib x, (w : ℂ) ∈ Kn c n

theorem exists_dk : ∃ β > 0, ∃ r < 1, ∀ {n : ℕ} {t t' : ℝ} {ρ c : ℂ}, c ∈ M → Po n t t' ρ → ¬ SameOrb t t' → c ∈ Co n t t' ρ → c ≠ ρ → ∃ φ V V', Dk c n β r φ V V' := by
  obtain ⟨m₀, h1, β, h2, D, hD, h3⟩ := Mx.prim_rec
  obtain ⟨r, hr, hsh⟩ := chart_shape (D := D) h2
  refine ⟨β, h2, r, hr, fun {n t t' ρ c} hcM P hs hc hne => ?_⟩
  obtain ⟨V, V', R⟩ := h3 P hs hc
  have hn2 := P.two_le
  have hn : 0 < n := by omega
  obtain ⟨y, C, -⟩ := Tn.sector P hcM ((Tn.co_iff P hcM hne).1 hc).1
  obtain ⟨y', Q, L⟩ := Rg.exists_lv P hc hne C.land
  have T := Rg.exists_pet P hc hne L
  have hK0 := T.zero
  have hn0 : (f c)^[n] 0 ∈ Kn c n := by
    have := T.cyc; rw [← this]; exact mem_image_of_mem _ hK0
  have hz : MLC.Thurston.z c n ∈ Kn c n := hn0
  have A := Primitive.adm_pseudo Fbr.base.riemann hn (Pseudo.adm_of_recovered hn h2.le R hK0 hz)
  have hKV : Kn c n ⊆ V' := fun w hw => R.nbhd (by
    change infDist w _ ≤ _
    rw [infDist_zero_of_mem hw]; exact mul_nonneg h2.le diam_nonneg)
  have hKKf : Kn c n ⊆ Kf (f c)^[n] V' := fun w hw k => hKV (by
    induction k with
    | zero => exact hw
    | succ k ih => rw [iterate_succ_apply', ← T.cyc]; exact mem_image_of_mem _ ih)
  have h0K := hKKf hK0
  have hKc : IsConnected (Kf (f c)^[n] V') := ⟨⟨0, h0K⟩, McL.QE.conn A.ql (Pseudo.f_iter_diff c n).continuous (Pseudo.isOpenMap_iter c n) h0K⟩
  have hql : QL (f c)^[n] V' V := A.ql
  obtain ⟨-, φ, -, hφ, -⟩ := hql.1
  -- the little set is more than a point
  have hd : 0 < diam (Kn c n) := by
    by_contra hcon
    have h5 : diam (Kn c n) = 0 := le_antisymm (not_lt.1 hcon) diam_nonneg
    have h7 := R.diam_le
    rw [h5, mul_zero] at h7
    have h8 : V.Subsingleton := fun a ha b hb => dist_le_zero.1 ((dist_le_diam_of_mem (isBounded_ball.subset R.sub8) ha hb).trans h7)
    exact infinite_of_mem_nhds (0 : ℂ) (R.disk'.1.mem_nhds (hKV hK0)) (h8.anti (subset_closure.trans R.sub)).finite
  have hnb : ∀ z ∈ Kn c n, ball z (β * diam (Kn c n)) ⊆ V' := fun z hz w hw => R.nbhd (by
    change infDist w _ ≤ _
    exact (infDist_le_dist_of_mem hz).trans (mem_ball.1 hw).le)
  have hV'V : V' ⊆ V := subset_closure.trans R.sub
  exact ⟨φ, V, V', hn2, R.disk'.1, R.sub, R.sub8, R.proper.image, R.disj, Tn.kn_of hn hql h0K hKc, hK0, hnb, ⟨_, hφ⟩,
    hsh φ V _ _ _ hφ hd T.conn.isPreconnected hn0 (hKV.trans hV'V) (fun z hz => (hnb z hz).trans hV'V) fun w hw => by
      rw [mem_closedBall]
      exact (dist_le_diam_of_mem (isBounded_ball.subset R.sub8) hw (hV'V (hKV hn0))).trans R.diam_le,
    ⟨_, Q, T⟩, fun x hx hxK => cut_gen hcM P hc hne hx hxK⟩

/-- an inner little set is in the outer one -/
lemma kn_anti {c : ℂ} (hcM : c ∈ M) {n m : ℕ} {t t' s s' : ℝ} {ρ σ : ℂ} (P : Po n t t' ρ) (hc : c ∈ Co n t t' ρ) (hne : c ≠ ρ) (P' : Po m s s' σ) (hc' : c ∈ Co m s s' σ) (hne' : c ≠ σ) (h : n < m) : Kn c m ⊆ Kn c n := by
  obtain ⟨y, C, -⟩ := Tn.sector P hcM ((Tn.co_iff P hcM hne).1 hc).1
  obtain ⟨v, C', -⟩ := Tn.sector P' hcM ((Tn.co_iff P' hcM hne').1 hc').1
  obtain ⟨y', Q, L⟩ := Rg.exists_lv P hc hne C.land
  obtain ⟨v', Q', L'⟩ := Rg.exists_lv P' hc' hne' C'.land
  rw [(Rg.exists_pet P hc hne L).pre, (Rg.exists_pet P' hc' hne' L').pre]
  exact preimage_mono (L.K_sub L' h).1

/-- **[Jas26a, Corollary 1.5]: the filled Julia set of an infinitely renormalizable quadratic polynomial with infinitely many primitive levels is locally connected.** `Po n t t' ρ`, `c ∈ Co n t t' ρ`: `c` is in the small copy of period `n` with root `ρ` and characteristic angles `t, t'`; the copy is primitive if `t, t'` are not in one orbit of the doubling map. -/
theorem julia_lc_prim {c : ℂ} (hcM : c ∈ M) (hR : (renPeriods c).Infinite) (hP : {n : ℕ | ∃ t t' ρ, Po n t t' ρ ∧ ¬ SameOrb t t' ∧ c ∈ Co n t t' ρ}.Infinite) : LocallyConnectedSpace (fill c) := by
  classical
  obtain ⟨β, hβ, r, hr, hdk⟩ := exists_dk
  have hrep := (Fbr.mcM81 hR).1
  have : Infinite {n : ℕ | ∃ t t' ρ, Po n t t' ρ ∧ ¬ SameOrb t t' ∧ c ∈ Co n t t' ρ} := hP.to_subtype
  set o := Nat.Subtype.orderIsoOfNat {n : ℕ | ∃ t t' ρ, Po n t t' ρ ∧ ¬ SameOrb t t' ∧ c ∈ Co n t t' ρ}
  set e : ℕ → ℕ := fun j => o j
  have he : StrictMono e := fun i j h => o.strictMono h
  have hmem : ∀ j, ∃ t t' ρ, Po (e j) t t' ρ ∧ ¬ SameOrb t t' ∧ c ∈ Co (e j) t t' ρ := fun j => (o j).2
  choose t t' ρ P hs hc using hmem
  have hne : ∀ j, c ≠ ρ j := fun j => Ck.not_root (P j) hrep
  choose φ V V' H using fun j => hdk hcM (P j) (hs j) (hc j) (hne j)
  have hanti : ∀ {i j}, i < j → Kn c (e j) ⊆ Kn c (e i) := fun h => kn_anti hcM (P _) (hc _) (hne _) (P _) (hc _) (hne _) (he h)
  have hpos : ∀ j, 0 < e j := fun j => by have := (H j).two; omega
  have hcyc : ∀ j, (f c)^[e j] '' Kn c (e j) = Kn c (e j) := fun j => by obtain ⟨v, Q, T⟩ := (H j).pet; exact T.cyc
  have hKV : ∀ j, Kn c (e j) ⊆ V' j := fun j => by rw [(H j).kn]; exact fun z hz => hz 0
  have hKmul : ∀ j m, (f c)^[e j * m] '' Kn c (e j) = Kn c (e j) := fun j m => by
    induction m with
    | zero => simp
    | succ m ih => rw [mul_add, mul_one, iterate_add, image_comp, hcyc, ih]
  -- the cycle of a little set
  have hmod : ∀ j m, (f c)^[m % e j] '' Kn c (e j) = (f c)^[m] '' Kn c (e j) := fun j m => by
    conv_rhs => rw [← Nat.mod_add_div m (e j), iterate_add, image_comp, hKmul]
  have hsub : ∀ j, Pc c ⊆ ⋃ i ∈ Finset.range (e j), (f c)^[i] '' Kn c (e j) := fun j => by
    refine closure_minimal ?_ ((Finset.range (e j)).finite_toSet.isClosed_biUnion fun i _ => ?_)
    · rintro _ ⟨m, rfl⟩
      refine mem_iUnion₂.2 ⟨m % e j, Finset.mem_range.2 (Nat.mod_lt _ (hpos j)), ?_⟩
      rw [hmod]; exact mem_image_of_mem _ (H j).zero
    · obtain ⟨v, Q, T⟩ := (H j).pet; exact (T.cpt_i i).isClosed
  have hnear : ∀ j, ∀ z ∈ Pc c, z ∈ V j → z ∈ Kn c (e j) := fun j z hz hzV => by
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hsub j hz)
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simpa using hzi
    · exact absurd hzV (disjoint_left.1 ((H j).disj i h0 (Finset.mem_range.1 hi)) (image_mono (hKV j) hzi))
  have hint : interior (fill c) = ∅ := by
    have hI := Wr.infRen_of (c := ⟨c, hcM⟩) Ck.out.ren hR
    obtain ⟨l, hl⟩ := hI.exists_itin
    exact Pc.no_interior_infRen (c := ⟨c, hcM⟩) (Ar.itin_frontier hl) hI
  have L : Levels c (fun j => Kn c (e j)) (fun j => e j) φ 8 r := {
    mem := hcM
    int := hint
    lt := hr
    pos := hpos
    cpt := fun j => by obtain ⟨v, Q, T⟩ := (H j).pet; exact T.cpt
    conn := fun j => by obtain ⟨v, Q, T⟩ := (H j).pet; exact T.conn.isPreconnected
    anti := fun i j h => by
      rcases h.eq_or_lt with rfl | h
      · exact Subset.rfl
      · exact hanti h
    zero := fun j => (H j).zero
    neg := fun j z hz => by obtain ⟨v, Q, T⟩ := (H j).pet; exact T.neg hz
    img := hcyc
    point := fun z hz => by
      by_contra hz0
      -- a disk in the filled Julia set
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have h1 : ball (0 : ℂ) (β * ‖z‖) ⊆ fill c := fun w hw => by
        have h2 : ∀ j, w ∈ V' j := fun j => (H j).nbhd 0 (H j).zero (ball_subset_ball (by
          obtain ⟨v, Q, T⟩ := (H j).pet
          have := dist_le_diam_of_mem T.cpt.isBounded (hz j) (H j).zero
          rw [dist_zero_right] at this
          gcongr) hw)
        refine (isBounded_closedBall (x := (0 : ℂ)) (r := max 8 (‖c‖ + 2))).subset ?_
        rintro _ ⟨m, rfl⟩
        rw [mem_closedBall_zero_iff]
        refine bdd_of_often (fun N => ⟨e N, he.id_le N, ?_⟩) m
        exact (mem_ball_zero_iff.1 ((H N).sub8 ((H N).img ▸ mem_image_of_mem _ (h2 N)))).le
      have h3 := interior_maximal h1 isOpen_ball (mem_ball_self (by positivity))
      rw [hint] at h3
      exact h3
    diff := fun j => by obtain ⟨a, h⟩ := (H j).chart; exact h.diff
    inj := fun j => by obtain ⟨a, h⟩ := (H j).chart; exact h.inj
    bd := fun j z hz => by
      obtain ⟨a, h⟩ := (H j).chart
      exact (mem_ball_zero_iff.1 ((H j).sub8 (h.image ▸ mem_image_of_mem _ hz))).le
    sub := fun j => (H j).sub
    unb := fun j m hm => by
      obtain ⟨a, h⟩ := (H j).chart
      rw [h.image] at hm
      by_contra hcon
      have h1 : 0 < m % e j := Nat.pos_of_ne_zero fun h => hcon (Nat.dvd_of_mod_eq_zero h)
      have h2 : (f c)^[m] 0 ∈ (f c)^[m % e j] '' Kn c (e j) := by rw [hmod]; exact mem_image_of_mem _ (H j).zero
      exact disjoint_left.1 ((H j).disj _ h1 (Nat.mod_lt _ (hpos j))) (image_mono (hKV j) h2) hm
    cut := fun j x hx hxK => by
      refine (H j).cut x (fun v hv s hsv => ?_) hxK
      -- the orbit would meet the next little set in a point of smaller period
      obtain ⟨u, hu⟩ := hx (j + 1)
      have hlt : e j < e (j + 1) := he (Nat.lt_succ_self j)
      have h1 : (f c)^[e (j + 1) * s + u] x ∈ Kn c (e (j + 1)) := by
        rw [iterate_add_apply, ← hKmul (j + 1) s]; exact mem_image_of_mem _ hu
      have h2 : s ≤ e (j + 1) * s := Nat.le_mul_of_pos_left s (hpos _)
      obtain ⟨i, hi⟩ : ∃ i, e (j + 1) * s + u = i + s := ⟨e (j + 1) * s + u - s, by omega⟩
      rw [hi, iterate_add_apply, hsv] at h1
      have h3 : (f c)^[e j] ((f c)^[i] v) = (f c)^[i] v := by rw [← iterate_add_apply, add_comm, iterate_add_apply, hv]
      exact disjoint_left.1 ((H (j + 1)).disj (e j) (hpos j) hlt) ⟨_, hKV _ h1, h3⟩ ((subset_closure.trans (H (j + 1)).cl) (hKV _ h1))
    land := fun z hz j => by
      obtain ⟨i, hi, v, hv, hvz⟩ := mem_iUnion₂.1 (hsub j hz)
      have hi' := Finset.mem_range.1 hi
      refine ⟨e j - i, ?_⟩
      rw [← hvz, ← iterate_add_apply, Nat.sub_add_cancel hi'.le]
      show _ ∈ Kn c (e j)
      rw [← hcyc j]; exact mem_image_of_mem _ hv
    trap := fun j => by
      have hcont : Continuous (f c)^[e j] := (Pseudo.f_iter_diff c _).continuous
      refine ⟨V' j ∩ (f c)^[e j] ⁻¹' V' j, (closure (V' j))ᶜ, (H j).op.inter ((H j).op.preimage hcont), isClosed_closure.isOpen_compl, fun z hz => ?_, fun z hz => ?_, fun z hz h => h (subset_closure hz.2), fun z hz => ?_⟩
      · by_cases h : z ∈ closure (V' j)
        · have h1 := hnear j z hz ((H j).cl h)
          exact .inl ⟨hKV j h1, hKV j (by rw [← hcyc j]; exact mem_image_of_mem _ h1)⟩
        · exact .inr h
      · exact ⟨hKV j hz, hKV j (by rw [← hcyc j]; exact mem_image_of_mem _ hz)⟩
      · show z ∈ Kn c (e j)
        rw [(H j).kn]; exact fun n => (hz n).1 }
  exact L.lc

/-- the same for the Julia set as a subset of the plane, which is the boundary of the filled Julia set -/
theorem julia_locallyConnected_prim {c : ℂ} (hcM : c ∈ M) (hR : (renPeriods c).Infinite) (hP : {n : ℕ | ∃ t t' ρ, Po n t t' ρ ∧ ¬ SameOrb t t' ∧ c ∈ Co n t t' ρ}.Infinite) :
    LocallyConnectedSpace (frontier {z : ℂ | Bornology.IsBounded (range fun n : ℕ => (fun w => w ^ 2 + c)^[n] z)}) := by
  have hI := Wr.infRen_of (c := ⟨c, hcM⟩) Ck.out.ren hR
  obtain ⟨l, hl⟩ := hI.exists_itin
  have e : frontier (fill c) = fill c := by
    rw [(Tn.fill_compact hcM).isClosed.frontier_eq, Pc.no_interior_infRen (c := ⟨c, hcM⟩) (Ar.itin_frontier hl) hI, sdiff_empty]
  have h := julia_lc_prim hcM hR hP
  rw [← e] at h
  exact h

end MLC.Jc
