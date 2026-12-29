module

public import MLC.JcA
public import MLC.JcB
public import MLC.TnOC
public import MLC.Wr5E
public import MLC.TnJA
public import MLC.LitRenA
public import MLC.NcH

@[expose] public section

/-! # Local connectivity from shrinking levels

`notes-review/Julia-lc-plan.md`, section 2, (D) and (E). `K = fill c` is the filled Julia set, as a space of its own.
* `core`: the fibre of `x` is a point if there are late times at which its image lies well inside a disk along which the inverse branch exists;
* `Levels c K p φ R r`: what is needed of a sequence of little sets `K l` with charts `φ l`;
* `Levels.land`: the fibre is a point if the orbit meets all `K l`;
* `Levels.limit`: otherwise the orbit has a limit point off the closure of the orbit of `0`;
* **`Levels.lc`: `K` is locally connected.** -/

open Set Filter Topology Metric Complex Function

namespace MLC.Jc
open MLC.Prim (fill)

variable {c : ℂ}

lemma fill_f {z : ℂ} (hz : z ∈ fill c) : f c z ∈ fill c := by
  have hz' : Bornology.IsBounded (range fun n : ℕ => (f c)^[n] z) := hz
  refine hz'.subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, iterate_succ_apply _ _ _⟩

/-- the polynomial on its filled Julia set -/
def F (c : ℂ) (x : fill c) : fill c := ⟨f c x, fill_f x.2⟩

lemma F_iter (n : ℕ) (x : fill c) : (((F c)^[n] x : fill c) : ℂ) = (f c)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl

lemma f_cont : Continuous (f c) := by unfold f; fun_prop

lemma F_cont : Continuous (F c) := (f_cont.comp continuous_subtype_val).subtype_mk _

lemma f_fin (y : ℂ) : (f c ⁻¹' {y}).Finite := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = y - c := ⟨(y - c) ^ (1 / 2 : ℂ), by rw [← cpow_nat_mul]; norm_num⟩
  refine (toFinite {s, -s}).subset fun z hz => ?_
  have h : z ^ 2 + c = y := hz
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hs, ← h]; ring)

lemma F_fin (y : fill c) : (F c ⁻¹' {y}).Finite := by
  refine ((f_fin (c := c) y).preimage Subtype.val_injective.injOn).subset fun z hz => ?_
  have h : F c z = y := hz
  show f c z = y
  rw [← h]; rfl

lemma fib_iter {x y : fill c} (h : y ∈ fib x) (n : ℕ) : (F c)^[n] y ∈ fib ((F c)^[n] x) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply']; exact fib_map F_cont F_fin ih

lemma iter_fin (n : ℕ) (y : ℂ) : ((f c)^[n] ⁻¹' {y}).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ, preimage_comp]
    exact ih.preimage' fun b _ => f_fin b

/-- the component of the fibre, in the plane -/
noncomputable def Yc (x : fill c) : Set ℂ := Subtype.val '' connectedComponentIn (fib x) x

lemma yc_conn (x : fill c) : IsPreconnected (Yc x) := isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn

lemma yc_self (x : fill c) : (x : ℂ) ∈ Yc x := ⟨x, mem_connectedComponentIn (mem_fib_self x), rfl⟩

lemma yc_iter {x : fill c} {y : ℂ} (hy : y ∈ Yc x) (n : ℕ) : ∃ z ∈ fib ((F c)^[n] x), (z : ℂ) = (f c)^[n] y := by
  obtain ⟨y, h, rfl⟩ := hy
  exact ⟨_, fib_iter (connectedComponentIn_subset _ _ h) n, F_iter n y⟩

lemma fib_of_yc (hM : c ∈ M) {x : fill c} (h : ∀ y ∈ Yc x, y = x) : ∀ y ∈ fib x, y = x := fun y hy => by
  have : CompactSpace (fill c) := isCompact_iff_compactSpace.1 (Tn.fill_compact hM)
  by_contra hne
  obtain ⟨z, hz, hzx⟩ := fib_comp hy hne
  exact hzx (Subtype.ext (h z ⟨z, hz, rfl⟩))

/-- **a fibre is a point if its images lie well inside disks with inverse branches** -/
theorem core (hM : c ∈ M) (hi : interior (fill c) = ∅) {R r : ℝ} (hr : r < 1) {x : fill c}
    (H : ∀ N, ∃ t, N ≤ t ∧ ∃ (k : ℂ → ℂ) (s₀ : ℂ), DifferentiableOn ℂ k (ball 0 1) ∧ InjOn k (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖k z‖ ≤ R) ∧ s₀ ∈ closedBall (0 : ℂ) r ∧ (f c)^[t] x = k s₀ ∧
      (∀ i < t, ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) → (∀ u ∈ ball (0 : ℂ) 1, (f c)^[i] (G u) = k u) → G s₀ = (f c)^[t - i] x → ∀ u ∈ ball (0 : ℂ) 1, G u ≠ c) ∧
      ∀ y ∈ Yc x, (f c)^[t] y ∈ k '' closedBall 0 r) : ∀ y ∈ fib x, y = x := by
  refine fib_of_yc hM fun y hy => ?_
  by_contra hne
  obtain ⟨N, hN⟩ := shrink (c := c) (R := R) hi hr (norm_pos_iff.2 (sub_ne_zero.2 hne))
  obtain ⟨t, ht, k, s₀, h1, h2, h3, h4, h5, h6, h7⟩ := H N
  have hs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  obtain ⟨G, g1, g2, g3⟩ := branch_at c h1 (hs h4) t x h5 h6
  obtain ⟨u, hu, rfl⟩ := sub_branch h2 g1 g2 (isCompact_closedBall _ _) hs (yc_conn x) h7 h4 (by rw [g3]; exact yc_self x) hy
  have := hN t ht G g1 (fun a ha b hb h => h2 ha hb (by rw [← g2 a ha, ← g2 b hb, h])) (fun z hz => by rw [g2 z hz]; exact h3 z hz) u hu s₀ h4
  rw [g3] at this
  exact lt_irrefl _ this

/-- the closure of the orbit of `0` -/
noncomputable def Pc (c : ℂ) : Set ℂ := closure (range fun n : ℕ => (f c)^[n] 0)

/-- little sets `K l` of periods `p l` around `0`, with charts `φ l` that contain them well inside -/
structure Levels (c : ℂ) (K : ℕ → Set ℂ) (p : ℕ → ℕ) (φ : ℕ → ℂ → ℂ) (R r : ℝ) : Prop where
  mem : c ∈ M
  int : interior (fill c) = ∅
  lt : r < 1
  pos : ∀ l, 0 < p l
  cpt : ∀ l, IsCompact (K l)
  conn : ∀ l, IsPreconnected (K l)
  anti : Antitone K
  zero : ∀ l, (0 : ℂ) ∈ K l
  neg : ∀ l, ∀ z ∈ K l, -z ∈ K l
  img : ∀ l, (f c)^[p l] '' K l = K l
  point : ∀ z, (∀ l, z ∈ K l) → z = 0
  diff : ∀ l, DifferentiableOn ℂ (φ l) (ball 0 1)
  inj : ∀ l, InjOn (φ l) (ball 0 1)
  bd : ∀ l, ∀ z ∈ ball (0 : ℂ) 1, ‖φ l z‖ ≤ R
  sub : ∀ l, K l ⊆ φ l '' closedBall 0 r
  /-- the orbit of `0` returns to the chart at multiples of the period only -/
  unb : ∀ l n, (f c)^[n] 0 ∈ φ l '' ball 0 1 → p l ∣ n
  /-- finite cuts around the little sets, for points whose orbit meets all of them -/
  cut : ∀ (l : ℕ) (x : fill c), (∀ m, ∃ t, (f c)^[t] x ∈ K m) → (x : ℂ) ∈ K l → ∀ y ∈ fib x, (y : ℂ) ∈ K l
  /-- the orbit of `0` accumulates at points that land in the little sets -/
  land : ∀ z ∈ Pc c, ∀ l, ∃ t, (f c)^[t] z ∈ K l
  /-- near the closure of the orbit of `0`, what comes close to `K l` stays there -/
  trap : ∀ l, ∃ O E : Set ℂ, IsOpen O ∧ IsOpen E ∧ Pc c ⊆ O ∪ E ∧ K l ⊆ O ∧ (∀ z ∈ O, (f c)^[p l] z ∉ E) ∧ ∀ z, (∀ n, ((f c)^[p l])^[n] z ∈ O) → z ∈ K l

namespace Levels
variable {K : ℕ → Set ℂ} {p : ℕ → ℕ} {φ : ℕ → ℂ → ℂ} {R r : ℝ}

lemma img_dvd (H : Levels c K p φ R r) {l n : ℕ} (h : p l ∣ n) : (f c)^[n] '' K l = K l := by
  obtain ⟨m, rfl⟩ := h
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, iterate_add, image_comp, H.img, ih]

/-- **the branches of the first landing exist** -/
lemma avoid (H : Levels c K p φ R r) {l t : ℕ} {x s₀ : ℂ} (hs₀ : s₀ ∈ ball (0 : ℂ) 1) (ht : (f c)^[t] x = φ l s₀) (hK : (f c)^[t] x ∈ K l) (hmin : ∀ j < t, (f c)^[j] x ∉ K l) {i : ℕ} (hi : i < t) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hGr : ∀ u ∈ ball (0 : ℂ) 1, (f c)^[i] (G u) = φ l u) (hGs : G s₀ = (f c)^[t - i] x) : ∀ u ∈ ball (0 : ℂ) 1, G u ≠ c := by
  intro u hu huc
  have hs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball H.lt
  have e0 : f c 0 = c := by simp [f]
  have e1 : φ l u = (f c)^[i + 1] 0 := by rw [← hGr u hu, huc, iterate_succ_apply, e0]
  have hd : p l ∣ i + 1 := H.unb l _ (e1 ▸ mem_image_of_mem _ hu)
  have him := H.img_dvd hd
  have hu0 : φ l u ∈ K l := by rw [e1, ← him]; exact mem_image_of_mem _ (H.zero l)
  obtain ⟨u', hu', e2⟩ := H.sub l hu0
  obtain rfl := H.inj l (hs hu') hu e2
  have hY : f c '' K l ⊆ G '' closedBall 0 r := by
    refine sub_branch (H.inj l) hG hGr (isCompact_closedBall _ _) hs ((H.conn l).image _ f_cont.continuousOn) ?_ hu' ⟨0, H.zero l, by rw [e0, huc]⟩
    rintro _ ⟨v, hv, rfl⟩
    refine H.sub l ?_
    rw [← iterate_succ_apply, ← him]; exact mem_image_of_mem _ hv
  obtain ⟨v, hv, hv'⟩ : (f c)^[t] x ∈ (f c)^[i + 1] '' K l := by rwa [him]
  obtain ⟨q, hq, hqv⟩ := hY (mem_image_of_mem _ hv)
  have e3 : φ l q = φ l s₀ := by rw [← hGr q (hs hq), hqv, ← iterate_succ_apply, hv', ht]
  obtain rfl := H.inj l (hs hq) hs₀ e3
  have e4 : f c v = f c ((f c)^[t - i - 1] x) := by
    rw [← hqv, hGs, ← iterate_succ_apply' (f c)]; congr 2; omega
  have e5 : ((f c)^[t - i - 1] x) ^ 2 = v ^ 2 := by simpa [f] using e4.symm
  refine hmin (t - i - 1) (by omega) ?_
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e5 with h | h
  · rw [h]; exact hv
  · rw [h]; exact H.neg l v hv

/-- **(D)**: the fibre is a point if the orbit meets all little sets -/
theorem landed (H : Levels c K p φ R r) {x : fill c} (hx : ∀ l, ∃ t, (f c)^[t] x ∈ K l) : ∀ y ∈ fib x, y = x := by
  classical
  have hcut : ∀ l t, (f c)^[t] x ∈ K l → ∀ y ∈ Yc x, (f c)^[t] y ∈ K l := fun l t ht y hy => by
    obtain ⟨z, hz, hzy⟩ := yc_iter hy t
    rw [← hzy]
    refine H.cut l _ (fun m => ?_) (by rwa [F_iter]) z hz
    -- the orbit meets the deep little sets at arbitrarily late times
    obtain ⟨s, hs⟩ := hx m
    have hp : ∀ j, (f c)^[p m * j + s] x ∈ K m := fun j => by
      rw [iterate_add_apply, ← H.img_dvd (dvd_mul_right (p m) j)]; exact mem_image_of_mem _ hs
    exact ⟨p m * t + s - t, by
        rw [F_iter, ← iterate_add_apply]
        have : t ≤ p m * t := Nat.le_mul_of_pos_left t (H.pos m)
        rw [show p m * t + s - t + t = p m * t + s by omega]; exact hp t⟩
  set τ : ℕ → ℕ := fun l => Nat.find (hx l)
  have hτ : ∀ l, (f c)^[τ l] x ∈ K l := fun l => Nat.find_spec (hx l)
  have hmono : Monotone τ := fun a b hab => Nat.find_min' _ (H.anti hab (hτ b))
  by_cases hb : ∃ N, ∀ l, τ l < N
  · obtain ⟨N, hN⟩ := hb
    -- the first times are constant in the end
    obtain ⟨T, hT⟩ : ∃ T, ∀ l, (f c)^[T] x ∈ K l := by
      obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition (α := Fin N) ⟨fun l => ⟨τ l, hN l⟩, fun a b h => hmono h⟩
      refine ⟨τ n, fun l => ?_⟩
      rcases le_total n l with h | h
      · have : τ n = τ l := congrArg Fin.val (hn l h)
        rw [this]; exact hτ l
      · exact H.anti h (hτ n)
    refine fib_of_yc H.mem fun y hy => ?_
    refine ((iter_fin (c := c) T 0).subset fun z hz => ?_).countable.isTotallyDisconnected _ Subset.rfl (yc_conn x) hy (yc_self x)
    exact H.point _ fun l => hcut l T (hT l) z hz
  · push Not at hb
    refine core H.mem H.int H.lt (R := R) fun N => ?_
    obtain ⟨l, hl⟩ := hb N
    obtain ⟨s₀, hs₀, e⟩ := H.sub l (hτ l)
    exact ⟨τ l, hl, φ l, s₀, H.diff l, H.inj l, H.bd l, hs₀, e.symm, fun i hi G g1 g2 g3 => H.avoid (closedBall_subset_ball H.lt hs₀) e.symm (hτ l) (fun j hj => Nat.find_min (hx l) hj) hi g1 g2 g3, fun y hy => H.sub l (hcut l _ (hτ l) y hy)⟩

lemma pc_sub (hM : c ∈ M) : Pc c ⊆ fill c := closure_minimal (by
  rintro _ ⟨n, rfl⟩
  have h0 : (0 : ℂ) ∈ fill c := hM
  have := (F c)^[n] ⟨0, h0⟩ |>.2
  rwa [F_iter] at this) (Tn.fill_compact hM).isClosed

/-- **(E), (i)**: a limit point off the closure of the orbit of `0` -/
theorem limit (H : Levels c K p φ R r) {x : fill c} {l : ℕ} (hx : ∀ t, (f c)^[t] x ∉ K l) : ∃ ζ : fill c, (ζ : ℂ) ∉ Pc c ∧ MapClusterPt ζ atTop fun n => (F c)^[n] x := by
  have : CompactSpace (fill c) := isCompact_iff_compactSpace.1 (Tn.fill_compact H.mem)
  by_contra! hcon
  obtain ⟨O, E, hO, hE, h1, h2, h3, h4⟩ := H.trap l
  -- in the end the orbit is in `O ∪ E`
  have hev : ∀ᶠ n in atTop, (f c)^[n] x ∈ O ∪ E := by
    by_contra hf
    have hf' : ∃ᶠ n in atTop, (F c)^[n] x ∈ (Subtype.val ⁻¹' (O ∪ E))ᶜ := by
      refine (not_eventually.1 hf).mono fun n hn h => hn ?_
      rw [← F_iter]; exact h
    obtain ⟨ζ, hζ, hζc⟩ := ((hO.union hE).preimage continuous_subtype_val).isClosed_compl.isCompact.exists_mapClusterPt_of_frequently hf'
    exact hζ (h1 (by_contra fun h => hcon ζ h hζc))
  -- it comes into `O` again and again
  obtain ⟨o, -, ho⟩ := (isCompact_univ (X := fill c)).exists_mapClusterPt (f := atTop) (u := fun n => (F c)^[n] x) (by simp)
  have hoP : (o : ℂ) ∈ Pc c := by_contra fun h => hcon o h ho
  obtain ⟨t, ht⟩ := H.land _ hoP l
  have hfr : ∃ᶠ n in atTop, (f c)^[t + n] x ∈ O := by
    have hop : (F c)^[t] ⁻¹' (Subtype.val ⁻¹' O) ∈ 𝓝 o := ((hO.preimage continuous_subtype_val).preimage (F_cont.iterate t)).mem_nhds (by
      show (((F c)^[t] o : fill c) : ℂ) ∈ O
      rw [F_iter]; exact h2 ht)
    refine (ho.frequently hop).mono fun n hn => ?_
    have : (((F c)^[t] ((F c)^[n] x) : fill c) : ℂ) ∈ O := hn
    rwa [← iterate_add_apply, F_iter] at this
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨n, hn, hnO⟩ := (frequently_atTop.1 hfr) N
  refine hx (t + n) (h4 _ fun j => ?_)
  induction j with
  | zero => exact hnO
  | succ j ih =>
    have e : ((f c)^[p l])^[j + 1] ((f c)^[t + n] x) = (f c)^[p l * (j + 1) + (t + n)] x := by rw [← iterate_mul, ← iterate_add_apply]
    have h5 := h3 _ ih
    rw [← iterate_succ_apply' ((f c)^[p l]), e] at h5
    rw [e]
    exact (hN _ (by omega)).resolve_right h5

/-- **the filled Julia set is locally connected** -/
theorem lc (H : Levels c K p φ R r) : LocallyConnectedSpace (fill c) := by
  have hM := H.mem
  have hcpt := Tn.fill_compact hM
  have : CompactSpace (fill c) := isCompact_iff_compactSpace.1 hcpt
  have : PreconnectedSpace (fill c) := isPreconnected_iff_preconnectedSpace.1 (Tn.fill_connected hM).isPreconnected
  suffices h : ∀ x : fill c, ∀ y ∈ fib x, y = x from lc_of_fib fun x y hne => by_contra fun hs => hne (h x y hs).symm
  intro x
  by_cases hx : ∀ l, ∃ t, (f c)^[t] x ∈ K l
  · exact H.landed hx
  push Not at hx
  obtain ⟨l, hl⟩ := hx
  obtain ⟨ζ, hζ, hζc⟩ := H.limit hl
  -- a neighborhood with finite boundary off the orbit of `0`
  set P : Set (fill c) := Subtype.val ⁻¹' Pc c
  have hP : IsCompact P := (isClosed_closure.preimage continuous_subtype_val).isCompact
  obtain ⟨W, w1, w2, w3, w4⟩ := fin_nhd_off hP (x := ζ) fun o ho => by
    by_contra hs
    have := H.landed (x := o) (fun l => H.land o ho l) ζ (fib_symm hs)
    exact hζ (this ▸ ho)
  have hCn := comp_nhd w1 w3 w2
  set C := connectedComponentIn (closure W) ζ
  set C' : Set ℂ := Subtype.val '' C
  have hC'c : IsCompact C' := (closed_comp isClosed_closure).isCompact.image continuous_subtype_val
  have hC'P : Disjoint C' (Pc c) := disjoint_left.2 fun _ ⟨z, hz, e⟩ hzP => disjoint_left.1 w4 (connectedComponentIn_subset _ _ hz) (show (z : ℂ) ∈ Pc c from e ▸ hzP)
  -- it is full
  have hfull : IsPreconnected C'ᶜ := by
    refine (Wr5.fill_full hM).subset_closure (compl_subset_compl.2 ?_) ?_
    · rintro _ ⟨z, -, rfl⟩; exact z.2
    · rw [closure_compl, H.int, compl_empty]; exact subset_univ _
  obtain ⟨ρ, hρ⟩ := hC'c.isBounded.subset_ball (0 : ℂ)
  obtain ⟨V, v1, v2, v3, v4⟩ := Tn.nbhd hC'c hfull (U := (Pc c)ᶜ ∩ ball 0 ρ) (isClosed_closure.isOpen_compl.inter isOpen_ball) fun z hz => ⟨disjoint_left.1 hC'P hz, hρ hz⟩
  have hζC : (ζ : ℂ) ∈ C' := ⟨ζ, mem_connectedComponentIn (subset_closure w2), rfl⟩
  set Ω := connectedComponentIn V ζ
  have hΩV : Ω ⊆ V := connectedComponentIn_subset _ _
  have hCΩ : C' ⊆ Ω := (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn).subset_connectedComponentIn hζC v2
  have h0P : (0 : ℂ) ∈ Pc c := subset_closure ⟨0, rfl⟩
  obtain ⟨ψ, hψ⟩ := LitRen.riem Nc.rm v1.connectedComponentIn (v4 _ (v2 hζC)) (fun h => (v3 (hΩV (show (0 : ℂ) ∈ Ω from by rw [show Ω = univ from h]; exact mem_univ _))).1 h0P) (hCΩ hζC)
  have hψi : ψ '' ball 0 1 = Ω := hψ.image
  obtain ⟨r', hr', hCr⟩ : ∃ r' < 1, C' ⊆ ψ '' closedBall 0 r' := by
    obtain ⟨n, hn⟩ := hC'c.elim_directed_cover (fun n : ℕ => ψ '' ball 0 (1 - 1 / ((n : ℝ) + 1))) (fun n => Pt.inj_open (hψ.diff.mono (ball_subset_ball (by simp; positivity))) (hψ.inj.mono (ball_subset_ball (by simp; positivity))) isOpen_ball)
      (fun z hz => by
        have h1 := hCΩ hz
        rw [← hψi] at h1
        obtain ⟨u, hu, rfl⟩ := h1
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball_zero_iff.1 hu))
        exact mem_iUnion.2 ⟨n, u, mem_ball_zero_iff.2 (by linarith), rfl⟩)
      (directed_of_isDirected_le fun a b hab => image_mono (ball_subset_ball (by gcongr)))
    exact ⟨_, by simp; positivity, hn.trans (image_mono ball_subset_closedBall)⟩
  refine core hM H.int hr' (R := ρ) fun N => ?_
  obtain ⟨n, hn, hnW, hnC⟩ := frequently_atTop.1 (hζc.frequently (inter_mem (w1.mem_nhds w2) hCn)) N
  have key : ∀ y ∈ Yc x, (f c)^[n] y ∈ C' := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(F c)^[n] y, ?_, F_iter n y⟩
    have h1 : (F c)^[n] '' connectedComponentIn (fib x) x ⊆ closure W := by
      rintro _ ⟨z, hz, rfl⟩
      exact fib_sub w1 w3 hnW (fib_iter (connectedComponentIn_subset _ _ hz) n)
    have h2 := (isPreconnected_connectedComponentIn.image _ (F_cont.iterate n).continuousOn).subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn (mem_fib_self x))) h1
    rw [← connectedComponentIn_eq hnC] at h2
    exact h2 (mem_image_of_mem _ hy)
  obtain ⟨s₀, hs₀, e⟩ := hCr (key x (yc_self x))
  refine ⟨n, hn, ψ, s₀, hψ.diff, hψ.inj, fun z hz => ?_, hs₀, e.symm, fun i _ G _ g2 _ u hu huc => ?_, fun y hy => hCr (key y hy)⟩
  · exact (mem_ball_zero_iff.1 (v3 (hΩV (hψi ▸ mem_image_of_mem _ hz))).2).le
  · refine (v3 (hΩV (hψi ▸ mem_image_of_mem _ hu))).1 (subset_closure ⟨i + 1, ?_⟩)
    show (f c)^[i + 1] 0 = ψ u
    rw [← g2 u hu, huc, iterate_succ_apply]; simp [f]

end Levels

end MLC.Jc
