module

public import MLC.MxC
public import MLC.MxB
public import MLC.WdE

@[expose] public section

/-! # The levels of a parameter of mixed type

`notes-review/DL-mixed-short.md`, sections 2, 3. `Lvm b c L n …`: `c` is infinitely renormalizable, `n 0 = 1`, `n 1 < n 2 < …` are its periods, with relative periods `≤ b`; the levels `1, …, L` are satellite, the later ones are of any type.
* `Lvm.ch`: the chain of the first `L` levels; `Lvm.nsw`: the nest of all levels;
* `Lvm.blk`: the little Julia sets of the levels `≤ L + 1`: at a satellite level in bushes, at a primitive one disjoint;
* `exists_lvm`: these data exist. -/

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Wd
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.PBw MLC.Rg MLC.FinOrb MLC.Mx
open MLC.Nc (Chain)
open MLC.Tun (Po Co Kn)
open MLC.StarRot hiding St

local notation "𝕋" => Tn.TT Tn.dht

structure Lvm (b : ℕ) (c : ℂ) (L : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ) : Prop where
  mem : c ∈ M
  zero : n 0 = 1
  mono : StrictMono n
  per : renPeriods c = range fun k => n (k + 1)
  le : ∀ k, n (k + 1) ≤ b * n k
  dvd₁ : ∀ k, n k ∣ n (k + 1)
  po : ∀ k, Po (n (k + 1)) (t (k + 1)) (t' (k + 1)) (ρ (k + 1))
  co : ∀ k, c ∈ Co (n (k + 1)) (t (k + 1)) (t' (k + 1)) (ρ (k + 1)) ∧ c ≠ ρ (k + 1)
  land : ∀ k, Ld (Btt.Rb c) (t (k + 1)) (y (k + 1)) ∧ Ld (Btt.Rb c) (t' (k + 1)) (y (k + 1))
  next : ∀ k m s s' u, n k < m → m < n (k + 1) → Po m s s' u → c ∉ Co m s s' u
  sat : ∀ k < L, SameOrb (t (k + 1)) (t' (k + 1))

section
variable {b : ℕ} {c : ℂ} {L : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (H : Lvm b c L n t t' ρ y)
include H

lemma Lvm.cut {L' : ℕ} (h : L' ≤ L) : Lvm b c L' n t t' ρ y := { H with sat := fun k hk => H.sat k (hk.trans_le h) }

lemma Lvm.ch (N : ℕ) (h1 : 1 ≤ N) (h2 : N ≤ L) : Chain c N n t t' ρ y :=
  ⟨h1, H.zero, fun k _ => ⟨H.mono (Nat.lt_succ_self k), H.dvd₁ k⟩, fun k _ => H.po k, fun k _ => H.co k, fun k hk => H.sat k (hk.trans_le h2), fun k _ => H.land k, fun k _ => H.next k⟩

lemma Lvm.pos (l : ℕ) : 0 < n l := by have := H.mono.monotone (Nat.zero_le l); rw [H.zero] at this; omega

lemma Lvm.dvd {j l : ℕ} (h : j ≤ l) : n j ∣ n l := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l _ ih => exact ih.trans (H.dvd₁ l)

lemma Lvm.le_pow (j k : ℕ) : n (j + k) ≤ b ^ k * n j := by
  induction k with
  | zero => simp
  | succ k ih => calc n (j + (k + 1)) ≤ b * n (j + k) := H.le _
      _ ≤ b * (b ^ k * n j) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma Lvm.two_mul_le (l : ℕ) : 2 * n l ≤ n (l + 1) := by
  obtain ⟨k, hk⟩ := H.dvd₁ l
  have h1 := H.mono (Nat.lt_succ_self l)
  rw [hk] at h1 ⊢
  have : 2 ≤ k := by by_contra! h; interval_cases k <;> omega
  rw [mul_comm]; exact Nat.mul_le_mul_left _ this

lemma Lvm.pow_le (j k : ℕ) : 2 ^ k * n j ≤ n (j + k) := by
  induction k with
  | zero => simp
  | succ k ih => calc 2 ^ (k + 1) * n j = 2 * (2 ^ k * n j) := by ring
      _ ≤ 2 * n (j + k) := Nat.mul_le_mul_left _ ih
      _ ≤ _ := H.two_mul_le _

/-- the strips and petals of all levels -/
theorem Lvm.nsw (N : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) : ∃ y' K, Nsw c L N n t t' y y' K := by
  choose y' K hL' using fun k => exists_lv (H.po k) (H.co k).1 (H.co k).2 (H.land k).1
  obtain ⟨_, _, S⟩ := exists_nst (H.ch L hL le_rfl)
  refine ⟨fun k => y' (k - 1), fun k => K (k - 1), hN, H.zero, fun k _ => H.mono (Nat.lt_succ_self k), fun k _ => H.dvd₁ k, fun k h1 _ => ?_, fun k h1 _ h3 => ?_, fun k _ hk => S.per k hk⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact hL' j
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact H.sat j (by omega)

lemma Lvm.pet {N : ℕ} {y' : ℕ → ℂ} {K : ℕ → Set ℂ} (S : Nsw c L N n t t' y y' K) {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ N) : Pet c (n k) (y k) (K k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact exists_pet (H.po j) (H.co j).1 (H.co j).2 (S.lv _ h1 hk)

/-- **the little Julia sets of level `m + 1`**, `m ≤ L`: `P = n m` if this level is satellite, `P = n (m + 1)` if it is primitive -/
theorem Lvm.blk {m : ℕ} (hm : m ≤ L) : ∃ P, n m ∣ P ∧ (m < L → P = n m) ∧ Blk c P (n (m + 1)) := by
  by_cases hs : SameOrb (t (m + 1)) (t' (m + 1))
  · have hs' : ∀ k < m + 1, SameOrb (t (k + 1)) (t' (k + 1)) := fun k hk => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · exact H.sat k (by omega)
      · exact hs
    have H' : Lvm b c (m + 1) n t t' ρ y := { H with sat := hs' }
    exact ⟨n m, dvd_rfl, fun _ => rfl, blk_chain (H'.ch (m + 1) (by omega) le_rfl)⟩
  · obtain ⟨y', K, X⟩ := exists_lv (H.po m) (H.co m).1 (H.co m).2 (H.land m).1
    exact ⟨n (m + 1), H.dvd₁ m, fun h => absurd (H.sat m h) hs, blk_prim (H.po m) (H.co m).1 (H.co m).2 hs X⟩

lemma Lvm.pet' (k : ℕ) : ∃ v K, Pet c (n (k + 1)) v K := by
  obtain ⟨y₁, K₁, X₁⟩ := exists_lv (H.po k) (H.co k).1 (H.co k).2 (H.land k).1
  exact ⟨_, _, exists_pet (H.po k) (H.co k).1 (H.co k).2 X₁⟩

/-- the bound `i < n k` can be dropped -/
lemma Lvm.mem_lit {k : ℕ} (i : ℕ) {z : ℂ} (hz : z ∈ (f c)^[i] '' Kn c (n (k + 1))) : z ∈ Lit c (n (k + 1)) := by
  obtain ⟨v, K, T⟩ := H.pet' k
  rw [image_mod T.cyc] at hz
  rw [Lit, mem_iUnion₂]; exact ⟨_, Finset.mem_range.2 (Nat.mod_lt _ (H.pos _)), hz⟩

lemma Lvm.lit_inv {k : ℕ} (j : ℕ) {z : ℂ} (hz : z ∈ Lit c (n (k + 1))) : (f c)^[j] z ∈ Lit c (n (k + 1)) := by
  rw [Lit, mem_iUnion₂] at hz
  obtain ⟨i, -, w, hw, rfl⟩ := hz
  exact H.mem_lit (j + i) ⟨w, hw, iterate_add_apply _ _ _ _⟩

lemma Lvm.lit_cpt (k : ℕ) : IsCompact (Lit c (n (k + 1))) := by
  obtain ⟨v, K, T⟩ := H.pet' k
  exact (Finset.range _).isCompact_biUnion fun i _ => T.cpt_i i

lemma Lvm.lit_gr {k : ℕ} {z : ℂ} (hz : z ∈ Lit c (n (k + 1))) : Gr c z = 0 := by
  obtain ⟨v, K, T⟩ := H.pet' k
  rw [Lit, mem_iUnion₂] at hz
  obtain ⟨i, -, a, ha, rfl⟩ := hz
  rw [FinOrb.Gr_iter, ArmWire.Gr_zero_of_inv (H.pos _) T.cpt (fun w hw => T.cyc ▸ mem_image_of_mem _ hw) a ha, mul_zero]

/-- the little sets of a deep level lie in those of a level before -/
lemma Lvm.lit_sub {j m : ℕ} (h : j ≤ m) (hj : 1 ≤ j) : Lit c (n m) ⊆ Lit c (n j) := by
  rcases h.eq_or_lt with rfl | h
  · exact Subset.rfl
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  obtain ⟨y₁, K₁, X₁⟩ := exists_lv (H.po j) (H.co j).1 (H.co j).2 (H.land j).1
  obtain ⟨y₂, K₂, X₂⟩ := exists_lv (H.po m) (H.co m).1 (H.co m).2 (H.land m).1
  have T := exists_pet (H.po j) (H.co j).1 (H.co j).2 X₁
  rw [Lit]
  refine iUnion₂_subset fun i _ => (petal_sub X₁ T X₂ (H.mono h) i).trans ?_
  exact subset_iUnion₂_of_subset (i % n (j + 1)) (Finset.mem_range.2 (Nat.mod_lt _ (H.pos _))) Subset.rfl
end

/-- the disjoint continua of a level, as a cycle -/
theorem _root_.MLC.Mx.Blk.cyc {c : ℂ} {P m : ℕ} [NeZero P] (B : Blk c P m) : Cyc c {z | Gr c z < 1} fun i : ZMod P => Bsh c P m i.val := by
  refine cyc_of (fun i => ?_) (fun i j hij => B.disj ?_) (fun i => ?_) ?_
  · obtain ⟨a, b, d, e⟩ := B.cont i.val; exact ⟨a, b, d, e⟩
  · rw [Nat.mod_eq_of_lt (ZMod.val_lt i), Nat.mod_eq_of_lt (ZMod.val_lt j)]; exact fun h => hij (ZMod.val_injective _ h)
  · have e : i + 1 = ((i.val + 1 : ℕ) : ZMod P) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [B.img, e, ZMod.val_natCast, bsh_mod]
  · rw [ZMod.val_zero]; exact B.zero_mem

/-- the levels of a parameter with a given itinerary; a level is satellite if its letter is -/
theorem lvm_of {c : M} {b : ℕ} {l : ℕ → (𝕋).P} (hl : (𝕋).Itin c l) (hF : TuningData.FeigType (renPeriods c) b) :
    ∃ t t' ρ y, Lvm b c 0 ((𝕋).lvlPeriod l) t t' ρ y ∧ ∀ k, SameOrb (t (k + 1)) (t' (k + 1)) ↔ (𝕋).satellite (l k) := by
  have S := Tn.sys Tn.dht
  have R := Ck.out.ren
  have hQ : (𝕋).Quarter := ⟨fun i x => (Tn.co_card (S.po i) (S.mem i x)).2⟩
  have h : ∀ k, ∃ t t' r y, Po ((𝕋).lvlPeriod l (k + 1)) t t' r ∧ (c : ℂ) ∈ Co ((𝕋).lvlPeriod l (k + 1)) t t' r ∧ (c : ℂ) ≠ r ∧ Ld (Btt.Rb c) t y ∧ Ld (Btt.Rb c) t' y ∧ (SameOrb t t' ↔ (𝕋).satellite (l k)) := fun k => by
    obtain ⟨t, t', P, T, hst⟩ := S.word Tn.dht ((𝕋).pre l k) (l k)
    have hp : (𝕋).pre l (k + 1) = (𝕋).pre l k ++ [l k] := by simp [TuningData.pre, List.range_succ]
    rw [← hp, ← Lit.lvl_eq] at P T
    have h1 : (c : ℂ) ∈ Co ((𝕋).lvlPeriod l (k + 1)) t t' ((𝕋).root ((𝕋).pre l (k + 1))) := by rw [← T.img]; exact mem_image_of_mem _ (hl (k + 1))
    have h2 : (c : ℂ) ≠ (𝕋).root ((𝕋).pre l (k + 1)) := fun e => TuningData.Itin.ne_root (𝕋) hl (k + 1) (Subtype.ext (e.trans T.root.symm))
    obtain ⟨y, y', α, U', W, e, β, Z⟩ := Tn.exists_zero P h1 h2
    obtain ⟨U, D⟩ := Z.D
    exact ⟨t, t', _, y, P, h1, h2, D.crit.land, D.crit.land', hst⟩
  choose t t' ρ y h1 h2 h3 h4 h5 h6 using h
  have hmono := Wr.lvl_mono l
  have hper := Ck.periods_eq hl
  have key : Lvm b c 0 ((𝕋).lvlPeriod l) (fun k => t (k - 1)) (fun k => t' (k - 1)) (fun k => ρ (k - 1)) (fun k => y (k - 1)) :=
    { mem := c.2, zero := by simp [TuningData.lvlPeriod], mono := hmono, per := hper
      le := fun k => by
        have hk : (𝕋).lvlPeriod l k ∈ insert 1 (renPeriods c) := by
          rcases k with _ | k
          · exact Or.inl (by simp [TuningData.lvlPeriod])
          · exact Or.inr (hper ▸ ⟨k, rfl⟩)
        obtain ⟨m', a1, a2, a3⟩ := hF _ hk
        rw [hper] at a1
        obtain ⟨j, rfl⟩ := a1
        exact (hmono.monotone (Nat.succ_le_of_lt (hmono.lt_iff_lt.1 a2))).trans a3
      dvd₁ := fun k => by rw [(𝕋).lvlPeriod_succ]; exact Dvd.intro _ rfl
      po := h1, co := fun k => ⟨h2 k, h3 k⟩, land := fun k => ⟨h4 k, h5 k⟩
      next := fun k m s s' u a1 a2 P hc => by
        obtain ⟨j, rfl, -, -⟩ := Wr.level_of S Tn.dht R hl P hc
        have b1 := hmono.lt_iff_lt.1 a1
        have b2 := hmono.lt_iff_lt.1 a2
        omega
      sat := fun k hk => absurd hk (Nat.not_lt_zero k) }
  exact ⟨_, _, _, _, key, h6⟩

/-- **the levels of an infinitely renormalizable parameter**; `L` levels are satellite -/
theorem exists_lvm {c : M} {b L : ℕ} (hF : TuningData.FeigType (renPeriods c) b) :
    ∃ n t t' ρ y, Lvm b c 0 n t t' ρ y ∧ ((∀ k < L, SameOrb (t (k + 1)) (t' (k + 1))) → Lvm b c L n t t' ρ y) := by
  obtain ⟨l, hl⟩ := (Wr.infRen_of Ck.out.ren (Ck.infinite_of hF)).exists_itin
  obtain ⟨t, t', ρ, y, key, -⟩ := lvm_of hl hF
  exact ⟨_, _, _, _, _, key, fun hs => { key with sat := hs }⟩

end MLC.Wd
