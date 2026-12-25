# (AL), topological half: second reading, as opponent

Read: `R4.md` C, G3, G4 (and G1.3, G2(a), G5 where they quote [Jas26a]); `ClaimA-check-2.md` V1-V4; `ClaimA-proof.md` 2.1, 2.2; [Jas26a] 2.3, 3.1, 4.2-4.4 in the source. Independent of a68c…. Hand proofs plus a computer search; no Lean.

## 0. Verdict

| Question | Answer |
|---|---|
| Is every pairwise non-crossing `A ⊆ 𝓡(A)` aligned? | **Yes.** Section 1 is a proof with the details that C and G4 leave out. No counterexample in the search (section 3), `q = 2, 3`, with and without outer stars. |
| Is `X_t ⊆ 𝓡(X_{t+1})`? | **Yes**, with one added remark (infinitely many hits), section 2. |
| Are [Jas26a, 2.3, 3.2] quoted correctly for `𝕌^k∖C`? | **Yes**, for `p ≥ 2`. Section 4. |
| V1-V4 over `𝕍` | Hold. V2 omits a case (one star at the flower) and uses a separation fact that 2.1 states only on `T`; both repaired in section 1. |

No error that touches (AL). Six places where the text should be completed: section 5. I did **not** check G2(b),(c), G7, G8 or the constants; G6 only in its topological part.

## 1. Invariant and pairwise non-crossing ⇒ aligned

**1.0. Where to work.** `ι` is not injective, so "disjoint in `𝕌^1`" does not by itself give "disjoint in `𝕍`" after `ι`. So this has to be said: all of section C takes place in the quadratic-like restriction `U_0 → V_0` near `B`. It exists inside `𝕍`: neighbourhoods `V_0` of the little Julia set `K_j ⊃ B` can be taken arbitrarily thin (pull back), and the other bushes of level `j` are at positive distance from it (little sets of level `j` meet at most at β-points, which are in no bush). There `ι = id`, and realizations of `A` and `v` can be chosen in `V_0∖C`. An arc that ends on `∂U_0` is extended through the annulus `V_0∖U_0`, where no lift of `A` runs.

**1.1. A common realization.** `W(σ) > 1` excludes that a lift of `σ` crosses a translate of itself (G1.4 with `σ' = gσ`), so classes in `S_♭` are embedded. Pairwise non-interleaved intervals on the universal cover give simultaneous disjoint representatives.

**1.2. A first vertical arc.** `A` is horizontal and finite. The face of `V_0∖(C ∪ A)` at the outer boundary has a point of `A` or of a side on its boundary; follow the arc that was hit to its end. The arc `v` lands beside that end, on a side, not at a cusp. If the arc hit is a hop, or trivial for the flowers, nothing changes.

**1.3. Periodic lifts stay disjoint.** Let `β ∈ A`, realized by a path `b`: lifts of the fixed representatives of `A`, joined by slides along sides of non-periodic petals `Y`. Let `ṽ` be a lift of `v` that lands on a periodic petal.
* `ṽ` misses the lifts, because `v` misses `A`.
* `ṽ` meets `𝐟⁻¹(C)` only at its landing point, which is not a cusp of `𝐟⁻¹(C)`, since `v` does not land at a cusp. In particular it is not `-a_0`. So `ṽ` has positive distance from every `Y`, fan included, and the slides can be done closer to `Y` than that.
* So `b ∩ ṽ = ∅`. `b` need not be embedded. If `β` and `ṽ` crossed essentially, their intervals would interleave and *every* pair of representatives would meet. So the crossing number is 0.
* *The two sides of `K'_0`.* Upstairs `K'_0` has the cusps `±a_0`, so two sides; in `𝕍∖C` only one, since `-a_0` is not a cusp of `C`. `ι` can only merge sides, so the statement upstairs is the stronger one.

**1.4. V1.** Crossings with `Γ` depend only on the flower class: turns around `C_i` stay in `Ω_i`. Each ray of `Γ` has one preimage in `Γ`; so `|·|` does not increase under a lift, and at `K'_1` the two lifts have together `≤ |γ|`. Both land on `K'_0`, so both are periodic. If the arc lands on another petal of `C_1`, only one lift is periodic, and there is no halving; this happens at most `q-1` times between two landings on `K'_1`. Continue until the arc is standard *and* lands on `K'_1`. `Ω_1` has one gate, so its flower class is then *the* standard one.

**1.5. V2.** From there `m = 1, …, p` lifts are enough: `C_0` at `m = 1` (both lifts), then the unique periodic ones at `C_{p-1}, …, C_1`. The proof of V2 for one `m`: closed sectors `S_y`, `y ∈ f^{-m}(C)`, away from `C_i`, finite in number and disjoint; if no gate of the smaller region lies in the gate `g`, one `S_y` contains the closure of `g`.
* *Two stars at `C_i`.* Then `x, x' ∈ S_y`, and `S_y ∩ K` is connected and misses `C_i`. (`y = x` is allowed.) Contradiction, if `x, x'` are in different components of `K∖C_i`.
* **That fact is not in 2.1**, which speaks of `T`. *Proof.* `K'_1` has one germ (2.2), so `T` enters the little set `K_{n,1}` at its β-point only, hence `K_{n,0}` at `±β` only. In the straightening the `q` rays at `α` are permuted by doubling, so their angles do not all lie in `(0,1/2)` nor all in `(1/2,1)`; so they separate `β` (angle 0) from `-β` (angle 1/2). The point `α` is the cusp `a_0 ∈ C_0`. For `i ≠ 0` transport by `Ω_i ≅ Ω_{i+1}`. ∎
* *One star at `C_i`* (missing in the text; it occurs, already for `p = 2`). Then `g` is all of `∂V` but the arc behind `x`. The rays of `y` end in that closed arc. If `y ≠ x`, the side of `y` with `C_i` lies behind `x`; but `C_i` is not behind `x`. If `y = x`, `S_y` is the sector with arc `g`, which contains `C_i`. Contradiction both times. ∎
* *Consequence:* the region at time `m` has two gates, so each `Ω_i` has at most two. The sentence in C.4 "the two gates of `Ω_0`" should read "at most two".

**1.6. V3 and the end.** `A` is disjoint from all standard arcs. Cutting along them leaves one disk for each star, and each flower of that star occurs once on its boundary. So each class of `A` is, for the flowers, trivial or the arc of one star between two of its flowers. For `q ≥ 3` arcs between non-neighbours are included, as G7 assumes. ∎

**1.7. More than G4 needs: `A` contains no class around a petal.** Let `σ ∈ A` be trivial for the flowers and not a hop. Then `σ ∪ C_i` separates some side, so some petal `K'_k` of `C_i`, from `∂V`. But periodic lifts of `v` land on every petal in turn, and are disjoint from `σ`. Contradiction. So for A2 the remark on the width (G4, "light") is not needed: the turn around `Y_0` is excluded by topology alone.

**1.8. "Pairwise non-crossing" cannot be dropped.** For `q = 2, p = 2` the set of *all* classes with words of length `≤ 2` (518 classes) or `≤ 3` (3654) satisfies `A ⊆ 𝓡(A)` and contains non-aligned classes; same for the nest `2, 3`, length `≤ 2` (2607). So the threshold `W(σ) > 1` in `S_♭` is essential, and no smaller one may be used. (By computer, not by hand.)

## 2. `X_t ⊆ 𝓡(X_{t+1})`

Let `γ` be the image under `𝐟^t` of a nontrivial piece at time `t`, a path in `𝕌^{N-t}` with interior off `C`.
* **Which islands.** `γ` can meet only petals `Y` of `𝐟⁻¹(C)` that are not in `C`. Each is mapped homeomorphically to a petal with one cusp, so `Y` has one cusp and one side. Only first preimages occur, at every `t`, as `𝐟^t` is applied first.
* **Infinitely many hits: to be added.** Sides are not smooth, and a leaf can hit `Y` infinitely often. Preimages of cusps are finitely many, and leaves through them are dropped; so `γ` has positive distance from the cusps, and there different petals have positive distance from each other. Hence all but finitely many pieces run from one petal to itself inside its simply connected neighbourhood: trivial. Between two consecutive nontrivial pieces `γ` stays at *one* petal, and the whole part is one slide along its one side.
* **Passing through `Y`.** `Y∖{z}` has a simply connected neighbourhood off `C`. So the passage equals the slide, also for `Y` in the fan, where `z = -a_0 ∈ C`.
* **Several petals in a row.** From one petal of `-C_i` to the next, or in the fan for `q ≥ 3`: not through the cusp (dropped), so by a piece whose class is a lift of a hop, or a longer one. Hops are always in `S_♭`. The same holds from the fan to `K'_0` at `-a_0`: a lift of a hop at `a_1`.
* **Trivial pieces at the ends.** The first piece joins a petal of `C` to one outside `C`, so it is not trivial.
* **Compatible with `ι`.** `𝐟∘ι = ι∘𝐟`, so lifting `𝕌^{N-t-1}∖C → 𝕌^{N-t}` and then applying `ι` gives the class used in `𝓡`.
* **Pruning.** `X_t ⊆ S_♭` for `0 ≤ t ≤ N`; induction as in [Jas26a, 4.2]. `S_k` is constant after `≤ |S_♭|` rounds. Euler with one outer face gives `|S_♭| ≤ 2qp + 3p - 4`, so `(2b+3)p` holds. The hops alone form an invariant set.

**V4.** The proof is short but right. In the step `j → j+1` one needs that the region between `x` and `y_i` contains no critical value of `f^P`: true, since the only postcritical points in `Ω_a` are in `B_a`, on the other side of `y_i`. So the pull-back at `x` is injective, and the new point differs from the old ones. *G6, "a piece in the star of each `y`":* right. Every component of `f^{-t}(C)` lies in one sector of `y`, and trivial pieces and star pieces elsewhere do not change the sector. The same holds for `x`.

## 3. Search for a counterexample

Two programs, written separately (scratch directory `port/rec/`): `side2.py` (doubling, coded by gaps of the real line) and `ray.py` (any nest, coded by external rays). Each takes a random triangulation by side classes (random flips), adds the hops, prunes `S ↦ S ∩ 𝓡(S)` until it is constant, and tests alignment. `𝓡` is decided exactly (folded graph of all lifts, junctions at non-periodic petals only).

| nest (`ray.py`) | different systems | non-aligned before | invariant part more than hops | **non-aligned after** |
|---|---|---|---|---|
| 2, 2 | 857 | 517 | 235 | **0** |
| 2, 2, 2 (outer star) | 676 | 581 | 179 | **0** |
| 3, 3 | 1075 | 334 | 111 | **0** |
| 2, 3 | 947 | 351 | 366 | **0** |
| 3, 2 | 1067 | 623 | 113 | **0** |
| 3, 3 (second rotation 2/3) | 549 | 162 | 55 | **0** |
| 2, 2, 3 (outer star) | 389 | 286 | 125 | **0** |

* `side2.py`: 3353 more systems for `2,2` and `2,2,2` in its two longest runs: 0.
* No surviving class encloses a petal (agrees with 1.7).
* **Control:** if junctions at *periodic* petals are also allowed, non-aligned invariant systems appear at once: 254 of 440 for `2,2`; 156 of 538 for `3,3`. So the search can see counterexamples, and the restriction of `𝓡` is what excludes them.
* **Test of `𝓡`** (doubling, `n = 1, 2`): 37195 random nontrivial paths, cut at the non-periodic petals and pushed forward by `f`; each class was recovered from its pieces. This is also a test of section 2. I did not do it for `q = 3`.
* *Limits.* Random sampling, small levels, at most 80 flips. It supports the proof in section 1 and does not replace it.

## 4. The quotations of [Jas26a]

`S = 𝕌^k∖C`: a disk minus `p` full continua, not points. So finite type, no cusps, every ideal boundary component a circle, `χ(S) = 1 - p < 0` **for `p ≥ 2`**. (True for `n ≥ 1` if `j = 0`, and for `p ≥ 100`.)
* **3.2.** For an end `E` and distinct oriented arcs `α_1..α_r` at `E`: the nontrivial proper paths from `E` in none of these classes have width `≤ a - Σu_j + 2r`. G2(a) takes all arcs of positive weight at `E`, an arc with both ends at `E` twice, as in 2.3(d). Sum over `E` with 2.3(d): `O(p)`, absolute constant. Paths of non-embedded classes are included in the lemma. Correct.
* **2.3(d)** needs "no cusps": satisfied. It is itself a quotation of [KL26, 3.9] and [KKL26, A.2-A.3]. I did not open these.
* **2.3(c)** (G5): needs `ι^k` proper at the two ends of the arc and homotopic, relative to collars of them, to a homeomorphism. True: `(ι^k)⁻¹(C) = C`, `ι = id` near `B`, and both surfaces are a disk minus `C`. Nothing is needed at the outer end. It gives `W_can(𝕌^{N-t}, e) ≤ W_can(𝕍, e)`, so the "`+2`" in G5 is not needed. G1.3 uses the same fact `(ι^k)⁻¹(C) = C`; it should be cited there (`DL-depth.md`, section 4).
* **2.3(b)** is for finite coverings only. `𝐟^t` is one; G1.2 has its own proof.
* **Lemma 4.4** is not quoted, but section C follows it. There the islands are the primary disks and [Kah06, 4.11, 5.4] are used; here V1-V3 replace these.

## 5. To be added in `R4.md`

1. C.2: work in `U_0 → V_0`, because `ι` is not injective (1.0). At present this is only in the last bullet of G4, and not said to be needed for disjointness.
2. C.4: "at most two gates"; V2: the case of one star; the separation of `x, x'` in `K`, not only in `T` (1.5).
3. G4: infinitely many hits (section 2).
4. G4, A2: excluded by topology (1.7).
5. G1.3: cite `(ι^k)⁻¹(C) = C`.
6. G2: assume `p ≥ 2`.
