# `GapEx`: one mark for all times (package E2)

Status: PROVED in Lean (`Wv.gapEx`, MLC/WuE, WuF, WuG, with WvS for (F5) and WvT for (F2)). The hand proof was read by two others (by hand, no test by program): no wrong step found; the four lines asked for are added. Notation of WvC-WuD: `P = n l`, `K = K l`, `q = f^i(x 1)`, `q_s = f^i(x (s+1))`; `e_k^s` (`k = 1, 2`) are the rays `e1 i (s+1)`, `e2 i (s+1)` at `q_s`, `E^s = e_1^s ∪ e_2^s ∪ {q_s}`;
`F^s = Gs i (s+1)` is the open sector between them (`e1 < e2`), `W^s` the other one. `e_k = e_k^0`, `F = F^0`, `W = W^0`. The marks run against the angles; this is not used.

## 1. Statements

    NearS b Q A A' := ∀ O O' open, A ⊆ O, A' ⊆ O' → ∃ g, Thr b g 0 1 ∧ (∀ y ∈ Ioc 0 (1/2), Q (g y) ∈ O) ∧ ∀ y ∈ Ico (1/2) 1, Q (g y) ∈ O'
    Wave.near      : NearS b (P b.e) (L 0 b.e) (L 0 b.f)          (now: Near b (P b.e) (L 0 b.e ∪ L 0 b.f))
    Gap r Q j a₀   := Rm c r Q (h a.e) (e1 … i j) a₀ ∧ ∃ g, Thr a g 0 1 ∧ (∀ y ∈ Ioo 0 1, r (Q (g y)) ∉ Gs c l n t t' x i j) ∧ g → a₀ at 0
    GapEx := Stg → ∃ a₀, Gap (pr 0) (P a.e) 1 a₀ ∧ ∀ s ≥ 1, ∀ Pt, Lifted (s p) a Pt → Gap (pr (s p)) Pt (s+1) a₀

`EndPos` uses the first clause only (WvR). `Case2` uses the second one only, at the times 0 and 1 (its owner agrees with this form). `Case1` uses nothing. The proof gives ONE curve `g` for all `s`.

**Why `Near` (one set `L e ∪ L f`) is too weak.** `P : S (h e) → U 0 ∖ ⋃ C` is injective modulo 1 only near the low line. Let `α`, `β` be the loops around `C e`, `C f` in a neighbourhood of `L e ∪ L f`. The arcs from `e` to `f` in this
neighbourhood, with ends that may slide, are the words `β^k α^m` (first around `f`, back, around `e`, then to `f`); a first turn around `e` and a last turn around `f` are free. All of them satisfy `Near`. When such a curve comes back to `C e`,
it crosses lifts of the rays that do not end on the low line, so "the part after the last crossing" does not start at a mark. If `2^s` divides `k` and `m`, for `s = 1, s₀`, the lift by `f^{sP}` seems to start at the island of `e` and to end at that of `f` again,
so `low`, `far` do not exclude it (not checked in detail; not used). `NearS` does: the first half is close to `L e` and the second to `L f`, so `k = m = 0`. (`NearS` is part of the conclusion of `Pn.near_star`.)

## 2. Facts

**(F1)** *`C f ⊆ pr 0 ⁻¹ W` and `Isl f ⊆ pr (s p) ⁻¹ W^s`.* Both project into a petal `f^{i'} K`, `i' ≠ i`. By `Wave.meet` it has a point in common with `f^i K`, and this is only `f^i y` (`lit_meet`). The ray `2^i t` lands there, and `2^i t < e1^s`, `e2^s < 2^i t + 1`
(`gi_ang`), so `f^i y ∉ closure F^s`; `f^i y ≠ q_s`, so `f^i y ∈ W^s`. The petal is connected, is in the filled set and does not contain `q_s`, so it does not meet `E^s`.

**(F2), words.** *If a ray `θ` lands in the island `Il i s` and `2^{sP} θ ≡ e_k (mod 1)`, then `θ ≡ e_k^s`, or `θ` is in `(e1^s, e2^s)` mod 1, and then the whole ray is in `F^s`.*
Let `w = f^i(u)` be the end, `u ∈ K`. `u` is not mapped to the orbit of `y` (`lit_off`), so `u` is in the open strip `S'` of `K`, and there is a ray `θ'` at `u` with `2^i θ' ≡ θ`, `θ' ∈ (t, h₀ t') ∪ (h₁ t, t')`, `h₀ = hh t P`, `h₁ = hh t' P`.
The same holds for all `f^{jP}(u)`, `j ≤ s`. The rays `2^{sP} θ'` and `a_k` (`a₁ = hh t (2P) s'`, `a₂ = hh t' (2P) s`, `e_k ≡ 2^i a_k`) are in `S'` and have the same image under `f^i`, which is injective on `S'`. So `2^{sP} θ' ≡ a_k`, and `θ' = h_ω(a_k)` for a word `ω` of length `s`.
These functions are increasing with images in the order of the words, so `h_{0…0}(a₁)` is the least of all `h_ω(a_k)` and `h_{1…1}(a₂)` is the largest, both strictly. Their images under `2^i` (minus the floor in `e2`) are `e1^s`, `e2^s`; by `gi_ang` the images of the others are between them.

**(F3), sides.** *Each point of the ray `e_k^s` has a neighbourhood `N` such that `z ∈ N`, `f^{sP}(z) ∈ W` imply `z ∈ W^s`.* Near the point `z = Rb (e_k^s + ξ) τ` with `ξ` small. The image has the angle `e_k + 2^{sP} ξ`, so `ξ` has the sign that puts `z` in `W^s`.

**(F4), a short path.** *For `r > 0` there are `σ₁, σ₂ < r` and a path `κ` in `B(q, r)` from `e_2(σ₂)` to `e_1(σ₁)` that is in `W` except for its ends.* Let `r` be small enough that the rays above the level 1 are outside `B = B(q, r)`. Let
`J` = `{q} ∪ e_1(0,1] ∪ e_2(0,1] ∪` the arc at the level 1 over `[e1, e2]`, compact. Choose `σ₀` such that `e_k(0, σ₀) ⊆ B`. Let `J₀` = the part of `J` without `q` and the two tails below `σ₀`; it is connected. Put `G = Bᶜ ∪ J₀`; then `J ∩ G = J₀`.
Take `z_k ∈ W` near `e_k(σ₀/2)`. `J` does not separate `z₁`, `z₂` (join them outside the filled set, over the angles `(e2, e1 + 1)`). `G` does not separate them (`q`, the two tails and two short arcs are in `B ∖ J₀`). By Janiszewski (`jan_closed`; the component is in `B`, so it is bounded) `J ∪ G` does not separate them.
A path off `J ∪ G` is in `B` and does not meet `E^0`, so it is in `W`. This replaces the expansion at `v`; no dynamics is used.

**(F5), near `L e`.** `L 0 e` is a full continuum that does not meet the other flowers. Let `N_e ⊇ L 0 e` be a simply connected neighbourhood in `U 0 ∖ ⋃_{j ≠ e} C j`, `Q_e : S h' → N_e ∖ C e` the annular cover. It lifts to `η : S h' → S (h e)`, `P ∘ η = Q_e`, `η(z+1) = η(z) + 1`, low points to low points. `Q_e` is injective modulo 1 on the whole strip
(`Fl.ann`). So: *if two paths in `S (h e)` start at points that are low, have images in `N_e`, and end at `z`, `z'` with `P z = P z'`, then `z' = z + m`, `m ∈ ℤ`.* Here "low" is a bound that depends on `N_e` and `η`; the start of `g'` (by `y₁`) and the starts of the `β_k` (`u → 0`) are taken below it. Only `η(z+1) = η(z) ± 1` is needed.

## 3. Time 0

`pr 0` is injective on an open `O_F ⊇ Y 0` (`Filled.near`). Let `w₀ ∈ C e` be the point over `q`. Choose `N_e` first, then `τ`. By `ray_mark`, for `u < τ` and `τ` small the ray `e_k` has a lift `ê_k(u) ∈ O_F ∩ N_e` that tends to `w₀`, and this has a lift `β_k` to the strip that tends to a point `b_k` of the line. (No relation between `b₁` and `b₂` is needed.)
Let `O = O_F ∩ N_e ∩ {Gr ∘ pr 0 < τ}`: *a point of `O` over the ray `e_k` is on `ê_k`*, and `w₀` is the only one over `q`. Let `O' ⊇ L 0 f` be an open part of `O_F ∩ {Gr ∘ pr 0 < τ/2}` that does not meet `{w₀} ∪ ê_1(0, τ/2] ∪ ê_2(0, τ/2]`; `w₀ ∉ L 0 f` by `Little.off`. So `O'` has no point over `E^0`. Take `g` from `NearS` for `O`, `O'`.

**There is a last crossing.** Let `y₁` be so small that `g(y₁)` and the horizontal segment of length 1 that ends there are low, are mapped into `O`, and are lower than `β_1(τ/2)`. By the intermediate value theorem the segment meets a translate of `β_1`. So the curve `g'` = segment, then `g` on `[y₁, 1)`, meets the closed set `(pr 0 ∘ P)⁻¹(E^0)`.
All these times are in the compact part up to `y = 1/2`, since the second half has its image in `O'`. Let `y*` be the last one. There is no point over `q`, since `P` omits `C e`. So `P(g' y*) = ê_k(u*)`, and by (F5) for the two paths `g'` and `β_k`: `g'(y*) = β_k(u*) + m`.
After `y*` the image is off `E^0` and tends to `C f`, so it is in `W` by (F1). Call this last part `γ`.

**The mark.** If `k = 1`, put `a₀ = b₁ + m` and `G = (β_1 + m)|_{(0,u*]}`, then `γ`. If `k = 2`, take `κ` from (F4) with `r` so small that `κ` lifts by `pr 0` into `O`. `κ` does not meet the flower: `pr 0 '' C e ⊆ F ∪ {q}` (reference to be given in Lean), and `κ` is in `W` except for its ends, which are on the rays, so it also misses `q`. So it lifts to `κ̃` in the strip from `β_2(σ₂) + m`; its end is over `ê_1(σ₁)`, so by (F5) it is `β_1(σ₁) + m'`. Put `a₀ = b₁ + m'` and
`G = (β_1 + m')|_{(0,σ₁]}`, then `κ̃` backwards, then `β_2 + m` from `σ₂` to `u*`, then `γ`. In both cases `G → a₀` at the start, `G` has the end of `g`, so `Thr a G`, and its image is on the rays or in `W`, never in `F`. The mark of `e1` is `a₀`. This is `Gap` at time 0.

## 4. Time `s`

`O`, `g`, `a₀`, `G` are chosen once, at time 0; nothing in section 3 depends on `s` or `Pt`. Let `Pt` be `Lifted`, `Z = pr (s p) ∘ Pt`. Then `f^{sP} ∘ Z = pr 0 ∘ P` (`Stg.turn`, `comp`), so a point with `Z ∈ E^s` is over `E^0`.

**(T)** *Let `β = β_k + m`, and let `Z(β(u)) ∈ closure W^s` for one `u`. Then `Z(β(u')) = e_k^s(u' / 2^{sP})` for all `u'`.* The curve `Z ∘ β` is mapped by `f^{sP}` to the ray `e_k`, so it is ONE ray `θ`, `2^{sP} θ ≡ e_k`. For `u' → 0` the curve `β` goes to the line, so by `Lifted.low` `Pt ∘ β` tends to the island of `e` and of no other petal,
and `Z ∘ β` to its projection: `pr (s p)` maps `Isl e` into `Il i s` (`Fl.isl_eq`, `Stage.li`, `Stg.turn`; `H.fl`, `H.turn` in WvR); the ray lands, since its image lands. By (F2) `θ ≡ e_k^s`, or the ray is in `F^s`, which is disjoint from `closure W^s`.
*(No injectivity of `f^{sP}` at `q_s` is used; (F2) replaces it.)*

* **`γ`.** `Z ∘ γ` is off `E^s`, connected, and tends to the island of `f` (`Lifted.far`), which is in `W^s` by (F1). So `Z ∘ γ ⊆ W^s`, and its start is in `closure W^s`. By (T) `Z ∘ (β_k + m)` is the ray `e_k^s`.
* **If `k = 1`** this is the mark of `e1^s` at `a₀`: `Rm` with the curve `v ↦ β_1(2^{sP} v) + m`.
* **If `k = 2`:** `Z ∘ κ̃` starts on `e_2^s`, is off `E^s` between its ends, and is in `W^s` near the start by (F3), so it is in `W^s`. Its end is `Z(β_1(σ₁) + m')`, in `closure W^s`. By (T) `Z ∘ (β_1 + m')` is the ray `e_1^s`. So `a₀` is the mark.
* `Z ∘ G` is on the rays `e_1^s`, `e_2^s` or in `W^s`, so it does not meet `F^s = Gs i (s+1)`. With the same `G` this is `Gap` at the time `s`. ∎

## 5. The four questions of the coordinator, and tests

1. *Last crossing:* the set of crossing times is closed in `(0,1)`, not empty by the horizontal segment, and has no points in the second half. Local finiteness is not used.
2. *The part after it starts at the mark side:* this is (F5), and it needs `NearS`. The start on the line is free in `Thr`, so the new curve `G` is in the class `a`.
3. *Closure of the outer sector, the end at the island of `e`:* (T). Another petal is excluded by `Lifted.low`.
4. *One choice for all times:* section 3 is before `s` and `Pt`.

Tests. `β^k α^m`: `NearS` fails, section 1; with `Near` only, `P(g' y*) = ê_k(u*)` is still true, but `g'(y*) = β_k(u*) + m` is not. `s = 0`: section 4 gives section 3 back (`Pt = P`).
`J ≥ 1`: `pr 0` is not injective on `U 0`, so `E^0` has other preimages in `U 0`; they are not in `O`, `O'`. In section 4 only "`Z ∈ E^s` implies `pr 0 ∘ P ∈ E^0`" is used, and `γ`, `κ̃` are off the whole set `(pr 0 ∘ P)⁻¹(E^0)`, so other preimages do no harm.

## 6. The Lean proof, and where it differs from the text

(F1) `outer`, `Stg.nb`, `Stg.isl_pet`; (F2) `ray_back` (WvT); (F3) `Dyn.side`; (F4) `Dyn.short_path`; (F5) `AC.collar_int` (WvS), with connected sets over `N` instead of paths; section 3 `Stg.zero`; (T) `one_ray`, `Stg.ray`, `Stg.step`; section 4 `Stg.times`, `gapEx`.

* `O'` is the preimage of `W` itself; it contains `L 0 f` by (F1). So the second half of `g` is over `W`, and `O'` needs no choice of `τ`.
* The horizontal segment starts at the point of `β_1` that has the height of `g(y₁)` (intermediate value theorem for the height only). So the curve STARTS with a crossing, and no crossing of a segment with a translate of `β_1` is needed.
* `pr 0 '' C e ⊆ closure F` is `Cx.flower` with `Cx.bsh_fr`.
* Time 0 is the case `s = 0` of section 4, with `Pt = P` (`lifted_mk`).
