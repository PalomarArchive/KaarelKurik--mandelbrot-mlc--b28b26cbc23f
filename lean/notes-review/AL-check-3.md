# Second reading of `R4.md`, section G: the analytic half (G1, G2, G3, G5-G8)

Reader: a694… (author of `ClaimA-second.md` and of the first section of `R4.md`). By hand, 23 Dec 2026; nothing in Lean, no numerical test. Independent of a68c….
Read against `DL-depth.md` as it is now ((i) `K/2 ≤ W_i ≤ 2K`, (iii), (iv)).

**Result: the analytic half holds. No step fails.** Three places need a sentence more than is written (R-a, R-b, R-c), and there is one slip in a constant: `2b+3+150b` is **`T = 152b+3`**, not `153b+3` (harmless: every larger `T` works too).
**R4 is absent** (last but one section).
**Not read by me:** G4 and section C (alignment, V1-V3 with periodic lifts). G6-G8 use their conclusion: *at times `t ≤ lp` each piece of a good leaf is trivial for the flowers or an arc of one star.* So (AL) is proved on paper only if that half holds as well.

| step | verdict |
|---|---|
| G1.1, G1.2, G1.4, `|S_♭| ≤ (2b+3)p` | holds |
| G1.3 | holds; details added |
| G2 (a), (b), (c) | hold, uniformly in the conformal structure and in `k`; (c) needs R-a |
| G3 | holds; R-b (degree factor) |
| G5 | holds |
| G6 | holds, given alignment and V4; V4's induction step written out |
| G7 | holds; constants checked |
| G8 | holds; R-c (passage from `𝕌^N` to `𝕌^{sp}`) |
| order of constants | holds, no circle |

## G1
* **G1.3.** `ι^k` maps `𝕌^k∖C` to `𝕍∖C`, since `(ι^k)⁻¹(C) = C` ([Br], (1.2)); it is an isomorphism on `π₁` (loops around the `C_i`) and the identity near `C`. So `h` extends to the intervals over `C` and maps `I, J` to the intervals of the class `ισ`.
  Let `β` be a simple dual curve that ends at interior points of the two complementary arcs (almost all do). Its closure misses `Ī, J̄`. `h⁻¹(β)` is a closed 1-manifold, and it meets every path from `I` to `J`. No component is a circle: `h` restricted to a component is a local homeomorphism into an arc, so injective. So the components are proper arcs, locally finite near every path, and one of them, `β̃`, separates `I` from `J` (arcs that do not separate can be bypassed).
  `h` is injective on `β̃`, so (W3) applies with the right length: `W*(𝕍) ≤ W({h(β̃)}) ≤ W({β̃}) ≤ W*(𝕌^k)`. Hence `W(𝕌^k) ≤ W(𝕍)`. ∎
  The behaviour of `h` at the outer boundary of `𝕌^k` does not enter. That `h` is not injective does not enter either. (The proof by Dirichlet integrals, `u ↦ u∘h`, would fail here because of the multiplicity; duality is the right tool.)
* The same proof for whole boundary lines gives `Ŵ_e(𝕌^k) ≤ Ŵ_e(𝕍)` for flower classes. This is used in G5.
* **G1.4.** A curve from `I` to `J` separates `I'` from `J'`. With `σ = σ'` it shows that `W(σ) > 1` implies `σ` simple.
* **Count.** Vertices = `qp` sides. Faces: `p` flowers of degree `q`, one face with `∂𝕍` of degree `≥ 1`, the others of degree `≥ 3`. Euler gives `E ≤ 2qp + 3p - 4`, hops included.

## G2
`S = 𝕌^k∖C` is a sphere with `p+1` holes for every `k`, all ideal boundary components are circles, `χ = 1-p < 0`. So the constants of the quoted results depend on `p` only.
* **(a)** [Jas26a, 3.2] with `α_j` = *all* oriented arcs of positive weight at `C_i` (`r ≤ 6p`): the rest has width `≤ W(E) - X|_E + 2r`. By 2.3(d) each difference is `≥ 0` and the sum is `O(p)`, so each one is `O(p)`. Lemma 3.2 is about all nontrivial paths, also in classes that are not embedded. ✓ (2.3(d) is itself quoted, from [KL26, 3.9], [KKL26, A.3]; I did not read those.)
* **(b)** The base of the core embeds in the circle at `C_i`, which has `q` accesses to the cusp. ✓ Paths with an end in `[0,1]`: metric 1 on `[0,2]`, width `≤ 2`; four such families, `≤ 8`. ✓ The others: `≤ (q+1)²` classes, each `≤ 1`. Sum over `≤ 3p` classes `e`: `O(pq²)`. ✓
* **(c)** A path from `I` that ends beyond `gI` has horizontal displacement `≥ W_i`: start `< sup I`, end `≥ sup I + W_i`. Area `W_i`, so width `≤ 1/W_i` in each direction. ✓
  **R-a.** Here `W_i = W_i(𝕌^k)`, and `W_i ≥ 1` must be said: the lift of `ι^k` to the annular covers has degree 1, so `W_i(𝕌^k) ≥ W_i(𝕍) ≥ K/2`.

## G3
* *Incomplete lifts.* `ι^N` is a local homeomorphism, so a maximal lift that is not complete leaves every compact set. After its last point on `C_i^{(N)}` it is a path from there to `∂𝕌^N`. That is (ii). (W3) for `ι^N`: mass of leaves `≤` width of lifts `≤ δ₁K`. ✓
* *Light pieces.* **R-b.** G2 bounds the width of the *images* under `𝐟^t`; (W3) gives `W(images) ≤ W(pieces)`, the wrong direction. Repair: the pieces that start on one side of `(𝐟^t)⁻¹(C)` are determined by their images, and a metric for the images, pulled back by `𝐟^t`, has at most `2^t` times the area. So per side the width is `≤ 2^t·O(pq²)`, and in total the light leaves have mass `≤ (N+1)·2^N·qp·2^N·O(pq²) = O_p(1)`. ✓ The same factor belongs in G5 (exceptional leaves).
* *Returns to `C_i^{(t)}∖C_i`.* Harmless: the sum is over all sides of all islands at time `t`, not over the start of the leaf. ✓
* *Consistency.* Good means `W > 1` in `𝕌^{N-t}∖C`; by G1.3 then `W > 1` in `𝕍∖C`, so the class is in the one set `S_♭`. The light classes are light in `𝕌^{N-t}∖C`, where G2 is applied. Nothing is compared in the other direction. ✓
* *Finiteness.* Nontrivial pieces that are not hops have diameter bounded below. Hops can accumulate only at a cusp, and leaves through one of the finitely many cusps have mass 0. ✓

## G5
* Weights: by G1.3 for flower classes even `W_e(𝕌^{N-t}) ≤ W_e(𝕍)`. ✓
* Length `≥ 1` if both ends are in `[2, Ŵ-2]`; the rest (also all `e` with `Ŵ_e ≤ 4`) is `O_p(1)`, with R-b. ✓
* Different lifts of rectangles are disjoint. A lift of `R_e`, `e` an arc of the star at `z`, runs past exactly one `y ∈ (𝐟^t)⁻¹(z)`, and at each `y` there is exactly one lift of each `R_e`: the star arcs lie in a simply connected region, a disk at `z` with one arm to each flower, without critical values. So stars at different `y` have disjoint support, and the area of one is `Σ_e W_e`. ✓
* Area of a star `≤ ½ Σ_{i} W_i ≤ bK` with (i) as it is now; `(3b/2)K` is safe.

## G6
* *Every leaf has a piece in the star of each `y`:* islands and star arcs at `y' ≠ y` do not cross the rays at `y`; so only a piece in the star at `y` changes the sector of `y`. `C_{a'}` is in the sector of `y` that contains `x`, because the other sectors of `y` are inside the sector `a` of `x`. The same argument at `x` itself gives the piece in the star at `x`. So `l+1` disjoint stars. ✓
* **V4, step `j → j+1`** (short in `ClaimA-check-2.md`). Let `y ≠ x` be the boundary point of `Ω^p` that separates `x` from `C_a`, and `y_1..y_j` the points for `C_a` at time `jp`. The part `Σ_i` of `Ω_a` between `x` and `y_i` contains no critical value (these are in `C_a`) and no other center (`x' ≠ x` is in another component of `K∖C_a`). So its lift at `x` is univalent and does not have `y` on its boundary. So the lifts of the `y_i` next to `x` separate `x` from `y`, also when `y` is mapped to `x` itself (this happens, for `Ω_1`). ✓
* Series Law: `m ≤ (l+1)A/(l+1)²`. `3p·(3b/2)/(150b) = 0.03p`. ✓

## G7
* `2X^h + X^v = ΣW_i - O(p)` (each defect is `≥ 0`, so the outer end may be left out). `X^v ≤ W(𝕍∖B)`. ✓
* Horizontal leaves that are good are star arcs (time 0). Inner stars carry `≥ (0.25 - 0.01 - 0.03 - δ₁)pK - O_p(1) ≥ 0.2pK` for `p ≥ 100`, `δ₁ < 1/100`; for `j = 0` the `0.01` is replaced by `O(1)/K`. There are `p/q_*` inner stars. ✓
* `L ≥ 1`: `x` separates `C_a` from `C_{a'}`; argument of G6. `𝐟^t(x) = x`, so the area at `x` is `X + O_p(1)` with the *same* `X`. With `y ≥ X - bδ₁K - O_p(1)`: `(y+y₁)² ≤ y·area` gives `2y₁ ≤ bδ₁K + O_p(1)`. ✓
* Non-neighbours: with `L = 1` the piece goes from `C_a^{(t)}` to `C_b^{(t)}` directly (V4, inner case: these are the islands next to `x`). All these pieces are in one lifted class, so their width is `≤ Ŵ_{e'}(𝕌^{N-t}) ≤ Ŵ_{e'}(𝕍)` by G1.1-G1.3, no degree factor; and `Ŵ_eŴ_{e'} ≤ 1`. ✓
* Neighbours: `≤ q_*` arcs, `≤ q_*` heavy others: `W(R) ≥ K/5 - 2bδ₁K - O_p(1) ≥ K/6`, if `δ₁ ≤ 1/(100b)`. ✓

## G8
* First nontrivial piece outside the star at `x`: before it the leaf has only visited islands `C_i^{(t)}`, `i ∈ Q`. ✓
* `deg(𝐟^{sp} | C_i^{(sp)}) = 2^s` (each `C_{i+k}^{(sp-k)}` contains only one `C_r`, and `0 ∈ C_0`). Area at the `≤ b` islands `≤ b·2^s·(3K + O(p)) ≤ D_bK`. Only horizontal rectangles are needed. ✓
* `(y+θy₂)² ≤ y·area` gives `2θy₂ ≤ bδ₁K + θ²D_bK + O_p(1)`; `θ = (bδ₁/D_b)^{1/2}`. ✓
* **R-c.** (AL) speaks of the lift by `ι^{sp}` to `𝕌^{sp}` and of `(𝐟^{sp})⁻¹(C) ⊂ 𝕌^{sp}`; G works in `𝕌^N`. Let `ι' : 𝕌^N → 𝕌^{sp}`, `ι^N = ι^{sp}∘ι'`. Then `𝐟^{sp}∘ι' = ι^{N-sp}∘𝐟^{sp}` (both are lifts of the same map and agree near `C`), and `(ι^{N-sp})⁻¹(C) = C`. So the preimage of `(𝐟^{sp})⁻¹(C)` under `ι'` is `(𝐟^{sp})⁻¹(C)`: the hits are the same, trivial pieces stay trivial, and the class of the star piece goes to the class of `R^{(s)}`. ✓
* **An explicit constant.** `δ₁ = δ²/(400·b·D_b) = δ²/(1600·b²·2^{4b+4})`: the leaves lost for `s = 1` and `s = s₀` together are `≤ 2bδ₁K + 2(bδ₁D_b)^{1/2}K + O_p(1) ≤ (0.11)δK + O_p(1) < δK/6 ≤ δW(R)`. It also satisfies `δ₁ ≤ 1/(100b)`.

## Is R4 really absent?
Yes. R4 was: weights of a surface with *enlarged* islands `C^{(N-t)}` were bounded by weights with islands `C`. Here:
* the image surfaces are `𝕌^{N-t}∖C`; the large islands `(𝐟^t)⁻¹(C)` occur only upstairs, where the covering `𝐟^t` takes them back to `C`;
* the only comparison between surfaces is G1.3, with the same islands `C` and a smaller disk;
* no step counts leaves from the *base* `C_i^{(t)}`. The mass is always that of leaves of `𝕍∖C`; the islands `C_i^{(t)}` enter in G8 only through an area, with the factor `2^s`, `s ≤ 4b+4`.
The price is the sum over all islands in G3, a factor `2^{2N}`. It is allowed only because `K₀` may depend on `p`. So this does not give the uniform Claim A, as section G says.

## Order of constants in `DL-depth.md`
`T = 152b+3 ≥ 10b` depends on `b` only; `lp ≥ s₀p`. `δ₁` depends on `b, δ`. All `O_p(1)` and the condition `K ≥ K₀` depend on `b, δ, p` with `p ≤ b^m`, so on `b, δ, m`. `K₀` is chosen after `m`, before `K₁`. So `λ → δ → (T,δ₁) → p₀ → m → K₁` is respected.
`p ≥ 100 or j = 0`: in Proposition 6, `n ≥ m` gives `p ≥ 2^m ≥ p₀ ≥ 100`, and `n < m` gives `j = 0`. So **(AL) should be stated with this restriction**; Proposition 6 uses no other case.
(iv) is not used. (i), (ii), (iii) are.

## What rests on what
* On G4 / section C / V1-V3 with periodic lifts: G6, G7, G8. Not read by me.
* On quoted results: [Jas26a, 2.3(a), (d), 3.2]. I read 3.2 with its proof; 2.3(d) is quoted there.
* On V4: checked above for the step; the start `j = 1` and the inner case read, no error.
* On `DL-bridge.md`, section 1, (1.2): used at every comparison.
