# Hostile reading of `DL-bridge.md` (the points named by the coordinator)

Reader: the author of `ClaimA-proof.md` / `ClaimA-check.md`. By hand, one reading, nothing in Lean. Read: `DL-bridge.md` (version of 23 Dec, 11:15, with section 4 marked OPEN), `DL-waves-check.md` (a full second reading of sections 1-3, 5 of `DL-bridge.md`, by another agent), `ClaimA-second.md`. `DL-waves.md` itself I did not check; nothing below depends on a claim of mine about it.

## Verdict

* **Sections 1-3 and 5 hold**, with the two repairs of `DL-waves-check.md` (R1: (1.1); R2: [W, Lemma 7 (b)]). I redid the points below and agree with that reading. So *the form of Claim A in `ClaimA-check.md`, section 6, implies `w_n < K₁(b)` for all `n`*, given (GR) and [W].
* **Section 4 is open**, as its author now says: it takes over R4. Its arguments (4.1)-(4.3) are correct *given* the weight comparison.
* **The disagreement on 5(c) is decided: there is no mixed term.** The author of `DL-bridge.md` agrees and has corrected his note.

## 1. The lift `ι^k` (section 1)

Exists. On `𝕌^k∖Y_k` the inclusion lifts, since a loop around `Y_k` is homotopic in `V∖𝔅^{n-1}` to a loop around `B` (`Y_k` contains no other bush of level `n-1`). On a neighbourhood `O∖B` take the lift that is the identity near `B`. The two agree on the ring `O∖Y_k`: both are lifts of the same map, they agree at one point, and the ring is connected. (The note did not say why; `DL-waves-check.md`, item 2, gives the same reason.) (1.2) and (1.4) hold. For (1.4) one also needs "trivial below ⇒ trivial above": a loop that goes to a power of the peripheral loop is that power, by injectivity. True.

## 2. Step (ii) of section 3

Holds. `B_a^{(s)} ⊂ Y_m` and `ρ_m^{-1}(Y_m) = Y_m` with `ρ_m` injective there, so the end `ŷ` is the point `y` itself, on the copy of `B_a^{(s)}`; a second sheet cannot occur. The map of universal covers is the identity on the line over `∂^c B_a` and commutes with the translation, so `c_s(ŷ) = c_s(y)`. Every use of (W3) in section 3 is in the right direction, `W(ρ∘Γ) ≤ W(Γ)`: in (i) the downstairs `α_a` are bounded by their lifts, in (ii) the parts `ρ_m∘κ` by the `κ`.

## 3. 5(c) of `ClaimA-second.md` and (4.1): the mixed term

The leaves of one canonical rectangle are disjoint, and the pieces of one leaf are disjoint. Choose on each leaf one star piece; let `ρ₁` be the extremal metric restricted to the union of the chosen pieces, and `θρ₂` restricted to the union of the other pieces. The two supports are disjoint (measurable: unions of leaf segments between hits of a closed set). Restriction does not increase areas and does not change the length of a piece in its own metric. So the area is `≤ area(ρ₁) + θ² area(ρ₂)`, with **no mixed term**, and the exponent `1/2` of `ClaimA-second.md` is right. (4.1) with the set `O` and exponent `1/3` is also correct; the exponent does not matter.

## 4. (i1)-(i3) and (4.1)-(4.3)

* (i1) = R3, items 2 and 5 of `ClaimA-check.md`, with the escaping part of `ClaimA-second.md`, 5(d). (i2) and "area `≤ X_x`" in (4.1) are R4 itself: the rectangles of the star classes at time `t` are lifts of those of `U_{N-t}∖B^{(N-t)}`. (i3) is 5(a), also R4.
* (4.2): the idea (the rotated arc crosses) is right; the bound `X_e ≤ y + ε₁w + 2` reads the weight of `e'` in `U_{N-t}∖B^{(N-t)}`, so it is R4 again.
* (4.3): holds given (4.1). I checked the one step that is not R4: *`f^{-sP}(𝔅^n) ∩ E_a = B_a^{(sP)}`*. `f^{sP}` maps `E_a` onto `B_a^{(N-sP)}`, which contains no flower but `B_a`; its critical values lie in `B_a`; the parts of `B_a^{(N-sP)}` outside `B_a` are trees attached at single points and lift homeomorphically, each to one component of the preimage of `B_a`; as `E_a` is connected, this preimage is connected. ∎
* **If (CNT) of `R4.md` (second section) holds,** section 4 should be rewritten with leaves of `V∖B`: then (i2) is the local width `≤ w` of `V∖B` itself, and "area `≤ X_x`" follows from Lemma S there.

## 5. What I did not check

[W] (`DL-waves.md`); (GR) (`DL-frame.md`, section 2); [DL, Prop. 2.7], which the note quotes for (GR) and which `DL-frame.md` replaces.
