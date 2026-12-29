# Notes behind the Lean files

These are the paper versions of arguments in `MLC/`, written by AI agents while the proof was made, and readings of them by other AI agents. **They are working notes, not a paper, and no human expert has read them.** They were not brought up to date after the Lean proofs were finished: remarks such as "open", "not proved" or "hypothesis" describe the day they were written. Where a note and Lean differ, Lean counts.

Only the notes that the Lean files cite, and some readings of these, are here. Some files name other working notes, test files or folders (`history/`, `tests/`) that are not included. Codes such as `a68c…` are the names of agents.

## Where to start

The final step that is not in the preprints (parameters of bounded satellite type):

1. `Chain.md`: the chain of statements, with what follows from what.
2. `AL-proof.md`, `AL-average.md`: the main estimate (AL); in Lean by the plan of `AL-blueprint-A.md`, `-B.md`, `-C.md`.
3. `DL-waves.md`, `DL-frame.md`, `DL-bridge.md`, `DL-depth.md`, `WaveBd-blueprint.md`: the wave argument.
4. `Bounds-blueprint.md`: bounded widths. `PartB-proof-2.md`, `PartB-widths.md`, `PartB-blueprint.md`: bounded widths give one point.

Older results that are proved here: `TunPackages-proof.md`, `TunCont-proof.md`, `TunRays-proof.md`, `LitRen-proof.md` (tuning), `Yoccoz-proof.md`, `WakeRoot-proof.md`, `RaysLand-proof.md` (rays), `Lyubich99-plan.md`, `Fibers-proof.md`. Files `*-check*.md` and `PartB-referee.md` are readings.

Results beyond the main theorem (27 and 28 December 2026): `Area-plan.md`, `Nonren-plan2.md` (zero area of the boundary), `Julia-lc-plan.md` (locally connected Julia sets), `DL-mixed-short.md`, `DL-ql-short.md`, `Beau-plan.md`, `Bushes.md` (a priori bounds and the horseshoe), `Copies.md` (scaling, unstable curves, hyperbolicity, universality, self-similarity), `Unbounded-plan.md` (primitive types of unbounded period).

[`Check-report.md`](Check-report.md) is about the checking of the Lean proof itself.

## References used in the Lean files

| Label | Source |
|---|---|
| [Jas26a] | M. Jaswal, *The size of primitive copies of the Mandelbrot set and local connectivity*, preprint 2026, doi:10.5281/zenodo.25506930 |
| [Jas26b] | M. Jaswal, *Local connectivity of the Mandelbrot set at satellite parameters with unbounded denominators*, preprint 2026, doi:10.5281/zenodo.25506943 |
| [Jas26d] | M. Jaswal, *Nearly neutral cycles of unicritical polynomials*, preprint 2026, doi:10.5281/zenodo.25506946 |
| [DL], [DL26] | D. Dudko, M. Lyubich, *MLC at Feigenbaum points*, Publ. Math. IHES 143 (2026), 97-141, doi:10.5802/pmihes.2 |
| [BR86] | L. Bers, H. L. Royden, *Holomorphic families of injections*, Acta Math. 157 (1986), doi:10.1007/BF02392595 |
| [DH85] | A. Douady, J. H. Hubbard, *On the dynamics of polynomial-like mappings*, Ann. Sci. ENS 18 (1985), 287-343 |
| [Dou86] | A. Douady, *Algorithms for computing angles in the Mandelbrot set*, in: Chaotic Dynamics and Fractals, 1986 |
| [Hub93] | J. H. Hubbard, *Local connectivity of Julia sets and bifurcation loci: three theorems of J.-C. Yoccoz*, 1993 |
| [Kah06] | J. Kahn, *A priori bounds for some infinitely renormalizable quadratics: I. Bounded primitive combinatorics*, arXiv:math/0609045 |
| [KL09b], [KL] | J. Kahn, M. Lyubich, *The quasi-additivity law in conformal geometry*, Ann. of Math. 169 (2009), 561-593 |
| [KL26], [KKL26] | arXiv:2601.21905, arXiv:2606.27272 |
| [Lyu97] | M. Lyubich, *Dynamics of quadratic polynomials, I-II*, Acta Math. 178 (1997), 185-297 |
| [Lyu99] | M. Lyubich, *Feigenbaum-Coullet-Tresser universality and Milnor's hairiness conjecture*, Ann. of Math. 149 (1999), 319-420 |
| [McM94] | C. McMullen, *Complex dynamics and renormalization*, Ann. of Math. Studies 135, 1994 |
| [Mil90], [Mil06] | J. Milnor, *Dynamics in one complex variable*, arXiv:math/9201272; third edition, 2006 |
| [Mil00], [Mil00b] | J. Milnor, *Periodic orbits, external rays and the Mandelbrot set*, Astérisque 261 (2000), arXiv:math/9905169 |
| [Pom92] | Ch. Pommerenke, *Boundary behaviour of conformal maps*, 1992 |
| [Sch00] | D. Schleicher, *Rational parameter rays of the Mandelbrot set*, Astérisque 261 (2000), 405-443 |
| [Sch04] | D. Schleicher, *On fibers and local connectivity of Mandelbrot and Multibrot sets*, 2004, arXiv:math/9902155 |

Labels such as [B2], [W], [Br], [AP] stand for notes in this folder; each file that uses them explains them, and the Lean files take them from the note that they name.
