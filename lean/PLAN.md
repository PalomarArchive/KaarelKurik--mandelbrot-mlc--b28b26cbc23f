# Map of the files

Which files of `MLC/` have which part of the papers. [Jas26b] is the satellite paper, [Jas26a] the paper on primitive copies, [Jas26d] the nearly-neutral paper. The table names the main files, not every helper.

| Paper | Files |
|---|---|
| Jas26a 2.1, 2.2, 2.4, 6.1-6.3, 7.4 | PlanarPairs, Funnel, FunnelHeight, Pseudo |
| Jas26a 3, 4 (Theorem 3.1) | Amplification, Walks (tools), CtA-CtC (the count), WalksB (its case in the paper), AmpFinal, Visits |
| Jas26a 5, A.2, A.3, 7.1, 7.3 | PrimModel, Thurston |
| Jas26a 5-9 | HybridCharts, BdF, HybridLeaf, Primitive, RenormCopy |
| Jas26a 9, 10 | PrimitiveSize, Charts, Return |
| Jas26a App. B (fiber criterion) | Fibers |
| Jas26b 2 | Chart, NoTwins, Crossing |
| Jas26b 3 | StripHarnack, Cylinder, Linearize, MultBound |
| Jas26b 4 | FiniteOrbit, SatRoot, RootCont |
| Jas26b 5 | AreaMap, Vertex |
| Jas26b 6 | CenterConfig, CenterBuild, CenterData, CenterThick, CenterInj, Embed, ArcOrder |
| Jas26b 7 | Moving |
| Jas26b 8 | Delay |
| Jas26b 9 | Shorten, Sectors, ArmTen |
| Jas26b 10 | Centers, ArmTen |
| Jas26b 11 | ArmLoop, OuterB, ArmWire |
| Jas26b 12 | LoopLength, Transport, Transport122, Transport33, Transport123, Transport124, Contain, ContainB |
| Jas26b 13, 14 | MultBound, JuliaWire, CopyMult, SiblingAngles, SiblingRays |
| Jas26b 15, 16 | RootCycle, Section15, NearRatio, NearRoot, FirstVariation, Collars |
| Jas26b 17 | Collars, ParamRays, RecordWire |
| Jas26b 18-20 | TwoCoords, CriticalOrbit, SiblingPassage, Sibling19, Sibling20 |
| Jas26b 21, 22 | Chains, Crossing, RecordWire |
| Jas26b App. A (Theorem 2.1) | NearNeutral, SatRoot, SatChart, LemmaA2, PropositionA3, Identity |
| Jas26d | NearNeutral, QuadDiff |
| plane topology used everywhere | Sides (from Tau Ceti: Janiszewski, full sets, two sides of a crosscut), StarRotA |

## After the papers

| Part | Files | Notes |
|---|---|---|
| Final theorem | Main | |
| Density of hyperbolicity, `interior M = Att` | HypA, HypB | not derived from local connectivity, but from rigidity and the cuts in `TrH` |
| `∂M` has area zero, almost every `c` is hyperbolic (`frontier_null`, `ae_attracting`) | ArA-ArZY, AsA-AsH | `Area-plan.md`, `Nonren-plan2.md`; the nonrenormalizable case by our own route |
| Disks of definite relative size in hyperbolic components near infinitely renormalizable `c`; at every scale for bounded type (`disks_inf`, `disks_bdd`) | DkA-DkD, on ArB, CpB, SmE, SnB | [Jaswal, Theorem 1.2]; satellite nests in a small copy: `tau_qs` instead of a quasiconformal extension; bounded type: compactness (`Wi.disk`, `disk_unif`) and `diam_step` instead of hyperbolicity |
| Julia sets are locally connected: bounded type, or infinitely many primitive levels (`Levels.lc`, `julia_lc`, `julia_lc_prim`) | JcA-JcG | `Julia-lc-plan.md`; finite cuts instead of puzzle pieces |
| Beau bounds for quadratic-like maps, the horseshoe, renormalization fixed points (`beau`, `exists_shoe`, `Shoe.embed`, `exists_ren_fixed`), with an exponential rate (`tow_rate`) | QbA-QbK | `Beau-plan.md`; compactness and rigidity (`rig_kf`); injectivity: `tow_inj`; rate: Schwarz's lemma along a path of maps of one class (`loc`) |
| Small copies of bounded type shrink exponentially (`copy_half`, `copy_exp`) | CpA, CpB, on ArZR-ArZW | `Copies.md`; one univalent coordinate for a sequence of levels in a family of parameters (`Wi.section`, `Wi.size`) |
| Scaling factor of one repeated word, and the period doubling cascade (`exists_scale`, `exists_feigenbaum`, `feigenbaum`) | CpC-CpG, `exists_wi_all` in ArZU, `tow_lim` in QbE | `Copies.md`, section 4; one slice for all levels, Vitali, Koebe |
| Unstable curve of the fixed point of a repeated word (`exists_unstable`) | CpH | `Copies.md`, section 5; Vitali in the slice, Koenigs |
| Unstable curves for all two-sided sequences of period `≤ b`, uniform constants (`exists_fan`) | CpI-CpL | `Copies.md`, section 6; slices for windows, compactness, Koebe, Vitali |
| Hyperbolicity of renormalization on the horseshoe of bounded type, between Banach slices (`exists_hyp`) | HyA-HyC | `Copies.md`, section 7; Schwarz's lemma on curves in the class, the unstable curves, growth against decay for the invariance |
| The scaling factor of a repeated word is the unstable eigenvalue; period doubling (`exists_eig`, `Eig.spec`, `feigenbaum_eig`) | HyD, on CpF-CpH | `Copies.md`, section 8; the slice of `Frm`, the changes of the coordinates (`Frm.trans`) |
| Tuning maps are conformal at the parameters of bounded type, along the small copies (`self_sim`); they are holomorphic on `int M` (`comp_hol`) | SmA-SmE, on CpI-CpK | `Copies.md`, section 9; heights of two classes in one slice never agree, Schottky's theorem |
| Theorem D of Dudko and Lyubich: tuning maps are `C^(1+δ)`-conformal at the parameters of bounded type, for all points of `M` (`self_sim_all`, `straight_sim`) | SnA-SnO, on SmA-SmE | `Copies.md`, section 10; escaping critical orbits move fast, chains between consecutive levels, hyperbolic metric |
| Domains on which one renormalization gains room (`Core.exists_dom`), and the splitting on them, invariant under one renormalization (`exists_hy1`) | HyH-HyK, HyM, on HyC and `core_two` in CpL | `Copies.md`, section 11; compactness of the space of sequences; restriction to a thinner slice |
| The horseshoe of bounded type is a compact hyperbolic set of one renormalization, one holomorphic map in one Banach space; the stable sets are the hybrid classes, the unstable sets holomorphic curves (`exists_hyp_one`) | HyE-HyG, HyL, HyO | `Copies.md`, section 11; finitely many slices and their product; cones for hyperbolic sets of holomorphic maps, shadowing for the shift |
| The scaling factor of a word, for period doubling Feigenbaum's `δ`, is the unstable eigenvalue of one renormalization (`exists_eig_one`, `feigenbaum_one`) | HyN, HyO, on HyD | `Copies.md`, section 11; the operator from one slice to another, which exists since all maps of the class converge |
| Universality: the scaling factor of a word, for period doubling Feigenbaum's `δ`, is the same in every holomorphic family of quadratic-like maps that meets each class at most once (`universal_fam`, `feigenbaum_univ`) | UvA-UvD, on ArF, SnB, ArO, HyD | `Copies.md`, section 12; heights over two base points compared by Schottky's theorem, renormalization of a family |
| Explicit families with the same `δ`: `z² + z³ u(z) + l`, `abs u ≤ 1/100`; each has every class exactly once (`pert_one`, `feigenbaum_pert`, `feigenbaum_cubic`) | UwA, UwB, on UvD | `Copies.md`, section 12; deformation to the quadratic family, Hurwitz's theorem |
| The dynamical plane: Feigenbaum's `α`, the Cvitanović-Feigenbaum equation; period tripling and `q`-tupling (`exists_dyn`, `feigenbaum_alpha`, `tupling`, `tripling`) | DyA-DyC | `Copies.md`, sections 14, 15 |
| A priori bounds for quadratic polynomials of every bounded type (`thmA`) | Mx* | `DL-mixed-short.md`, `DL-ql-short.md` |
| Bounds for the little bushes: quadratic polynomials (`widLe_all`), quadratic-like maps (`beau_wid`, `ren_wid`) | BwA-BwE | `Bushes.md` |
| Primitive types with no bound on the periods: beau bounds (`prim_beau`), contraction (`prim_exp`), horseshoe (`exists_pshoe`), small copies (`prim_geo`), unstable curves (`exists_pfan`) | UbA-UbF, UcA-UcH, UdA-UdJ | `Unbounded-plan.md` |
| A counterexample to Lemma 2.2 of Dudko and Lyubich, as we read it (`lemma_2_2_fails`); not used by anything else | Lemma22.lean (the statement, to be read alone), Lemma22Proof.lean | the heads of the files |
| From the wave bound to MLC | RzA to RzL, LyTop2, LyTop | `Chain.md` |
| Waves: the bound `Wd.WaveBd` | Wa* to Wz* | `WaveBd-blueprint.md`, `GapEx.md`, `W4-blueprint.md` |
| Alignment (AL): words of curves without homotopies | Nc* | `AL-proof.md`, `AL-blueprint-A.md`, `-B.md`, `-C.md` |
| Bounded widths: the two halves, the count for a tower | Fl*, Ct*, Cs* | `Bounds-blueprint.md` |
| Bounded widths give one point (Part B) | Bu*, Rd*, ReA to ReS | `PartB-blueprint.md`, `PartB-proof-2.md` |
| Yoccoz, outside a countable set; the transversal lemma | YzA and the following | `Yoccoz-proof.md` |
| Boundary parameters, graphs of hybrid classes | Ly*, Lg* | `Lyubich99-plan.md` |
| Tuning, Douady-Hubbard | Tn*, Tun* | `TunPackages-proof.md`, `TunCont-proof.md`, `TunRays-proof.md` |
| The hypothesis in the words of Dudko and Lyubich | Ck* | |

## Open

* No human expert has read the part that replaces Theorem B.
