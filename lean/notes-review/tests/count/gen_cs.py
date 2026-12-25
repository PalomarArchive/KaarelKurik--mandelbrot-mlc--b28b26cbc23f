"""Generates MLC/CsB.lean, MLC/CsC.lean, MLC/CsD.lean from MLC/Surface.lean (sections 8, 10, 12) for `Ct.FrameS`.
Run in the folder lean/. Every replacement has an asserted count, so a change of Surface.lean is noticed."""
import re
src = open('MLC/Surface.lean').read()
def between(a, b, incl_b=False):
    assert src.count(a) == 1, (a, src.count(a)); i = src.index(a)
    j = src.index(b, i); return src[i:j + (len(b) if incl_b else 0)]
def rep(t, pairs):
    for a, b, k in pairs:
        assert t.count(a) == k, (a, t.count(a), k); t = t.replace(a, b)
    for bad in ['F^[', 'CV F', 'R.dbl.', 'level ', 'Tn F', 'R.cyc', 'Frame F']: assert bad not in t.replace('CVS F', ''), bad
    return t
HEAD = '''import MLC.%s

/-!
# %s
-/

open Set Filter Topology Complex Metric Function%s
open scoped Real%s
open scoped Classical

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw

namespace FrameS
variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} (R : FrameS F x₀ K n)%s
'''
TAIL = '\nend FrameS\nend MLC.Ct\n'
GEN = 'GENERATED from section %s of `MLC/Surface.lean` by `notes-review/tests/count/gen_cs.py`: '
# section 8
t = between('/-- the critical values of `F^n` in the normal form -/', '/-- the components of `g⁻¹(B_i)` -/')
t += between("/-- the component of `z` -/\nnoncomputable def disk", '/-- the component of `g⁻¹(𝒦)` in a disk -/')
t = rep(t, [
 ('F^[k + 1] x₀', 'ft F 0 (k + 1) (x₀ k)', 3), ('F^[n]', 'ft F 0 n', 17), ('CV F x₀ n', 'CVS F x₀ n', 7),
 ('(R.dbl.cov_iter n)', '(ft_cov R.dbl n)', 1), ('(R.dbl.isOpenMap_iter n)', '(ft_isOpenMap R.dbl n)', 1), ('(R.dbl.cont.iterate n)', "(ft_cont' R.dbl 0 n)", 1),
 ('R.dbl.finite_pre', 'ft_finite_pre R.dbl', 3), ('level R.dbl R.cyc R.nbds', 'R.lev R.nbds', 2), ('have := R.cyc.cv k; push_cast at this; exact R.sub _ this', 'exact R.sub _ (R.crit_ft k)', 1),
 ('`g = F^n`', '`g = F 0 ∘ ⋯ ∘ F (n-1)`', 1), ('F^{k+1}(x₀)', '(F 0 ∘ ⋯ ∘ F k)(x₀ k)', 1), ('`F^n`', '`F 0 ∘ ⋯ ∘ F (n-1)`', 1)])
open('MLC/CsB.lean', 'w').write(HEAD % ('CsA', 'The sheets of the frame of a tower, and their monodromy\n\n' + GEN % '8' + 'the same statements and proofs for `Ct.FrameS`,\nwith `ft F 0 n = F 0 ∘ ⋯ ∘ F (n-1)` in place of `F^n`.', '', '', '\n') + '\n' + t.rstrip() + '\n' + TAIL)
# section 10
t = between('/-- families of points of one fiber of `g`, one for each sheet -/', 'end Frame\nend MLC.Surf\n\nend\n\nsection\nopen Set Filter Topology Complex Metric Function MeasureTheory\nopen scoped Real Classical ENNReal\n\nnamespace MLC.Surf\n\n/-! ## 11.')
t = rep(t, [
 ('''  refine R.Ψ.isProperMap.comp ?_
  have h : ∀ n, IsProperMap F^[n] := fun n => by
    induction n with
    | zero => exact isProperMap_id
    | succ n ih => rw [iterate_succ]; exact ih.comp R.dbl.proper
  exact h n''', '  exact R.Ψ.isProperMap.comp (ft_proper R.dbl 0 n)', 1),
 ('F^[k + 1] x₀', 'ft F 0 (k + 1) (x₀ k)', 2), ('F^[n]', 'ft F 0 n', 2), ('R.dbl.finite_pre', 'ft_finite_pre R.dbl', 1), ('(R.dbl.locHomeo_iter n)', '(ft_locHomeo R.dbl n)', 1),
 ('def deg ', 'def mdeg ', 1), ('deg_eq', 'mdeg_eq', 1), ('R.deg o', 'R.mdeg o', 1), ('rw [deg,', 'rw [mdeg,', 1)])
open('MLC/CsC.lean', 'w').write(HEAD % ('CsB', 'The Galois closure for the frame of a tower\n\n' + GEN % '10' + 'the same statements and proofs for `Ct.FrameS`.\nThe order of the stabilizer (`Surf.Frame.deg`) is `mdeg` here, since `FrameS.deg` is the degree on a disk.', '', '', ' (o : R.Sheet)\n') + '\n' + t.rstrip() + '\n' + TAIL)
# section 12
t = between('/-- The surface `Σ`, without the fibers over the critical values. -/', 'end Frame\nend MLC.Surf')
t = rep(t, [('F^[n]', 'ft F 0 n', 1), ('(R.dbl.cont.iterate n)', "(ft_cont' R.dbl 0 n)", 1)])
open('MLC/CsD.lean', 'w').write(HEAD % ('CsC', 'The area on the Galois closure for the frame of a tower\n\n' + GEN % '12' + 'the same statements and proofs for `Ct.FrameS`.', ' MeasureTheory', ' ENNReal', ' (o : R.Sheet)\n') + '\n' + t.rstrip() + '\n' + TAIL)

# SurfaceTrimC, sections 6 and 7
src = open('MLC/SurfaceTrimC.lean').read()
def sub_K(t):
    t = re.sub(r'\bK (?=[ij]\b)', 'K 0 ', t); t = re.sub(r'\b(Vt|Vc|Nbds) K\b', r'\1 (K 0)', t)
    t = re.sub(r'R\.cyc\.(compact|conn) i', r'R.cyc.\1 0 i', t)
    t = t.replace('Continuous F^[n]', 'Continuous (ft F 0 n)').replace('IsCoveringMapOn F^[n]', 'IsCoveringMapOn (ft F 0 n)').replace('(G := F^[n])', '(G := ft F 0 n)')
    return t.replace('Tn F K n', 'TnS F K n').replace('F^[n]', 'ft F 0 n')
def rep2(t, pairs):
    for a, b, k in pairs:
        assert t.count(a) == k, (a, t.count(a), k); t = t.replace(a, b)
    for bad in ['F^[', 'R.tow', 'R.comp', 'level ', 'Cyc F', 'Frame F x₀ K', 'card_fiber', 'cyc.cv']: assert bad not in t.replace('FrameS', '').replace('CycS', ''), bad
    return t
a = sub_K(between('/-- **An annulus around `K_i` has annular preimages**', 'end Thin'))
a = rep2(a, [
 ('theorem conn_diff [NeZero p] (B : Dbl F x₀) (C : Cyc F x₀ K) {W : ZMod p → Set ℂ} (N : Nbds (K 0) W)', 'theorem conn_diffS [NeZero p] (R : FrameS F x₀ K n) {W : ZMod p → Set ℂ} (N : Nbds (K 0) W)', 1),
 ('level B C N i n z hz', 'R.lev_Tn N i z hz', 1), ('B.cont.iterate n', "ft_cont' R.dbl 0 n", 1), ('isClosed_un C', 'isClosed_unS R', 1), ('(B.proper_iter n)', '(ft_proper R.dbl 0 n)', 1),
 ('B.isOpenMap_iter n', 'ft_isOpenMap R.dbl n', 1), ('(C.compact i)', '(R.cyc.compact 0 i)', 3)])
b = between('/-- The annular covers of `U \\ 𝒦` at the `K i`, for a frame.', '/-- the thin disk `B\'_i`, cut out')
b += between('/-- `t₀` is small:', 'omit T in\nlemma exists_min') + between('lemma exists_thin [NeZero p]', 'omit T in\nlemma Vt_mono') + between('lemma compact_Vc', 'omit T in\nlemma convex_S')
b += between('/-- **The annular cover at a disk `Y`**', 'end Strips\nend Strips')
b = sub_K(b)
b = re.sub(r'\bStrips\b', 'StripsS', b); b = re.sub(r'\bThinAt\b', 'ThinS', b); b = b.replace('Frame F x₀ K n', 'FrameS F x₀ K n').replace('isClosed_un R.cyc', 'isClosed_unS R')
b = rep2(b, [
 ('  sub : ft F 0 n ⁻¹\' U ⊆ U\n', '', 1), ('cov_off R.dbl R.cyc n', 'cov_offS R', 1), ('R.dbl.cont.iterate n', "ft_cont' R.dbl 0 n", 1), ('level R.dbl R.cyc N i n z₀ hz₀\'', 'R.lev_Tn N i z₀ hz₀\'', 1),
 ('conn_diff R.dbl R.cyc N', 'conn_diffS R N', 1), ('(R.dbl.proper_iter n)', '(ft_proper R.dbl 0 n)', 1), ('R.tow.deg n (R.comp Y)', 'R.deg Y', 2),
 ('''    have hncv : ∀ l < n, F^[l + 1] x₀ ≠ P i z₁ := fun l _ h1 => (T.maps i (hS0 hz₁)).2 (h1 ▸ mem_iUnion.2 ⟨_, R.cyc.cv l⟩)
    obtain ⟨u, huT, huY⟩ := R.exists_comp Y
    obtain ⟨hfin, hcard⟩ := card_fiber R.dbl R.cyc R.nbds hyW n hncv u huT (hYc u huY)
    rw [hYcomp u huY] at hfin hcard
    have hcard' : R.deg Y = (Y.1.2 ∩ ft F 0 n ⁻¹' {P i z₁}).ncard := by rw [hcard, R.comp_eq Y huT huY]; rfl
''', '    have hfin := (Y.fib R (P i z₁)).1\n', 1),
 ('    have hyW : P i z₁ ∈ R.W i := hW i (.inr ⟨z₁, hz₁, rfl⟩)\n', '', 1),
 ('    · rw [hcard\', ← Finset.card_range k, ← Set.ncard_coe_finset]\n', '    · refine le_trans ?_ (R.fib_le_deg Y (P i z₁))\n      rw [← Finset.card_range k, ← Set.ncard_coe_finset]\n', 1)])
head = '''import MLC.CsE

/-!
# Thin disks and annular covers for the frame of a tower

GENERATED from sections 6 and 7 of `MLC/SurfaceTrimC.lean` by `notes-review/tests/count/gen_cs.py` (except the first four lemmas and the last theorem).
`conn_diffS`: a full island does not separate the disks of its preimage. `StripsS`, `ThinS`: `Surf.Strips`, `Surf.ThinAt` for `Ct.FrameS`; the field `sub` is not needed.
`StripsS.exists_Q`: the annular cover at a disk; its period is at most `FrameS.deg`. **`StripsS.covers`: `CoversS` exists.**
-/

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real
open scoped Classical

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S isOpen_S S_mono)
open MLC.Surf.Strips (exists_min Vt_mono Vt_sub_Vc Vc_sub_Vt convex_S)

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ}

/-- the preimage of the islands of the base -/
def TnS (F : ℕ → ℂ → ℂ) (K : ℕ → ZMod p → Set ℂ) (n : ℕ) : Set ℂ := ft F 0 n ⁻¹' ⋃ i, K 0 i

lemma isClosed_unS [NeZero p] (R : FrameS F x₀ K n) : IsClosed (⋃ i, K 0 i) := isClosed_iUnion_of_finite fun i => (R.cyc.compact 0 i).isClosed

lemma cov_offS (R : FrameS F x₀ K n) : IsCoveringMapOn (ft F 0 n) (⋃ i, K 0 i)ᶜ :=
  (ft_cov R.dbl n).mono (compl_subset_compl.2 (by rintro _ ⟨k, -, rfl⟩; exact mem_iUnion.2 ⟨_, R.crit_ft k⟩))

lemma FrameS.lev_Tn (R : FrameS F x₀ K n) {W : ZMod p → Set ℂ} (N : Nbds (K 0) W) (i : ZMod p) (z : ℂ) (hz : ft F 0 n z ∈ W i) :
    Cell (connectedComponentIn (ft F 0 n ⁻¹' W i) z) ∧ IsConnected (connectedComponentIn (ft F 0 n ⁻¹' W i) z ∩ TnS F K n) := by
  have h := R.lev N i n z hz
  have e : connectedComponentIn (ft F 0 n ⁻¹' W i) z ∩ TnS F K n = connectedComponentIn (ft F 0 n ⁻¹' W i) z ∩ ft F 0 n ⁻¹' K 0 i := by
    ext y; refine and_congr_right fun hy => ⟨fun h1 => ?_, fun h1 => mem_iUnion.2 ⟨i, h1⟩⟩
    exact (N.inter i).subset ⟨(connectedComponentIn_subset _ _ hy : y ∈ ft F 0 n ⁻¹' W i), h1⟩
  rw [e]; exact h

'''
tail = '''/-- **The annular covers at all disks exist.** -/
theorem covers [NeZero p] {t₀ : ℝ} (H : ThinS R U h P t₀) : Nonempty (CoversS R h P t₀) := by
  choose Q h1 h2 h3 k h4 h5 h6 h7 using fun Y => T.exists_Q diskChart H Y
  exact ⟨⟨Q, k, h1, h2, h3, h4, h5, fun Y m => h6 Y m, h7⟩⟩

end StripsS

end MLC.Ct
'''
open('MLC/CsF.lean', 'w').write(head + a.rstrip() + '\n\n' + b.rstrip() + '\n\n' + tail)

# SurfaceTrimD, `closed_part`, and SurfaceTrimE, section 13, without the leaves
src = open('MLC/SurfaceTrimD.lean').read()
d = between('/-- the part of a disk of the frame over a compact subset of `B_i` is closed -/', 'end Strips\n\n/-! ## 10.')
src = open('MLC/SurfaceTrimE.lean').read()
e0 = between('/-- Lifts through the universal covering `P i`. -/', 'theorem exists_covers')
e1 = between('lemma disk_over (Y : R.Disk)', 'section Gaps')
e2 = between('omit T in\nlemma Fine.Vc_sub', '/-- The first segment of a trimmed lift is not trivial')
def sub_S(t):
    t = t.replace('(F^[n] (γ d)', '(ft F 0 n (γ d)')
    for a, b in [('InDisk', 'InDiskS'), ('LiftOn', 'LiftOnS'), ('Covers', 'CoversS'), ('Fine', 'FineS')]: t = re.sub(r'\b%s\b' % a, b, t)
    t = re.sub(r'\bFineS R hn U\b', 'FineS R U', t)
    t = t.replace("Strips.cov' R", "StripsS.cov' R")
    return re.sub(r'R\.dbl\.cont\.iterate n', "ft_cont' R.dbl 0 n", sub_K(t))
hd = '''import MLC.CsF

/-!
# The scales, and lifts of gaps, for the frame of a tower

GENERATED from `closed_part` in `MLC/SurfaceTrimD.lean` and section 13 of `MLC/SurfaceTrimE.lean` by `notes-review/tests/count/gen_cs.py`, except `FineS` and `exists_fineS`.
`FineS` has no field about the primary disks: in the tower the counted part of a lift starts at its LAST visit to a primary disk. What mentions the leaves (`triv_low`, the walk) is not here.
-/

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real
open scoped Classical

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S isOpen_S S_mono)
open MLC.Surf.Strips (exists_min Vt_mono Vt_sub_Vc Vc_sub_Vt convex_S)

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ}

/-- The scales of the construction: `t₀` for the fixed collars, `η` for the errors, `t` for the thin disks. Compare `Surf.Fine`. -/
structure FineS (R : FrameS F x₀ K n) (U : Set ℂ) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) (t₀ η t : ℝ) : Prop where
  thin : ThinS R U h P t₀
  pos : 0 < t
  le_η : 2 * t ≤ η
  η_le : 4 * η ≤ t₀
  /-- preimages of the disks in the annular covers are low or high -/
  sep : ∀ i j, ∀ z ∈ S (h i), P i z ∈ Vt (K 0) P (2 * t) j → z.im < η ∨ h i - η < z.im

variable [NeZero p] {R : FrameS F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}

namespace StripsS
variable (T : StripsS R U h P)
include T

lemma exists_fineS {t₀ : ℝ} (H : ThinS R U h P t₀) {η : ℝ} (hη : 0 < η) (hη' : 4 * η ≤ t₀) : ∃ t, FineS R U h P t₀ η t := by
  obtain ⟨t₁, ht₁, h1⟩ := T.sep hη
  refine ⟨min t₁ η / 2, H, by positivity, by linarith [min_le_right t₁ η], hη', fun i j z hz h5 => h1 i j z hz (Vt_mono ?_ j h5)⟩
  linarith [min_le_left t₁ η]

'''
mid = '''end StripsS

'''
gaps = '''section Gaps
variable (T : StripsS R U h P) {t₀ η t : ℝ} (H : FineS R U h P t₀ η t)
include T H

'''
d, e1 = 'omit T [NeZero p] in\n' + sub_S(d), sub_S(e1)
e1 = e1.replace('lemma ', 'omit [NeZero p] in\nlemma ', 3).replace('/-- Disks that share', 'omit [NeZero p] in\n/-- Disks that share')
e0, e2 = sub_S(e0), sub_S(e2)
def omit(t, pairs):
    for a, b in pairs:
        assert t.count(a) == 1, a; t = t.replace(a, b)
    return t
Z = 'omit [NeZero p] in\n'
e0 = omit(e0, [('/-- Lifts through the universal', Z + '/-- Lifts through the universal'), ('lemma P_unique', Z + 'lemma P_unique')])
e2 = omit(e2, [('omit T in\nlemma FineS.Vc_sub', 'omit [NeZero p] T in\nlemma FineS.Vc_sub'), ('omit T in\n/-- a point is in some closed', 'omit [NeZero p] T in\n/-- a point is in some closed'), ('omit H in\nlemma mem_base', 'omit [NeZero p] T H in\nlemma mem_base'), ('/-- An end of a gap', Z + '/-- An end of a gap'),
  ('/-- **Trivial or not**', Z + '/-- **Trivial or not**'), ('/-- Lifts of a curve', 'omit [NeZero p] H in\n/-- Lifts of a curve'), ('/-- Near a point of a disk', 'omit [NeZero p] T H in\n/-- Near a point of a disk')])
for q in (d, e0, e1, e2):
    for bad in ['F^[', 'R.tow', 'R.comp', 'level ', 'hn ', 'Tn F', 'Strips R']: assert bad not in q.replace('StripsS R', ''), bad
open('MLC/CsG.lean', 'w').write(hd + d.rstrip() + '\n\n' + e0.rstrip() + '\n\n' + mid + e1.rstrip() + '\n\n' + gaps + e2.rstrip() + '\n\nend Gaps\n\nend MLC.Ct\n')

# SurfaceTrimG, sections 16 and 17, for `CoversS`; `compact_part` of SurfaceTrimH
src = open('MLC/SurfaceTrimG.lean').read()
g1 = between('lemma Pre_dich', 'omit T H in\nlemma up_neBot') + between('/-- **The component determines the arc.** -/', 'end Comps')
g2 = between('/-- the disk that contains `w` -/', 'namespace SegData\nvariable {hn')
g3 = between('/-- final disk of a class -/', 'section\nvariable (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)\ninclude T H\n\nlemma period')
g4 = between('lemma period\'', 'omit T H in\nlemma orb_mod') + between('/-- **Lemma 3.4(a)**', '/-! ### The classes of the segments -/')
src = open('MLC/SurfaceTrimH.lean').read()
g0 = between('/-- the part of the strip up to the height `r` lies over', 'variable {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {i : ℕ} (hi : i < Z.N ℓ)')
def sub_G(t):
    t = re.sub(r'\bh K P t\b', 'h (K 0) P t', t); t = re.sub(r'\bThinAt\b', 'ThinS', t)
    t = re.sub(r'\bZ\.proj\b', 'Z.proj E t', t); t = re.sub(r'\bZ\.sTgt\b', 'Z.sTgt t', t)
    return sub_S(t).replace('Frame F x₀ K n', 'FrameS F x₀ K n').replace('R.tow.deg n (R.comp Y)', 'R.deg Y')
g0, g1, g2, g3, g4 = [sub_G(q) for q in (g0, g1, g2, g3, g4)]
g3 = omit(g3, [('def sTgt (s', 'def sTgt (t : ℝ) (s'), ('def proj (s', 'def proj (E : D.Quads h P) (t : ℝ) (s'), ('lemma sTgt_none (Y', 'lemma sTgt_none (t : ℝ) (Y'), ('lemma proj_none (Y', 'lemma proj_none (E : D.Quads h P) (t : ℝ) (Y')])
def om(t, what, *names):
    """`omit what in` before the declarations `names`, above their docstrings"""
    for nm in names:
        rx = r"^(?:@\[[^\]]*\] )?(?:lemma|theorem) %s(?![\w'])" % re.escape(nm)
        assert len(re.findall(rx, t, re.M)) == 1, nm
        i = re.search(rx, t, re.M).start()
        if t[:i].endswith('-/\n'): i = t.rindex('/--', 0, i)
        t = t[:i] + 'omit %s in\n' % what + t[i:]
    return t
def calls(t, pairs):
    for a, b in pairs: t = re.sub(r"(?<![\w'])" + a.replace('.', r'\.') + r"(?![\w'])", b, t)
    return t
CALLS = [('S_sub_Pre T H', 'S_sub_Pre H'), ('Pre_add T H', 'Pre_add T'), ("M'_Pre T H E", "M'_Pre E"), ("Z.period' T H", "Z.period'"), ('Z.exists_disk T H', 'Z.exists_disk H'), ('Z.proj_spec T H', 'Z.proj_spec'), ('Cmp_add_sub T H', 'Cmp_add_sub T'), ('S2 T H', 'S2 H'), ('Z.proj_point T H', 'Z.proj_point'), ('mem_CC T H', 'mem_CC H'), ('CC_sub_Pre T H', 'CC_sub_Pre H')]
g1, g4 = calls(g1, CALLS), calls(g4, CALLS)
Np = '[NeZero p]'
g1 = om(om(om(om(g1, Np, 'Pre_dich', 'Cmp_low'), Np + ' T', 'S_sub_Pre', 'S2'), Np + ' H', 'Pre_add', 'Cmp_add_sub'), 'T H', "M'_Pre")
g1 = om(g1, 'T', 'mem_CC', 'CC_sub_Pre')
g2 = om(g2, Np, 'diskAt_eq'); g3 = om(g3, Np, 'sTgt_none')
g4 = om(om(om(om(g4, Np + ' T H', "period'"), Np, 'Q_comp', 'sTgt_orb'), Np + ' T', 'exists_disk'), 'T H', 'proj_spec', 'proj_point', 'proj_src', 'lift_card')
for q in (g0, g1, g2, g3, g4):
    for bad in ['F\\^\\[', 'R\\.tow', 'R\\.comp', '\\bhn\\b', '\\bTn F', 'SegData']: assert not re.search(bad, q), bad
hd = '''import MLC.CsG
import MLC.SurfaceTrimH

/-!
# The classes of the segments and their projection to the arcs, for the frame of a tower

GENERATED from sections 16 and 17 of `MLC/SurfaceTrimG.lean` and `compact_part` in `MLC/SurfaceTrimH.lean` by `notes-review/tests/count/gen_cs.py`. The classes are defined from the annular covers alone (`Z : CoversS`), so
nothing here depends on `EscData`; the arcs `E` and the height `t` are arguments of `sTgt` and `proj`. What does not mention the frame is used from `Surf`: `Pre`, `Cmp`, `orb`, `orb_mod`, `CC`, `Tuned`, `exists_tuned`, `vol_shift`.
**`CoversS.lift_card`**: an oriented arc has at most `FrameS.deg` lifts that start at a given disk.
-/

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real
open scoped Classical

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S isOpen_S S_mono)
open MLC.Surf.SegData (Pre orb_mod)

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : FrameS F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U (K 0) lw Cerr}

section Comps
variable (T : StripsS R U h P) {t₀ η t : ℝ} (H : FineS R U h P t₀ η t)
include T H

'''
open('MLC/CsI.lean', 'w').write(hd + 'omit H in\n' + g0.rstrip() + '\n\n' + g1.replace('variable (E : D.Quads h P)\n', 'variable (E : D.Quads h P)\n').rstrip() + '\n\nend Comps\n\n/-! ## The classes -/\n\n' + g2.rstrip()
  + '\n\nnamespace CoversS\nvariable {E : D.Quads h P} {t₀ η t : ℝ} (Z : CoversS R h P t₀)\n\n' + g3.rstrip() + '\n\nsection\nvariable (T : StripsS R U h P) (H : FineS R U h P t₀ η t)\ninclude T H\n\n' + g4.rstrip() + '\n\nend\nend CoversS\n\nend MLC.Ct\n')

# SurfaceCoverL, and what has no segments in SurfaceCoverT, U, W
src = open('MLC/SurfaceCoverL.lean').read()
l = between('lemma GS_off', '/-- a space with a local homeomorphism to the plane') + between('/-- `Σ` is a covering of an open subset of the plane -/', 'end Conc')
src = open('MLC/SurfaceCoverT.lean').read()
l3 = between('attribute [local instance] Frame.instMulActionSg', 'local notation "𝐘"') + between('/-- **Deck transformations are symmetries', '/-! ## 34.')
src = open('MLC/SurfaceCoverU.lean').read(); l3 += between('lemma cir_fin', 'include hmp in\nlemma st_meas')
src = open('MLC/SurfaceCoverW.lean').read(); l3 += between('lemma GS_fin', 'include T H hRU in\nlemma ile_gen')
def sub_L(t):
    t = re.sub(r'\bCV F x₀(?!\w)', 'CVS F x₀', t).replace('finite_CV ', 'finite_CVS ').replace('Frame F x₀ K (8 * p)', 'FrameS F x₀ K n').replace(' (hn : (n : ZMod p) = 0)', '')
    t = re.sub(r'\bo hn T\b', 'o T', t).replace('Frame.inst', 'FrameS.inst')
    t = re.sub(r'\bStrips R\b', 'StripsS R', t)
    return sub_G(t).replace('  K := K\n', '  K := K 0\n').replace('R.cyc.cv k', 'R.crit_ft k').replace('R.dbl.cov_iter n', 'ft_cov R.dbl n').replace('g := F^[n]', 'g := ft F 0 n')
l, l3 = sub_L(l), sub_L(l3)
l = om(l, Np, 'GS_off', 'nb_conn', "mem_W'", 'cov_GS', 'ile_eq', 'fib_le', 'planeCov_GS', 'loc_GS', 'ile_isOpen', 'ile_pc'); l3 = om(l3, Np, 'GS_fin')
for q in (l, l3):
    for bad in [r'F\^\[', r'\bhn\b', r'\bTn F', 'SegData', r'\bCV F', r'8 \*']: assert not re.search(bad, q), bad
hd = '''import MLC.CsI
import MLC.SurfaceCoverW

/-!
# The Galois closure as a covering with islands, for the frame of a tower

GENERATED from `MLC/SurfaceCoverL.lean` and from the parts without segments of `MLC/SurfaceCoverT.lean`, `U`, `W` by `notes-review/tests/count/gen_cs.py`, except `cv_disk` and `ile_gen`.
* `cov_GS`: the Galois cover is a covering off the critical values; `fib_le`: an island has at most `|H i|` points over a point; **`geo`, `mid`**: it is a `SCov.Geo` with a `SCov.Mid`, so that everything proved for these applies.
* `act`: the deck group acts by symmetries. `cv_disk`: a disk `B_i` contains at most `T` critical values if `n = T p`. **`ile_gen`**: the fundamental group of an island is generated by at most `D T + 1` elements.
-/

open Set Filter Topology Function
open scoped Classical Finset

noncomputable section
namespace MLC.Ct
open Funnel (S isOpen_S S_mono)
open MLC.Surf MLC.Tw MLC.SCov

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} [NeZero p]

section Conc
variable (R : FrameS F x₀ K n) (o : R.Sheet)

'''
mid3 = '''section Deck
variable {R : FrameS F x₀ K n} (o : R.Sheet) {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {t₀ η t : ℝ} (T : StripsS R U h P) (H : FineS R U h P t₀ η t) (hRU : ∀ i, R.W i ⊆ U)

local notation "𝐘" => geo o T H hRU

'''
tl = '''/-- a disk `B_i` contains at most `T` critical values -/
lemma cv_disk {N : ℕ} (hN : n = N * p) (R : FrameS F x₀ K n) (i : ZMod p) : (CVS F x₀ n ∩ R.W i).encard ≤ N := by
  have e : CVS F x₀ n ∩ R.W i ⊆ (fun k => ft F 0 (k + 1) (x₀ k)) '' (({k ∈ Finset.range (N * p) | ((k : ℕ) + 1 : ZMod p) = i} : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨⟨k, hk, rfl⟩, h3⟩
    refine ⟨k, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (hN ▸ hk), ?_⟩), rfl⟩
    by_contra hne
    exact disjoint_left.1 (R.nbds.disj _ _ hne) (R.nbds.sub _ (R.crit_ft k)) h3
  refine (encard_le_encard e).trans ((encard_image_le _ _).trans ?_)
  rw [encard_coe_eq_coe_finsetCard, card_critical]

include T H hRU in
lemma ile_gen {N : ℕ} (hN : n = N * p) (I : R.Isl o) {D : ℕ} (hD : Nat.card (R.H I.1.1) ≤ D) : Gen (D * N + 1) ((𝐘).ile I) :=
  (𝐘).gen punctFact I (R.nbds.cell _) (GS_fin R o) (cv_disk hN R _) hD (finite_CVS F x₀ n).isClosed

end Deck
end MLC.Ct
'''
open('MLC/CsJ.lean', 'w').write(hd + l.rstrip() + '\n\nend Conc\n\n/-! ## The deck group, and the generators of the islands -/\n\n' + mid3 + l3.rstrip() + '\n\n' + tl)
