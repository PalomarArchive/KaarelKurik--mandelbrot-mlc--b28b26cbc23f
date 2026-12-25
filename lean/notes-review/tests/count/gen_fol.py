"""Generates MLC/CtN.lean and MLC/CtO.lean from SurfaceCoverQ.lean and SurfaceCoverR.lean.
General `Fol`: the leaves run in open sets `O a` inside the rectangles, and `g` is differentiable on an open set `V` only.
Every replacement has an asserted count, so this file lists all that was changed.   Run in lean/:  python3 -I notes-review/tests/count/gen_fol.py [outdir]"""
import sys
out = sys.argv[1] if len(sys.argv) > 1 else 'MLC'

class T:
    def __init__(s, t): s.t = t
    def r(s, a, b, n):
        c = s.t.count(a); assert c == n, (a, c, n); s.t = s.t.replace(a, b); return s
    def cut(s, a, b):
        """remove from `a` up to (not including) `b`"""
        assert s.t.count(a) == 1 and s.t.count(b) == 1, (a, s.t.count(a), b, s.t.count(b))
        i, j = s.t.index(a), s.t.index(b); assert i < j; s.t = s.t[:i] + s.t[j:]; return s

def common(t, folvar=1):
    return t.r('(Y : Fol X q L e g κ U Sg AS)', '(Y : FolO X O q L e g κ U Sg AS)', folvar)

VARS = '{q : Fin m → ℂ → ℂ} {L : Set (Fin m × ℝ)}'

HEAD_Q = '''import MLC.SurfaceCoverR

/-!
# Foliations by parts of rectangles

GENERATED from `SurfaceCoverQ.lean` by `notes-review/tests/count/gen_fol.py`; the script lists the changes. `FolO` generalizes `SCov.Fol`: the maps `q a` are given on open sets `O a ⊆ Bx (X a)` only
(for the lifted leaves: the part below the height where the lift ends), and `g` is continuous on the plane but differentiable only on an open set `V` that contains the leaves. `FolO.of` is the old case, `O a = Bx (X a)`, `V = ℂ`.
-/

open Set Filter Topology Function MeasureTheory
open scoped Classical ENNReal
set_option linter.unusedSectionVars false

noncomputable section
namespace MLC.Ct
open Surf (Bx isOpen_Bx Lv lm lint_lm box_int Rects)
open SCov (comp_mul)
open SCov.Fol (ν pt sbl fin_ν int_ν int_eq θ)

/-- Disjoint lifts to a surface `Sg` of parts of the leaves of finitely many rectangles; see `SCov.Fol`. -/
structure FolO {m : ℕ} (X : Fin m → ℝ) (O : Fin m → Set ℂ) (q : Fin m → ℂ → ℂ) (L : Set (Fin m × ℝ)) (e : ℕ) (g : ℂ → ℂ) (κ : ℝ) (U : Set ℂ) (Sg : Type) [TopologicalSpace Sg] [MeasurableSpace Sg]
    (AS : Measure Sg) where
  O_open : ∀ a, IsOpen (O a)
  O_sub : ∀ a, O a ⊆ Bx (X a)
  hol : ∀ a, DifferentiableOn ℂ (q a) (O a)
  injq : ∀ a, InjOn (q a) (O a)
  disj : ∀ a b, a ≠ b → Disjoint (q a '' O a) (q b '' O b)
  /-- `g` is differentiable here -/
  V : Set ℂ
  V_open : IsOpen V
  maps : ∀ a, MapsTo (q a) (O a) V
  cont : Continuous g
  smooth : DifferentiableOn ℝ g V
  meas_L : MeasurableSet L
  vp : Sg → ℂ
  vp_cont : Continuous vp
  loc : IsLocalHomeomorph fun z => g (vp z)
  det : ∀ z, g (vp z) ∈ U → 0 < (fderiv ℝ g (vp z)).det ∧ ‖fderiv ℝ g (vp z)‖ ^ 2 ≤ κ * (fderiv ℝ g (vp z)).det
  AS_eq : ∀ S, MeasurableSet S → AS S = ∫⁻ y in U, ((S ∩ (fun z => g (vp z)) ⁻¹' {y}).encard : ℝ≥0∞)
  Dm : Set ((L × Fin e) × ℝ)
  meas_Dm : MeasurableSet Dm
  pos : (L × Fin e) × ℝ → Sg
  meas_pos : Measurable pos
  Dm_sub : ∀ z ∈ Dm, pt z ∈ O z.1.1.1.1
  Dm_U : ∀ z ∈ Dm, g (vp (pos z)) ∈ U
  vp_pos : ∀ z ∈ Dm, vp (pos z) = q z.1.1.1.1 (z.1.1.1.2 + z.2 * Complex.I)
  inj : InjOn pos Dm

'''

q = T(open('MLC/SurfaceCoverQ.lean').read())
q.t = q.t[q.t.index('namespace Fol\n'):]
common(q)
q.r('namespace Fol\n', 'namespace FolO\n', 1).r('end Fol\nend MLC.SCov', 'end FolO\nend MLC.Ct', 1)
q.r(VARS, '{O : Fin m → Set ℂ} ' + VARS, 1)
# reused from SCov.Fol: measures and integrals over the leaves
q.cut('/-- the measure on the leaves -/', '/-- `q a` on the rectangle, `0` elsewhere -/')
q.cut('omit Y in\n/-- the chart of the leaves -/', 'lemma θ_emb')
# the definitions
for f in ['qq', 'Df', 'dt', 'sp']: q.r(f'def {f} (X : Fin m → ℝ)', f'def {f} (O : Fin m → Set ℂ)', 1)
for f, n in [('qq', 6), ('Df', 3), ('dt', 12), ('sp', 6)]: q.r(f'{f} X q', f'{f} O q', n)
q.r('if ζ ∈ Bx (X a) then', 'if ζ ∈ O a then', 1).r('(hζ : ζ ∈ Bx (X a))', '(hζ : ζ ∈ O a)', 2)
q.r('pt z ∈ Bx (X z.1.1.1.1) :=\n  ⟨by have h1 : z.1.1.1.2 ∈ Ioo 0 (X z.1.1.1.1) := Y.L_sub z.1.1.2\n      simpa [pt] using h1, by simpa [pt] using Y.Dm_sub z hz⟩', 'pt z ∈ O z.1.1.1.1 := Y.Dm_sub z hz', 1)
# holomorphy, injectivity
q.r('Y.rect.hol', 'Y.hol', 3).r('Y.rect.inj', 'Y.injq', 1).r('((isOpen_Bx _).mem_nhds hζ)', '((Y.O_open a).mem_nhds hζ)', 1).r('injOn (isOpen_Bx _)', 'injOn (Y.O_open a)', 1)
q.r('continuousOn_const (isOpen_Bx _).measurableSet', 'continuousOn_const (Y.O_open a).measurableSet', 1)
# g is differentiable on V only
q.r('Y.smooth.continuous.comp', 'Y.cont.comp', 1)
q.r('((Y.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt (x := q a ζ)).comp ζ h1', '((Y.smooth.differentiableAt (Y.V_open.mem_nhds (Y.maps a hζ))).hasFDerivAt (x := q a ζ)).comp ζ h1', 1)
q.cut('lemma dg_cont', 'lemma dt_meas')
q.r('''  have h1 : Continuous fun v => (fderiv ℝ g v).det := ContinuousLinearMap.continuous_det.comp Y.dg_cont
  exact (h1.measurable.comp''', '''  have h1 : Measurable fun v => (fderiv ℝ g v).det := ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ g)
  exact (h1.comp''', 1)
q.r('''  have h1 : Continuous fun v : ℂ × ℂ => fderiv ℝ g v.1 v.2 := (Y.dg_cont.comp continuous_fst).clm_apply continuous_snd
  exact (h1.measurable.comp''', '''  have h1 : Measurable fun v : ℂ × ℂ => fderiv ℝ g v.1 v.2 := meas_app g
  exact (h1.comp''', 1)
# the part and the whole rectangle in the area formula
q.r('T a i ⊆ Bx (X a)', 'T a i ⊆ O a', 1).r('indicator_of_mem (hTB a i hζ)', 'indicator_of_mem (Y.O_sub a (hTB a i hζ))', 1)
assert q.t.count('Bx') == 2, q.t.count('Bx')
MEAS = '''lemma meas_app (g : ℂ → ℂ) : Measurable fun v : ℂ × ℂ => fderiv ℝ g v.1 v.2 := by
  have h1 : Continuous fun u : (ℂ →L[ℝ] ℂ) × ℂ => u.1 u.2 := continuous_fst.clm_apply continuous_snd
  exact h1.measurable.comp (((measurable_fderiv ℝ g).comp measurable_fst).prodMk measurable_snd)

'''
open(out + '/CtN.lean', 'w').write(HEAD_Q + MEAS + q.t)

HEAD_R = '''import MLC.CtN

/-!
# Potential and area formula for foliations by parts of rectangles

GENERATED from `SurfaceCoverR.lean` by `notes-review/tests/count/gen_fol.py`. At the end: `FolO.of`, the old `SCov.Fol` as a special case.
-/

open Set Filter Topology Function MeasureTheory
open scoped Classical ENNReal
set_option linter.unusedSectionVars false

noncomputable section
namespace MLC.Ct
open Surf (Bx isOpen_Bx Lv lm lint_lm box_int Rects)
open SCov (det2 inv_re det_grad)
open SCov.Fol (ν pt sbl fin_ν int_ν int_eq θ ν_le pairs_le)

'''
r = T(open('MLC/SurfaceCoverR.lean').read())
r.t = r.t[r.t.index('namespace Fol\n'):]
common(r)
r.r('namespace Fol\n', 'namespace FolO\n', 1).r('end Fol\nend MLC.SCov', '''/-- **The old case**: whole rectangles, `g` smooth on the plane. -/
def of (Z : SCov.Fol X q L e g κ U Sg AS) : FolO X (fun a => Bx (X a)) q L e g κ U Sg AS where
  O_open _ := isOpen_Bx _
  O_sub _ := subset_rfl
  hol := Z.rect.hol
  injq := Z.rect.inj
  disj := Z.rect.disj
  V := univ
  V_open := isOpen_univ
  maps _ _ _ := mem_univ _
  cont := Z.smooth.continuous
  smooth := (Z.smooth.differentiable (by simp)).differentiableOn
  meas_L := Z.meas_L
  vp := Z.vp
  vp_cont := Z.vp_cont
  loc := Z.loc
  det := Z.det
  AS_eq := Z.AS_eq
  Dm := Z.Dm
  meas_Dm := Z.meas_Dm
  pos := Z.pos
  meas_pos := Z.meas_pos
  Dm_sub _ hz := Z.pt_mem hz
  Dm_U := Z.Dm_U
  vp_pos := Z.vp_pos
  inj := Z.inj

end FolO
end MLC.Ct''', 1)
r.r(VARS, '{O : Fin m → Set ℂ} ' + VARS, 1)
r.cut('omit Y\nlemma ν_le', 'include Y\n/-- the integral over an image under `G` -/')
r.r('include Y\n/-- the integral over', '/-- the integral over', 1)
for f in ['rr', 'iq']: r.r(f'def {f} (X : Fin m → ℝ)', f'def {f} (O : Fin m → Set ℂ)', 1)
for f, n in [('rr', 2), ('iq', 13), ('sp', 6), ('dt', 5), ('Df', 3), ('qq', 1)]: r.r(f'{f} X q', f'{f} O q', n)
r.r('Bx (X z.1.1.1.1)', 'O z.1.1.1.1', 2).r('(isOpen_Bx (X a)).measurableSet', '(Y.O_open a).measurableSet', 1)
r.r('ζ : Bx (X a) =>', 'ζ : O a =>', 2).r('(hζ : ζ ∈ Bx (X a))', '(hζ : ζ ∈ O a)', 3).r('(q a) (Bx (X a))', '(q a) (O a)', 1).r('N ∩ Bx (X a)', 'N ∩ O a', 1)
r.r('(isOpen_Bx _).mem_nhds hζ', '(Y.O_open a).mem_nhds hζ', 2).r('(isOpen_Bx _).mem_nhds hB', '(Y.O_open _).mem_nhds hB', 1)
r.r('Y.rect.hol', 'Y.hol', 2).r('Y.rect.inj', 'Y.injq', 2).r('Y.rect.disj', 'Y.disj', 1)
open(out + '/CtO.lean', 'w').write(HEAD_R + r.t)

# ---- MLC/CtP.lean: the flow (Surface.lean, `exists_flow`) and `push` (SurfaceTrimA.lean); the hand-written part is in fol_tail.lean
def grab(path, a, b):
    t = open(path).read(); assert t.count(a) == 1, (a, t.count(a)); i = t.index(a); return T(t[i:t.index(b, i)])

f = grab('MLC/Surface.lean', 'theorem exists_flow {V₀', 'end\nend MLC.Surf')
f.r('theorem exists_flow {V₀ V : Set ℂ} {q : Fin m → ℂ → ℂ} (R : Rects V₀ X q) {g : ℂ → ℂ} (hg : Continuous (fderiv ℝ g))',
    'theorem exists_flowO {O : Fin m → Set ℂ} {V : Set ℂ} {q : Fin m → ℂ → ℂ} (hO : ∀ a, IsOpen (O a)) (hOX : ∀ a, O a ⊆ Bx (X a)) (hol : ∀ a, DifferentiableOn ℂ (q a) (O a))\n    (hinj : ∀ a, InjOn (q a) (O a)) (hdisj : ∀ a b, a ≠ b → Disjoint (q a \'\' O a) (q b \'\' O b)) {g : ℂ → ℂ}', 1)
f.r('(hDB : ∀ z ∈ D, (z.1.2 + z.2 * I : ℂ) ∈ Bx (X z.1.1))', '(hDB : ∀ z ∈ D, (z.1.2 + z.2 * I : ℂ) ∈ O z.1.1)', 1)
f.r('(Bx (X u.1)).piecewise', '(O u.1).piecewise', 1).r('continuousOn_const (isOpen_Bx _).measurableSet', 'continuousOn_const (hO a).measurableSet', 1)
f.r('''    have h1 : Continuous fun v : ℂ × ℂ => fderiv ℝ g v.1 v.2 := (hg.comp continuous_fst).clm_apply continuous_snd
    exact (h1.measurable.comp''', '''    exact ((meas_app g).comp''', 1)
f.r('Ta a ⊆ Bx (X a)', 'Ta a ⊆ O a', 1).r('indicator_of_mem (hTB a hw)', 'indicator_of_mem (hOX a (hTB a hw))', 1).r('(isOpen_Bx _).mem_nhds', '(hO a).mem_nhds', 1)
f.r('simpa only [lp, hre]', 'simpa only [Surf.lp, hre]', 1)
f.r('R.hol a', 'hol a', 3).r('R.inj a', 'hinj a', 2).r('R.disj a b', 'hdisj a b', 1)
p = grab('MLC/SurfaceTrimA.lean', 'theorem push {V D W', 'lemma rect_int')
p.r('theorem push', 'theorem pushO', 1).r('(hg : Differentiable ℝ g)', '(hg : ∀ w ∈ W, DifferentiableAt ℝ g w)', 1).r('(fun y _ => (hg y).hasFDerivAt', '(fun y hy => (hg y (hQW\' hy)).hasFDerivAt', 1)
HEAD_P = '''import MLC.CtO
import MLC.CtK

/-!
# The flow and the push of a metric, for a map that is differentiable on an open set only

`exists_flowO` and `pushO` are GENERATED by `notes-review/tests/count/gen_fol.py` from `Surf.exists_flow` (Surface.lean) and `Surf.push` (SurfaceTrimA.lean). The flow runs along parts `O a` of rectangles and needs
no differentiability of `g`; the push needs it at the points of `W` only. Then, by hand: `lift_derivO` (the speed of a lift to an annular cover), `fol_det` (a holomorphic, locally injective `g` is 1-quasiregular
with positive determinant; it replaces `det_iter`), and `Lifts.O`, the part of the rectangles where the lifts of the leaves are defined.
-/

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
open scoped Classical

noncomputable section
namespace MLC.Ct
open MLC.Surf
open Funnel (S isOpen_S)

section
variable {m : ℕ} {X : Fin m → ℝ}

/-- **The flow along the leaves**, as `Surf.exists_flow`, for parts of rectangles. -/
'''
import os
tail = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fol_tail.lean')).read()
open(out + '/CtP.lean', 'w').write(HEAD_P + f.t + 'end\n\n/-- **Pushing a metric down**, as `Surf.push`; `g` is differentiable on `W` only. -/\n' + p.t + tail)
