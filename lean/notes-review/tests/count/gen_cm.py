"""Generates MLC/CtU.lean from MLC/SurfaceCoverM.lean (section 23, the part without segments) for `Ct.FrameS`; the rest is in cm_tail.lean.
Lifts are over contractible open sets in place of convex ones. Run in the folder lean/. Every replacement has an asserted count."""
src = open('MLC/SurfaceCoverM.lean').read()
def between(a, b):
    assert src.count(a) == 1, (a, src.count(a)); i = src.index(a); return src[i:src.index(b, i)]
t = between('section Lifts\nvariable {E', '/-- gluing measurable functions')
for a, b, k in [
 ("[NormedSpace ℝ E']\n\n", "[NormedSpace ℝ E']\n\nomit [NormedSpace ℝ E'] in\nlemma pc_of (C : Set E') [ContractibleSpace C] : IsPreconnected C := isPreconnected_iff_preconnectedSpace.2 inferInstance\n\n", 1),
 ("{C : Set E'} (hC : Convex ℝ C) (hCo", "{C : Set E'} [ContractibleSpace C] (hCo", 3),
 ('exists_lift (cov_GS R o) hC hCo', 'exists_lift_c (cov_GS R o) hCo', 1),
 ('lift_vp R o hC hCo', 'lift_vp R o hCo', 3), ('hC.isPreconnected', '(pc_of C)', 4),
 ('R.dbl.cov_iter n', 'ft_cov R.dbl n', 1), ('R.dbl.cont.iterate n', "ft_cont' R.dbl 0 n", 2),
 ('congrArg F^[n]', 'congrArg (ft F 0 n)', 2), ('F^[n]', 'ft F 0 n', 6), ('(CV F x₀ n)', '(CVS F x₀ n)', 1), ('CV F x₀ n', 'CVS F x₀ n', 5), ('R.deg o', 'R.mdeg o', 3),
 ('  obtain ⟨j, hj⟩ := fib_inj', '  have := (convex_ball v r).contractibleSpace ⟨v, Metric.mem_ball_self hr⟩\n  obtain ⟨j, hj⟩ := fib_inj', 1),
 ('R o (convex_ball v r) Metric', 'R o Metric', 2), ('over a convex open set', 'over a contractible open set', 1)]:
    if a == 'CV F x₀ n': t = t.replace('(CVS F x₀ n)', '@@')
    assert t.count(a) == k, (a, t.count(a), k); t = t.replace(a, b)
t = t.replace('@@', '(CVS F x₀ n)')
for bad in ['F^[', 'R.dbl.', 'Convex']: assert bad not in t, bad
tail = open('notes-review/tests/count/cm_tail.lean').read()
head, rest = tail.split('--SPLIT--\n')
open('MLC/CtU.lean', 'w').write(head + t.rstrip() + '\n\n' + rest)
