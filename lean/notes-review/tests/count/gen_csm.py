"""Generates MLC/CsM.lean from section 39 of MLC/SurfaceCoverW.lean (topo, crossing), for `Ct.EscData`. Run in the folder lean/. Every replacement is asserted to occur."""
import re
src=open('MLC/SurfaceCoverW.lean').read()
def r(a,b,k=None):
    global t
    assert t.count(a)>=1 and (k is None or t.count(a)==k),(a,t.count(a)); t=t.replace(a,b)
i=src.index('/-- the bound of Lemma 3.7 -/'); t=src[i:src.index('end MLC.SCov')]
r('(hV : ∀ I ∈ V, ','(hVd : ∀ I ∈ Vs, ',1); r('(V : Finset (R.Isl o))','(Vs : Finset (R.Isl o))',1); r('⊆ V ∧','⊆ Vs ∧',1); r('#V','#Vs',2); r('J ∈ V := fun','J ∈ Vs := fun',1); r('ℓ₀ j ⊆ V := by','ℓ₀ j ⊆ Vs := by',1)
r('∀ J ∈ V, ','∀ J ∈ Vs, ',1); r('(hV J hJ)','(hVd J hJ)',1); r('I ∈ V := ','I ∈ Vs := ',1); r('I₀ ∈ V := ','I₀ ∈ Vs := ',1); r('(hV J (hbV hJ))','(hVd J (hbV hJ))',1)
r('T H hRU hpos','T H hRU hV hpos'); r('R.deg o','R.mdeg o')
t=t.replace('gm o Z pos','gmS o Z pos').replace('Frame.inst','FrameS.inst')
r('def Tc (T₀ : ℕ → ℕ → ℕ → ℕ) (D v e : ℕ)','def Tb (N : ℕ) (T₀ : ℕ → ℕ → ℕ → ℕ) (D v e : ℕ)',1); r('(D * 8 + 1)','(D * N + 1)',1); r('/-- the bound of Lemma 3.7 -/','/-- the bound of Lemma 3.7 for the level `N p` -/',1)
r('Tc T₀ Dg','Tb N T₀ Dg',2)
r('theorem topo {T₀ : ℕ → ℕ → ℕ → ℕ} (hT : CountFor T₀) (hP : PunctFact) {m : ℕ} {a : ℕ → ℝ} ','theorem topo {T₀ : ℕ → ℕ → ℕ → ℕ} (hT : CountFor T₀) {N : ℕ} (hN : n = N * p) {m : ℕ} ',1)
r('ℓ.1 ∈ (𝐁).Long m a ∧','(∀ i ≤ m, (𝐒).Hits ℓ i) ∧',1)
r("fun ℓ hℓ i hi => long_hits T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos (hQ ℓ hℓ).1 hi","fun ℓ hℓ i hi => (hQ ℓ hℓ).1 i hi",1)
r('∀ i ≤ m, (𝐒).Hits ℓ i := fun','∀ i ≤ m, (𝐒).Hits ℓ i := fun',1)
r('st_intr T H hRU hV hpos (hH','st_intr T H hRU hV hpos ℓ (hH',1); r('ile_gen T H hRU hP J','ile_gen o T H hRU hN J',1)
# useg_hit
r('  have h6 : hit (vv T H hRU hV hpos ℓ) k - 1 < Z.N ℓ.1 := by omega\n  have h7 := useg_some T H hRU hV hpos ℓ h6 (h5 _ (by omega))\n','  have h7 := useg_some T H hRU hV hpos ℓ (h5 (hit (vv T H hRU hV hpos ℓ) k - 1) (by omega))\n',1)
# crossing
r('theorem crossing (hR : RectFact) {m : ℕ} {a : ℕ → ℝ} {k : ℕ}','theorem crossing {m : ℕ} {k : ℕ}',1)
r('g.1 ∈ (𝐁).Long m a)','(𝐒).Hits g k)',1)
r("  have hH : ∀ g ∈ ({f, g₁, g₂, f', g₁', g₂'} : Set (Z.L × Fin (R.mdeg o))), (𝐒).Hits g k := fun g hg => long_hits T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos (hL g hg) hkm\n",'',1)
r('(hL : ∀ g ∈','(hH : ∀ g ∈',1); r('(𝐁).piece','Z.piece',3); r('hR (planeCov_GS','rectFact (planeCov_GS',1)
r('`crossing`. `JoinsDistinct`','**`crossing`**, for paths that reach the `k`-th new island. `JoinsDistinct`',1); r('/-- `topo` -/','/-- **`topo`**, for paths that reach the `m`-th new island -/',1)
for bad in ['𝐁','hdet','(Z.tgt',' Tc ','F^[',' 8 ']: assert bad not in t,bad
head='''import MLC.CtW
import MLC.CtE
import MLC.SurfaceCoverW

/-!
# `topo` and `crossing` for the escaping leaves

GENERATED from section 39 of `MLC/SurfaceCoverW.lean` by `notes-review/tests/count/gen_csm.py`, except `st_intr`. The two fields of `Ct.Cover` about the topology of the Galois cover `Σ`, for the system `sys` of the lifted leaves.
The hypothesis is that the paths reach the `m`-th (`k`-th) new island (`Sys.Hits`) in place of `Base.Long`, so nothing here depends on `Ct.Base`. All prefixes and terminal segments end before the last segment (`hit_seg`).
`Tb N T₀` is the bound for the number of classes at the level `n = N p`; it does not depend on `p`.
-/

open Set Filter Topology Function MeasureTheory
open scoped Classical ENNReal Finset

noncomputable section
namespace MLC.Ct
open Funnel (S isOpen_S S_mono)
open MLC.Surf MLC.Tw MLC.SCov
open Walks (vis met hit mem_met met_mono hit_le hit_new hit_pos lt_of_lt_hit le_card_hit Trace)

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} [NeZero p] {R : FrameS F x₀ K n} {o : R.Sheet}
  {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon U (K 0) lw Ce} {φ : ℂ → ℂ} {V : Set ℂ} {Γ : Lifts D φ V (K n)}
  {hn : (n : ZMod p) = 0} {t₀ η t : ℝ}
  (T : StripsS R U h P) (H : FineS R U h P t₀ η t) (hRU : ∀ i, R.W i ⊆ U) (hV : V = ft F 0 n ⁻¹' U) {Z : EscData R hn h P Γ t₀ η t}
  {pos : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o} (hpos : ∀ ℓ, LiftsS o Z ℓ fun i y => pos (i, ℓ, y))

local notation "𝐘" => geo o T H hRU
local notation "𝐒" => sys T H hRU hV hpos
local notation "𝐏" => pas T H hRU hV hpos

/-- the start of a path that reaches a new island is not inside an island -/
lemma st_intr (ℓ : Z.L × Fin (R.mdeg o)) (h3 : (𝐒).Hits ℓ 1) (I : R.Isl o) : (𝐒).st ℓ ∉ (𝐘).arch.intr I := by
  obtain ⟨h4, h5, h6⟩ := hit_seg T H hRU hV hpos ℓ le_rfl h3
  have h7 := seg_S0 T H hRU hV hpos ℓ (h6 0 h4) (y := Z.c ℓ.1 0) ⟨le_rfl, (Z.c_lt_d ℓ.1 ℓ.1.2 0 (Z.N_pos ℓ.1 ℓ.1.2)).le⟩
  exact ((𝐘).arch.mem_S.1 h7).2 I (by simp)

'''
open('MLC/CsM.lean','w').write(head+t.rstrip()+'\n\nend MLC.Ct\n')
