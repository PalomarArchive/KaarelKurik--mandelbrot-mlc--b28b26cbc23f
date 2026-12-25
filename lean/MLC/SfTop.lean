module

public import MLC.UzTop

@[expose] public section

/-! # The top theorem without the ranks of fundamental groups

`ArcCnt.PunctRank` was used only to supply the hypothesis of `ArcCnt.ArcBound` that a fundamental group is free of a certain rank. With `ArcCnt.ArcBound` for surfaces whose first homology group has at
most `r` generators this is `ArcCnt.punctRank`, which is proved (`MLC/SfA.lean`, theorem of Seifert and van Kampen). -/

namespace MLC
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim

/-- `SurfaceH` without `ArcCnt.PunctRank`. ALL FIELDS ARE ACCEPTED. -/
structure SurfaceI : Prop where
  /-- [Kahn-Lyubich 2009, Annals, Lemma 2.6] for a surface of finite type: at most `-3 χ` disjoint non-parallel arcs -/
  bound : ArcCnt.ArcBound

lemma SurfaceI.full (G : SurfaceI) : SurfaceH := ⟨G.bound, ArcCnt.punctRank⟩

end MLC
