module

public import MLC.KahnTreeA2
public import MLC.KahnTreeB

public section

/-! # The facts of [Kah06, Section 4] on Hubbard trees, from textbook theorems

`KahnFact` was an ACCEPTED hypothesis with an unpublished source (Kahn 2006). Here all five fields of `KahnTree` are put together. Remaining hypotheses, all textbook: Schoenflies, Jordan curves and arcs
(`JordanFact`, `ArcFact`, `Janiszewski`), Riemann mapping and Carathéodory's extension (`ExtRiemann`, `CaraExt`), and minimal position of arcs (`ArcSystem`). -/

namespace MLC.KahnFinal
open MLC.AlignM

theorem kahnFact (hS : Annul.Schoenflies) (hBJ : BasinJordan) (hJ : Prim.JordanFact) (hAF : Prim.ArcFact) (hE : Annul.ExtRiemann) (hCar : KahnTreeB.CaraExt) (hJan : Fib.Janiszewski)
    (hAS : KahnTreeB.ArcSystem) : KahnFact hS hBJ := fun _ _ _ _ H hp M =>
  { vert := KahnTreeB.vert M H hJ hAF hS hBJ hE hCar hJan hp
    last := KahnTreeB.last M H hJ hAF hS hBJ hE hCar hJan hAS hp
    ends_ne := KahnTree.ends_ne hS hBJ M H hJ hAF
    blocks := KahnTree.blocks hS hBJ M H hJ hAF
    dist := fun l _ x hx ha => KahnTree.dist hS hBJ M H hJ hAF l x hx ha }

end MLC.KahnFinal
