module

public import MLC.WyN
public import MLC.Wr5C

public section

/-!
# The Wave Lemma, part O: the map of the strips

`etEx`: `EtEx` holds (`Wr5.exists_et`).
-/

namespace MLC.Wy

theorem etEx : EtEx := fun _ _ _ _ _ _ _ _ _ B C h =>
  Wr5.exists_et B.cpt h (by obtain ⟨O, -, o2, o3, -⟩ := B.near; exact o2.trans o3) C.cpt B.ac C.ac B.fib C.fib

end MLC.Wy
