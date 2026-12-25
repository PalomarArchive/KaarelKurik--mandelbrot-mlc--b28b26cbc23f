module

public import MLC.NyA
public import MLC.NcZB

public section

/-!
# (AL) for all bases

`firstOut` (`MLC/NyA.lean`) is the hypothesis `FirstEx` of `al_of_first` (`MLC/NcZB.lean`).
-/

namespace MLC.Nc

/-- **`Wd.AL`** -/
theorem al : Wd.AL := al_of_first fun p q _ _ c r K a θ Z I U C L fs is Θs h P D E A W b q₁ t₀ N G l HL S V H => firstOut W S HL V H

end MLC.Nc
