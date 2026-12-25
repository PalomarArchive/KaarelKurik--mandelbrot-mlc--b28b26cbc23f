module

public import MLC.TnBC
public import MLC.TnCB
public import MLC.TnFI
public import MLC.TnEJ
public import MLC.TnLB
public import MLC.PbFB

public section

/-! # The top theorem with the tuning theorem proved

`Tun.PullBack` is proved (`Pb.pullBack`), so the tuning theorem of Douady and Hubbard, `Tun.DHT`, is proved without hypotheses: `Tn.dht`. -/

namespace MLC
open MLC.HC MLC.Tun

/-- **The tuning theorem** ([DH85], [Dou86]): every small copy of `M` is the image of `M` under an injective continuous map that keeps the class of the straightening. -/
theorem Tn.dht : DHT := Tn.dht_pull Pb.pullBack

end MLC
