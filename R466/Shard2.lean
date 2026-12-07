module
import R566.Shard11

public import R466.Defs

@[expose] public section

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace R466
theorem shard_2 : ([22, 23, 24, 25, 26, 27, 28, 29, 30, 33] : List Nat).all (checkX tau) = true := by decide +kernel
end R466

end
