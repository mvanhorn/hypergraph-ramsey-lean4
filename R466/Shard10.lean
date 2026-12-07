module
import R466.Shard7

public import R466.Defs

@[expose] public section

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace R466
theorem shard_10 : ([174, 175, 176, 177, 181, 182, 183, 184, 199, 233] : List Nat).all (checkX tau) = true := by decide +kernel
end R466

end
