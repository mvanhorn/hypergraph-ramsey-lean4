module
import R466.Shard8

public import R466.Defs

@[expose] public section

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace R466
theorem shard_11 : ([237, 251, 252, 262] : List Nat).all (checkX tau) = true := by decide +kernel
end R466

end
