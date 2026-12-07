module
import R466.Shard5

public import R466.Defs

@[expose] public section

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace R466
theorem shard_8 : ([118, 119, 124, 125, 134, 137, 138, 139, 140, 141] : List Nat).all (checkX tau) = true := by decide +kernel
end R466

end
