module
import R466.Shard1

public import R466.Defs

@[expose] public section

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace R466
theorem shard_4 : ([49, 52, 53, 54, 55, 56, 59, 60, 67, 68] : List Nat).all (checkX tau) = true := by decide +kernel
end R466

end
