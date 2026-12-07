module
import R566.Shard10

public import R466.Defs

@[expose] public section

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace R466
theorem shard_1 : ([12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).all (checkX tau) = true := by decide +kernel
end R466

end
