module
import R566.Shard9

public import R466.Defs

@[expose] public section

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace R466
theorem shard_0 : ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat).all (checkX tau) = true := by decide +kernel
end R466

end
