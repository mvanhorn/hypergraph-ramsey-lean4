module
import R466.Shard3

public import R466.Defs

@[expose] public section

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace R466
theorem shard_6 : ([81, 84, 85, 86, 87, 88, 89, 90, 93, 94] : List Nat).all (checkX tau) = true := by decide +kernel
end R466

end
