module
import R466.Shard0

public import R466.Defs

@[expose] public section

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace R466
theorem shard_3 : ([34, 35, 41, 42, 43, 44, 45, 46, 47, 48] : List Nat).all (checkX tau) = true := by decide +kernel
end R466

end
