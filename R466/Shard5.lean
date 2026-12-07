module
import R466.Shard2

public import R466.Defs

@[expose] public section

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace R466
theorem shard_5 : ([69, 70, 71, 72, 73, 74, 75, 78, 79, 80] : List Nat).all (checkX tau) = true := by decide +kernel
end R466

end
