module
import R466.Shard6

public import R466.Defs

@[expose] public section

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace R466
theorem shard_9 : ([144, 145, 146, 147, 151, 152, 160, 165, 168, 173] : List Nat).all (checkX tau) = true := by decide +kernel
end R466

end
