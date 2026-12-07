module
import R466.Shard4

public import R466.Defs

@[expose] public section

set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

namespace R466
theorem shard_7 : ([95, 96, 97, 98, 101, 102, 103, 104, 108, 113] : List Nat).all (checkX tau) = true := by decide +kernel
end R466

end
