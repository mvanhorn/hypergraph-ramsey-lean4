module
import R566.Shard6

public import R566.Defs

@[expose] public section

namespace R566

theorem inv5_1x_shard_9 : ([11, 16, 28, 47, 53, 68, 74]).all checkInv5Swap1XRow = true := by decide +kernel
theorem t0_shard_9 : ([11, 16, 28, 47, 53, 68, 74]).all (checkT0Row col5Raw col5Ord) = true := by decide +kernel
theorem t1_shard_9 : ([11, 16, 28, 47, 53, 68, 74]).all checkT1Row = true := by decide +kernel

end R566

end
