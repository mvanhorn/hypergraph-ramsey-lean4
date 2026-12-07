module
import R566.Shard7

public import R566.Defs

@[expose] public section

namespace R566

theorem inv5_1x_shard_10 : ([12, 15, 27, 48, 55, 64, 80]).all checkInv5Swap1XRow = true := by decide +kernel
theorem t0_shard_10 : ([12, 15, 27, 48, 55, 64, 80]).all (checkT0Row col5Raw col5Ord) = true := by decide +kernel
theorem t1_shard_10 : ([12, 15, 27, 48, 55, 64, 80]).all checkT1Row = true := by decide +kernel

end R566

end
