module

public import R566.Defs

@[expose] public section

namespace R566

theorem inv5_1x_shard_1 : ([3, 24, 36, 42, 56, 62, 81]).all checkInv5Swap1XRow = true := by decide +kernel
theorem t0_shard_1 : ([3, 24, 36, 42, 56, 62, 81]).all (checkT0Row col5Raw col5Ord) = true := by decide +kernel
theorem t1_shard_1 : ([3, 24, 36, 42, 56, 62, 81]).all checkT1Row = true := by decide +kernel

end R566

end
