module

public import R566.Defs

@[expose] public section

namespace R566

theorem inv5_1x_shard_0 : ([2, 25, 37, 44, 51, 70, 79]).all checkInv5Swap1XRow = true := by decide +kernel
theorem t0_shard_0 : ([2, 25, 37, 44, 51, 70, 79]).all (checkT0Row col5Raw col5Ord) = true := by decide +kernel
theorem t1_shard_0 : ([2, 25, 37, 44, 51, 70, 79]).all checkT1Row = true := by decide +kernel

end R566

end
