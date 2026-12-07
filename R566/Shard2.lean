module

public import R566.Defs

@[expose] public section

namespace R566

theorem inv5_1x_shard_2 : ([4, 23, 35, 40, 59, 67, 75]).all checkInv5Swap1XRow = true := by decide +kernel
theorem t0_shard_2 : ([4, 23, 35, 40, 59, 67, 75]).all (checkT0Row col5Raw col5Ord) = true := by decide +kernel
theorem t1_shard_2 : ([4, 23, 35, 40, 59, 67, 75]).all checkT1Row = true := by decide +kernel

end R566

end
