module
import R566.Shard4

public import R566.Defs

@[expose] public section

namespace R566

theorem inv5_1x_shard_7 : ([9, 18, 30, 45, 50, 72]).all checkInv5Swap1XRow = true := by decide +kernel
theorem t0_shard_7 : ([9, 18, 30, 45, 50, 72]).all (checkT0Row col5Raw col5Ord) = true := by decide +kernel
theorem t1_shard_7 : ([9, 18, 30, 45, 50, 72]).all checkT1Row = true := by decide +kernel

end R566

end
