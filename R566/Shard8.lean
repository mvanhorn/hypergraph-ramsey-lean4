module
import R566.Shard5

public import R566.Defs

@[expose] public section

namespace R566

theorem inv5_1x_shard_8 : ([10, 17, 29, 46, 52, 69, 73]).all checkInv5Swap1XRow = true := by decide +kernel
theorem t0_shard_8 : ([10, 17, 29, 46, 52, 69, 73]).all (checkT0Row col5Raw col5Ord) = true := by decide +kernel
theorem t1_shard_8 : ([10, 17, 29, 46, 52, 69, 73]).all checkT1Row = true := by decide +kernel

end R566

end
