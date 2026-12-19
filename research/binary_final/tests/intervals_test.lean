import BinaryDesign.Intervals
/-! Small check: `designL_intervals` instantiates (n = 4097, gadget case) and the family table. -/
open PowerProducts.DesignL
example : IntervalsSpec 4097 := designL_intervals 4097 (by norm_num)
#eval (gExps (coins 4096)).mergeSort (· ≤ ·) |>.map (· + 1 - x1 4096)  -- expect 0,1,2,4,5,6,8,10,12,14,16,18
