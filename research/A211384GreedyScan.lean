import A211384GreedyBases
import A211384FiveLookup

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

theorem small_range : ∀ i : Fin 501, 26≤ i.val → 8*table5 (2*i.val)≤(table5 (i.val-1))^2 := by
  decide +kernel

theorem bases_ok : ∀ i : Fin 179, base_check table5 i.val=true := by
  decide +kernel

private theorem scan500 : scan table5 seed seed5 1 500=true := by
  decide +kernel

private theorem scan1000 : scan table5 seed seed5 1 1000=true := by
  exact scan_add (l:=500) scan500 (by decide +kernel)

private theorem scan1500 : scan table5 seed seed5 1 1500=true := by
  exact scan_add (l:=500) scan1000 (by decide +kernel)

private theorem scan2000 : scan table5 seed seed5 1 2000=true := by
  exact scan_add (l:=500) scan1500 (by decide +kernel)

private theorem scan2500 : scan table5 seed seed5 1 2500=true := by
  exact scan_add (l:=500) scan2000 (by decide +kernel)

private theorem scan3000 : scan table5 seed seed5 1 3000=true := by
  exact scan_add (l:=500) scan2500 (by decide +kernel)

private theorem scan3500 : scan table5 seed seed5 1 3500=true := by
  exact scan_add (l:=500) scan3000 (by decide +kernel)

private theorem scan4000 : scan table5 seed seed5 1 4000=true := by
  exact scan_add (l:=500) scan3500 (by decide +kernel)

private theorem scan4500 : scan table5 seed seed5 1 4500=true := by
  exact scan_add (l:=500) scan4000 (by decide +kernel)

theorem scan4999 : scan table5 seed seed5 1 4999=true := by
  exact scan_add (l:=499) scan4500 (by decide +kernel)

#print axioms scan4999
#print axioms bases_ok
end A211384GreedyTable.Fifth
