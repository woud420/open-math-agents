import A211384OrderData

/-!
# A common multiple test at prime squares, allowing any base a(p)

A unit step with a(p²) = a(p)^m implies a(d) divides a(p)^m−1
for every divisor d of p²−1. Most often d = p+1 suffices. The
table below supplies a different divisor in 336 cases. The kernel
checks the divisibility of d, its range and the failed congruence.
-/

namespace A211384SmallExponent
open A211384Million A211384OrderData

set_option maxRecDepth 48000
set_option maxHeartbeats 32000000

def M : ℕ := 16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000

private def pivots (i : ℕ) : List (ℕ × ℕ) :=
  match i with
  | 1 => [(1009,28280),(1013,23322),(1021,30660),(1033,24816),(1039,6240),(1061,21240),(1063,19152),(1087,6528),(1097,8784),(1103,32016),(1109,4440),(1117,34658),(1123,24728),(1129,27120),(1151,28800),(1171,30472),(1187,2376),(1217,38976),(1229,377610),(1231,36960),(1249,40000),(1259,21420),(1289,36120),(1291,38760),(1301,33852),(1307,427062),(1321,39660),(1399,8400),(1409,45120),(1429,40040),(1439,2880),(1453,31988),(1459,39420),(1471,44160),(1487,368528),(1511,15120),(1543,9264),(1549,27900),(1559,29640),(1567,45472),(1571,15720),(1579,9480),(1583,22176),(1601,51264),(1607,35376),(1609,38640),(1667,28356),(1669,20040),(1709,47880),(1721,13776),(1741,52260),(1747,31464),(1787,33972),(1801,54060),(1861,57722),(1871,41184),(1889,60480),(1913,15312),(1931,19320),(1949,7800),(1951,58560),(1973,57246),(1993,47856),(1997,498501)]
  | 2 => [(2003,52104),(2029,52780),(2053,55458),(2063,354664),(2069,45540),(2081,66624),(2087,29232),(2089,60610),(2111,21120),(2113,67648),(2141,42840),(2143,45024),(2179,47960),(2203,404434),(2221,66660),(2243,42636),(2273,72768),(2287,41184),(2293,27528),(2311,69360),(2351,58800),(2357,73098),(2381,66696),(2383,14304),(2393,62244),(2417,38688),(2437,70702),(2447,4896),(2459,403112),(2531,58236),(2551,76560),(2591,36288),(2609,41760),(2617,62832),(2621,52440),(2659,15960),(2663,58608),(2671,80160),(2677,32136),(2683,48312),(2711,27120),(2713,65136),(2719,48960),(2753,88128),(2789,47430),(2791,86552),(2819,397338),(2833,68016),(2837,365844),(2861,74412),(2897,46368),(2927,64416),(2969,83160)]
  | 3 => [(3037,69874),(3049,73200),(3067,64428),(3083,70932),(3089,49440),(3163,98084),(3203,6408),(3251,84552),(3257,71676),(3271,98160),(3299,56100),(3319,69720),(3323,73128),(3329,106560),(3371,473485),(3389,94920),(3391,101760),(3533,14136),(3541,106260),(3547,63864),(3571,107160),(3593,28752),(3659,113460),(3671,36720),(3677,14712),(3709,66780),(3719,96720),(3739,78540),(3821,76440),(3847,23088),(3863,7728),(3919,23520),(3923,427498),(3943,106488),(3947,370924),(3989,15960)]
  | 4 => [(4003,116116),(4049,93150),(4073,32592),(4157,16632),(4159,112320),(4241,84840),(4271,59808),(4289,137280),(4337,69408),(4339,78120),(4391,43920),(4421,114972),(4423,97328),(4451,111300),(4547,54552),(4591,137760),(4657,111792),(4691,65688),(4729,113520),(4751,118800),(4759,123760),(4783,28704),(4861,145860),(4871,48720),(4877,112194),(4919,9840),(4943,69216),(4987,89784),(4999,105000)]
  | 5 => [(5009,80160),(5039,110880),(5059,91080),(5167,108528),(5237,146664),(5279,153120),(5381,107640),(5393,86304),(5407,91936),(5477,21912),(5479,120560),(5531,77448),(5573,156072),(5623,33744),(5647,33888),(5651,141300),(5657,158424),(5669,147420),(5683,34104),(5741,160776),(5783,80976),(5813,23256),(5851,175560),(5981,155532)]
  | 6 => [(6011,60120),(6089,48720),(6343,133224),(6379,38280),(6421,192660),(6449,199950),(6619,39720),(6679,140280),(6709,174460),(6761,175812),(6763,155572),(6833,191352),(6857,54864),(6947,159804),(6967,188136),(6991,209760)]
  | 7 => [(7039,161920),(7069,219170),(7151,185952),(7207,43248),(7229,187980),(7237,195426),(7253,203112),(7309,211990),(7451,186300),(7457,238656),(7481,164604),(7583,128928),(7589,212520),(7621,228660),(7669,207090),(7699,46200),(7789,171380),(7829,148770)]
  | 8 => [(8009,224280),(8161,261184),(8179,237220),(8191,245760),(8329,199920),(8429,236040),(8431,252960),(8501,212550),(8513,272448),(8527,247312),(8609,275520),(8693,34776),(8699,17400)]
  | 9 => [(9029,36120),(9041,180840),(9439,245440),(9461,208164),(9463,179816),(9521,266616),(9547,57288),(9803,284316),(9883,266868)]
  | 10 => [(10009,240240),(10099,272700),(10247,20496),(10259,235980),(10303,175168),(10529,336960),(10639,287280),(10687,277888),(10781,301896),(10859,483270)]
  | 11 => [(11059,210140),(11119,189040),(11159,156240),(11239,67440),(11351,283800),(11399,22800),(11719,363320),(11831,307632),(11933,226746),(11959,71760),(11969,383040)]
  | 12 => [(12143,315744),(12703,368416)]
  | 13 => [(13033,312816),(13049,365400),(13397,227766),(13879,374760)]
  | 14 => [(14249,370500),(14321,286440),(14387,28776),(14629,336490),(14633,453654),(14741,324324),(14851,445560),(14951,388752)]
  | 15 => [(15289,428120),(15427,277704),(15497,402948),(15679,407680),(15731,409032),(15749,488250),(15791,157920)]
  | 16 => [(16217,129744),(16567,364496)]
  | 17 => [(17351,433800),(17579,386760)]
  | 18 => [(18191,309264),(18287,36576),(18353,293664),(18787,291214)]
  | 20 => [(20149,463450),(20177,322848),(20231,343944),(20509,246120),(20939,397860)]
  | 21 => [(21319,469040),(21617,345888),(21911,306768)]
  | 22 => [(22247,311472)]
  | 23 => [(23087,392496),(23369,268755),(23459,46920)]
  | 24 => [(24749,284625)]
  | 25 => [(25759,463680)]
  | 27 => [(27431,356616),(27539,385560),(27809,444960)]
  | 28 => [(28927,260352)]
  | 33 => [(33023,363264),(33739,202440)]
  | 35 => [(35969,383680)]
  | 38 => [(38873,310992)]
  | 40 => [(40193,428736)]
  | 44 => [(44839,403560)]
  | _ => []

def divisor (p : ℕ) : ℕ :=
  if 45000 ≤ p then p+1 else
  ((pivots (p/1000)).lookup p).getD (p+1)

def row (p : ℕ) : Bool :=
  let d := divisor p
  !prime p || (1 < d && d ≤ 500000 && (p^2-1)%d == 0 && !returns (lookup p) (lookup d) M)

def scan (s : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => scan s i && row (s+i+1)

private theorem append_scan {s i k : ℕ} (h : scan s i = true)
    (h' : scan (s+i) k = true) : scan s (i+k) = true := by
  induction k with
  | zero => exact h
  | succ j ih =>
    rw [scan,Bool.and_eq_true] at h'
    rw [Nat.add_succ,scan,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

private theorem step0 : scan 1000 4000 = true := by
  decide +kernel

private theorem step1 : scan 1000 9000 = true := by
  refine append_scan (k:=5000) step0 ?_
  decide +kernel

private theorem step2 : scan 1000 14000 = true := by
  refine append_scan (k:=5000) step1 ?_
  decide +kernel

private theorem step3 : scan 1000 19000 = true := by
  refine append_scan (k:=5000) step2 ?_
  decide +kernel

private theorem step4 : scan 1000 24000 = true := by
  refine append_scan (k:=5000) step3 ?_
  decide +kernel

private theorem step5 : scan 1000 29000 = true := by
  refine append_scan (k:=5000) step4 ?_
  decide +kernel

private theorem step6 : scan 1000 34000 = true := by
  refine append_scan (k:=5000) step5 ?_
  decide +kernel

private theorem step7 : scan 1000 39000 = true := by
  refine append_scan (k:=5000) step6 ?_
  decide +kernel

private theorem step8 : scan 1000 44000 = true := by
  refine append_scan (k:=5000) step7 ?_
  decide +kernel

private theorem step9 : scan 1000 49000 = true := by
  refine append_scan (k:=5000) step8 ?_
  decide +kernel

private theorem step10 : scan 1000 54000 = true := by
  refine append_scan (k:=5000) step9 ?_
  decide +kernel

private theorem step11 : scan 1000 59000 = true := by
  refine append_scan (k:=5000) step10 ?_
  decide +kernel

private theorem step12 : scan 1000 64000 = true := by
  refine append_scan (k:=5000) step11 ?_
  decide +kernel

private theorem step13 : scan 1000 69000 = true := by
  refine append_scan (k:=5000) step12 ?_
  decide +kernel

private theorem step14 : scan 1000 74000 = true := by
  refine append_scan (k:=5000) step13 ?_
  decide +kernel

private theorem step15 : scan 1000 79000 = true := by
  refine append_scan (k:=5000) step14 ?_
  decide +kernel

private theorem step16 : scan 1000 84000 = true := by
  refine append_scan (k:=5000) step15 ?_
  decide +kernel

private theorem step17 : scan 1000 89000 = true := by
  refine append_scan (k:=5000) step16 ?_
  decide +kernel

private theorem step18 : scan 1000 94000 = true := by
  refine append_scan (k:=5000) step17 ?_
  decide +kernel

private theorem step19 : scan 1000 99000 = true := by
  refine append_scan (k:=5000) step18 ?_
  decide +kernel

private theorem step20 : scan 1000 104000 = true := by
  refine append_scan (k:=5000) step19 ?_
  decide +kernel

private theorem step21 : scan 1000 109000 = true := by
  refine append_scan (k:=5000) step20 ?_
  decide +kernel

private theorem step22 : scan 1000 114000 = true := by
  refine append_scan (k:=5000) step21 ?_
  decide +kernel

private theorem step23 : scan 1000 119000 = true := by
  refine append_scan (k:=5000) step22 ?_
  decide +kernel

private theorem step24 : scan 1000 124000 = true := by
  refine append_scan (k:=5000) step23 ?_
  decide +kernel

private theorem step25 : scan 1000 129000 = true := by
  refine append_scan (k:=5000) step24 ?_
  decide +kernel

private theorem step26 : scan 1000 134000 = true := by
  refine append_scan (k:=5000) step25 ?_
  decide +kernel

private theorem step27 : scan 1000 139000 = true := by
  refine append_scan (k:=5000) step26 ?_
  decide +kernel

private theorem step28 : scan 1000 144000 = true := by
  refine append_scan (k:=5000) step27 ?_
  decide +kernel

private theorem step29 : scan 1000 149000 = true := by
  refine append_scan (k:=5000) step28 ?_
  decide +kernel

private theorem step30 : scan 1000 154000 = true := by
  refine append_scan (k:=5000) step29 ?_
  decide +kernel

private theorem step31 : scan 1000 159000 = true := by
  refine append_scan (k:=5000) step30 ?_
  decide +kernel

private theorem step32 : scan 1000 164000 = true := by
  refine append_scan (k:=5000) step31 ?_
  decide +kernel

private theorem step33 : scan 1000 169000 = true := by
  refine append_scan (k:=5000) step32 ?_
  decide +kernel

private theorem step34 : scan 1000 174000 = true := by
  refine append_scan (k:=5000) step33 ?_
  decide +kernel

private theorem step35 : scan 1000 179000 = true := by
  refine append_scan (k:=5000) step34 ?_
  decide +kernel

private theorem step36 : scan 1000 184000 = true := by
  refine append_scan (k:=5000) step35 ?_
  decide +kernel

private theorem step37 : scan 1000 189000 = true := by
  refine append_scan (k:=5000) step36 ?_
  decide +kernel

private theorem step38 : scan 1000 194000 = true := by
  refine append_scan (k:=5000) step37 ?_
  decide +kernel

private theorem step39 : scan 1000 199000 = true := by
  refine append_scan (k:=5000) step38 ?_
  decide +kernel

private theorem step40 : scan 1000 204000 = true := by
  refine append_scan (k:=5000) step39 ?_
  decide +kernel

private theorem step41 : scan 1000 209000 = true := by
  refine append_scan (k:=5000) step40 ?_
  decide +kernel

private theorem step42 : scan 1000 214000 = true := by
  refine append_scan (k:=5000) step41 ?_
  decide +kernel

private theorem step43 : scan 1000 219000 = true := by
  refine append_scan (k:=5000) step42 ?_
  decide +kernel

private theorem step44 : scan 1000 224000 = true := by
  refine append_scan (k:=5000) step43 ?_
  decide +kernel

private theorem step45 : scan 1000 229000 = true := by
  refine append_scan (k:=5000) step44 ?_
  decide +kernel

private theorem step46 : scan 1000 234000 = true := by
  refine append_scan (k:=5000) step45 ?_
  decide +kernel

private theorem step47 : scan 1000 239000 = true := by
  refine append_scan (k:=5000) step46 ?_
  decide +kernel

private theorem step48 : scan 1000 244000 = true := by
  refine append_scan (k:=5000) step47 ?_
  decide +kernel

private theorem step49 : scan 1000 249000 = true := by
  refine append_scan (k:=5000) step48 ?_
  decide +kernel

private theorem step50 : scan 1000 254000 = true := by
  refine append_scan (k:=5000) step49 ?_
  decide +kernel

private theorem step51 : scan 1000 259000 = true := by
  refine append_scan (k:=5000) step50 ?_
  decide +kernel

private theorem step52 : scan 1000 264000 = true := by
  refine append_scan (k:=5000) step51 ?_
  decide +kernel

private theorem step53 : scan 1000 269000 = true := by
  refine append_scan (k:=5000) step52 ?_
  decide +kernel

private theorem step54 : scan 1000 274000 = true := by
  refine append_scan (k:=5000) step53 ?_
  decide +kernel

private theorem step55 : scan 1000 279000 = true := by
  refine append_scan (k:=5000) step54 ?_
  decide +kernel

private theorem step56 : scan 1000 284000 = true := by
  refine append_scan (k:=5000) step55 ?_
  decide +kernel

private theorem step57 : scan 1000 289000 = true := by
  refine append_scan (k:=5000) step56 ?_
  decide +kernel

private theorem step58 : scan 1000 294000 = true := by
  refine append_scan (k:=5000) step57 ?_
  decide +kernel

private theorem step59 : scan 1000 299000 = true := by
  refine append_scan (k:=5000) step58 ?_
  decide +kernel

private theorem step60 : scan 1000 304000 = true := by
  refine append_scan (k:=5000) step59 ?_
  decide +kernel

private theorem step61 : scan 1000 309000 = true := by
  refine append_scan (k:=5000) step60 ?_
  decide +kernel

private theorem step62 : scan 1000 314000 = true := by
  refine append_scan (k:=5000) step61 ?_
  decide +kernel

private theorem step63 : scan 1000 319000 = true := by
  refine append_scan (k:=5000) step62 ?_
  decide +kernel

private theorem step64 : scan 1000 324000 = true := by
  refine append_scan (k:=5000) step63 ?_
  decide +kernel

private theorem step65 : scan 1000 329000 = true := by
  refine append_scan (k:=5000) step64 ?_
  decide +kernel

private theorem step66 : scan 1000 334000 = true := by
  refine append_scan (k:=5000) step65 ?_
  decide +kernel

private theorem step67 : scan 1000 339000 = true := by
  refine append_scan (k:=5000) step66 ?_
  decide +kernel

private theorem step68 : scan 1000 344000 = true := by
  refine append_scan (k:=5000) step67 ?_
  decide +kernel

private theorem step69 : scan 1000 349000 = true := by
  refine append_scan (k:=5000) step68 ?_
  decide +kernel

private theorem step70 : scan 1000 354000 = true := by
  refine append_scan (k:=5000) step69 ?_
  decide +kernel

private theorem step71 : scan 1000 359000 = true := by
  refine append_scan (k:=5000) step70 ?_
  decide +kernel

private theorem step72 : scan 1000 364000 = true := by
  refine append_scan (k:=5000) step71 ?_
  decide +kernel

private theorem step73 : scan 1000 369000 = true := by
  refine append_scan (k:=5000) step72 ?_
  decide +kernel

private theorem step74 : scan 1000 374000 = true := by
  refine append_scan (k:=5000) step73 ?_
  decide +kernel

private theorem step75 : scan 1000 379000 = true := by
  refine append_scan (k:=5000) step74 ?_
  decide +kernel

private theorem step76 : scan 1000 384000 = true := by
  refine append_scan (k:=5000) step75 ?_
  decide +kernel

private theorem step77 : scan 1000 389000 = true := by
  refine append_scan (k:=5000) step76 ?_
  decide +kernel

private theorem step78 : scan 1000 394000 = true := by
  refine append_scan (k:=5000) step77 ?_
  decide +kernel

private theorem step79 : scan 1000 399000 = true := by
  refine append_scan (k:=5000) step78 ?_
  decide +kernel

private theorem step80 : scan 1000 404000 = true := by
  refine append_scan (k:=5000) step79 ?_
  decide +kernel

private theorem step81 : scan 1000 409000 = true := by
  refine append_scan (k:=5000) step80 ?_
  decide +kernel

private theorem step82 : scan 1000 414000 = true := by
  refine append_scan (k:=5000) step81 ?_
  decide +kernel

private theorem step83 : scan 1000 419000 = true := by
  refine append_scan (k:=5000) step82 ?_
  decide +kernel

private theorem step84 : scan 1000 424000 = true := by
  refine append_scan (k:=5000) step83 ?_
  decide +kernel

private theorem step85 : scan 1000 429000 = true := by
  refine append_scan (k:=5000) step84 ?_
  decide +kernel

private theorem step86 : scan 1000 434000 = true := by
  refine append_scan (k:=5000) step85 ?_
  decide +kernel

private theorem step87 : scan 1000 439000 = true := by
  refine append_scan (k:=5000) step86 ?_
  decide +kernel

private theorem step88 : scan 1000 444000 = true := by
  refine append_scan (k:=5000) step87 ?_
  decide +kernel

private theorem step89 : scan 1000 449000 = true := by
  refine append_scan (k:=5000) step88 ?_
  decide +kernel

private theorem step90 : scan 1000 454000 = true := by
  refine append_scan (k:=5000) step89 ?_
  decide +kernel

private theorem step91 : scan 1000 459000 = true := by
  refine append_scan (k:=5000) step90 ?_
  decide +kernel

private theorem step92 : scan 1000 464000 = true := by
  refine append_scan (k:=5000) step91 ?_
  decide +kernel

private theorem step93 : scan 1000 469000 = true := by
  refine append_scan (k:=5000) step92 ?_
  decide +kernel

private theorem step94 : scan 1000 474000 = true := by
  refine append_scan (k:=5000) step93 ?_
  decide +kernel

private theorem step95 : scan 1000 479000 = true := by
  refine append_scan (k:=5000) step94 ?_
  decide +kernel

private theorem step96 : scan 1000 484000 = true := by
  refine append_scan (k:=5000) step95 ?_
  decide +kernel

private theorem step97 : scan 1000 489000 = true := by
  refine append_scan (k:=5000) step96 ?_
  decide +kernel

private theorem step98 : scan 1000 494000 = true := by
  refine append_scan (k:=5000) step97 ?_
  decide +kernel

theorem step99 : scan 1000 499000 = true := by
  refine append_scan (k:=5000) step98 ?_
  decide +kernel

end A211384SmallExponent
