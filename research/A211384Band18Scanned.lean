import A211384Band18Part0
import A211384Band18Part1
import A211384Band18Part2
import A211384Band18Part3
import A211384Band18Part4
import A211384Band18Part5
import A211384Band18Part6
import A211384Band18Part7
import A211384Band18Part8
import A211384Band18Part9
import A211384Band18Part10
import A211384Band18Part11
import A211384Band18Part12
import A211384Band18Part13
import A211384Band18Part14
import A211384Band18Part15
import A211384Band18Part16
import A211384Band18Part17
import A211384Band18Part18
import A211384Band18Part19

namespace A211384Band18

theorem scanned : window 0 5000 :=
  (window.add (window.add (window.add (window.add sweep_0 sweep_1) (window.add sweep_2 (window.add sweep_3 sweep_4))) (window.add (window.add sweep_5 sweep_6) (window.add sweep_7 (window.add sweep_8 sweep_9)))) (window.add (window.add (window.add sweep_10 sweep_11) (window.add sweep_12 (window.add sweep_13 sweep_14))) (window.add (window.add sweep_15 sweep_16) (window.add sweep_17 (window.add sweep_18 sweep_19)))))

end A211384Band18
#print axioms A211384Band18.scanned
