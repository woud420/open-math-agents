import A211384UniversalRange0
import A211384UniversalRange15
import A211384UniversalRange30
import A211384UniversalRange45
import A211384UniversalRange60
import A211384UniversalRange75
import A211384UniversalRange90
import A211384UniversalRange105
import A211384UniversalRange120
import A211384UniversalRange135
import A211384UniversalRange150

namespace A211384Universal.Budget
set_option maxHeartbeats 3000000

theorem covered {m : ℕ} (hl : 2500000 ≤ m) (hu : m ≤ 2^128) :
    Room 150 m (2*(5*m/3-1)) := by
  by_cases h : m < 148616033
  · exact segment0 (by omega) h
  by_cases h : m < 104319680513
  · exact segment15 (by omega) h
  by_cases h : m < 140828823519233
  · exact segment30 (by omega) h
  by_cases h : m < 295048531507412993
  · exact segment45 (by omega) h
  by_cases h : m < 627251549281076641793
  · exact segment60 (by omega) h
  by_cases h : m < 1334038738320129903296513
  · exact segment75 (by omega) h
  by_cases h : m < 2837262839645100288331743233
  · exact segment90 (by omega) h
  by_cases h : m < 6034354382786398501466382794753
  · exact segment105 (by omega) h
  by_cases h : m < 12834000616338673890530807504699393
  · exact segment120 (by omega) h
  by_cases h : m < 27295641156766013174260439062499295233
  · exact segment135 (by omega) h
  exact segment150 (by omega) (by omega)

end A211384Universal.Budget
#print axioms A211384Universal.Budget.covered
