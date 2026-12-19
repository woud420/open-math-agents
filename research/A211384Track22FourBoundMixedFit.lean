import A211384Track22FourBoundScaledSevenLast

/-!
# Fitting two earlier quotients at the last thirteenfold center
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_mixed_fit (hy : 1000≤y) (hz : 2*y+10≤z) (hl : 2*z+10≤13*y) :
    ∃ i j u v k, 0<i ∧ ¬2∣i ∧ 0<j ∧ ¬2∣j ∧ 0<k ∧
      13*y≤2*u ∧ 13*y≤2*v ∧ u≤k*((z+2)/3) ∧ v≤k*((z+2)/3) ∧
      3*(k*((z+2)/3))≤2*(13*y) ∧ 9*z≤i*u ∧ 2*(i*u)≤2*(13*z) ∧
      13*z≤j*v ∧ 2*(j*v)≤3*(i*u) := by
  by_cases h235 : 100*z≤235*y
  · exact ⟨3,5,min (11*((z+2)/3)) (13*z/3),max ((13*y+1)/2) ((13*z+4)/5),11,by decide,by decide,by decide,
      by decide,by decide,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega⟩
  by_cases h255 : 100*z≤255*y
  · exact ⟨3,5,min (10*((z+2)/3)) (13*z/3),max ((13*y+1)/2) ((13*z+4)/5),10,by decide,by decide,by decide,
      by decide,by decide,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega⟩
  by_cases h310 : 100*z≤310*y
  · exact ⟨5,5,min (8*((z+2)/3)) (13*z/5),max ((13*y+1)/2) ((13*z+4)/5),8,by decide,by decide,by decide,
      by decide,by decide,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega⟩
  by_cases h360 : 100*z≤360*y
  · exact ⟨5,7,min (7*((z+2)/3)) (13*z/5),max ((13*y+1)/2) ((13*z+6)/7),7,by decide,by decide,by decide,
      by decide,by decide,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega⟩
  by_cases h420 : 100*z≤420*y
  · exact ⟨5,7,min (6*((z+2)/3)) (13*z/5),max ((13*y+1)/2) ((13*z+6)/7),6,by decide,by decide,by decide,
      by decide,by decide,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega⟩
  by_cases h515 : 100*z≤515*y
  · exact ⟨7,9,min (5*((z+2)/3)) (13*z/7),max ((13*y+1)/2) ((13*z+8)/9),5,by decide,by decide,by decide,
      by decide,by decide,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega⟩
  exact ⟨7,11,min (4*((z+2)/3)) (13*z/7),max ((13*y+1)/2) ((13*z+10)/11),4,by decide,by decide,by decide,
      by decide,by decide,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.fb_mixed_fit
