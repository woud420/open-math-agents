import A211384Track22FiniteReturnOctaveResult

/-!
# Balancing a rung against one or two dyadic bands at the smallest prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnBand (i j m v b : Nat) :=
  i*m+i+v*(m+1)>j+b*(v*(v+1)/2) ∧ 2*(i+v)≤j ∧
  ∃ k, (b+1)*(j-2*(i+v))≤k*b ∧ 41*(2+m+k)+65*(i*m+(i+1+2*v))≤120*j

def ReturnPlain (i j m : Nat) :=
  147+41*m+65*(i*m)≤65*i+55*j

def ReturnSteep (i j m : Nat) :=
  147+41*m+65*(i*m)≤65*i+55*j+127*((i*m-7*i-8)/12)

theorem return_band_near (hi : 5≤ i) (hj : i*m+i≤j) (ht : j+4< i*m+i+(m+1)) :
    ReturnBand i j m 1 4 ∨ ReturnBand i j m 1 8 := by
  have h₀ := Nat.mul_le_mul_right m hi
  have hm : 4≤m := by omega
  have h₁ := Nat.mul_le_mul_left i hm
  rw [Nat.mul_comm i 4] at h₁
  by_cases hx : j+8< i*m+i+(m+1)
  · right
    exact ⟨by omega,by omega,(9*(j-2*(i+1))+7)/8,by omega,by omega⟩
  left
  exact ⟨by omega,by omega,(5*(j-2*(i+1))+3)/4,by omega,by omega⟩

theorem return_band_mid (hi : 5≤ i) (hl : i≤6) (hj : i*m+i+(m+1)≤j+4)
    (ha : i*m+i≤j) (ht : ¬ReturnPlain i j m) :
    ReturnBand i j m 2 4 := by
  unfold ReturnPlain at ht
  have h₀ := Nat.mul_le_mul_right m hl
  have h₁ := Nat.mul_le_mul_right m hi
  have hm : 6≤m := by omega
  have h₂ := Nat.mul_le_mul_left i hm
  rw [Nat.mul_comm i 6] at h₂
  refine ⟨?_,by omega,(5*(j-2*(i+2))+3)/4,by omega,by omega⟩
  interval_cases i <;> omega

theorem return_band_far (hi : 7≤ i) (hj : i*m+i+(m+1)≤j+4)
    (ha : i*m+i≤j) (ht : ¬ReturnPlain i j m) :
    ReturnSteep i j m := by
  unfold ReturnPlain at ht
  unfold ReturnSteep
  have h₀ := Nat.mul_le_mul_right m hi
  by_cases hm : 11≤m
  · omega
  have h₁ := Nat.mul_le_mul_left i (by omega : m≤10)
  rw [Nat.mul_comm i 10] at h₁
  interval_cases m <;> omega

end A211384Rounding
#print axioms A211384Rounding.return_band_near
#print axioms A211384Rounding.return_band_mid
#print axioms A211384Rounding.return_band_far
