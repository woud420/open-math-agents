import A211384Track22ActualShiftOne
import A211384Track22StepThird

/-!
# Exact payment to recover a quotient above a divisible threshold
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def interiorGain (p i : ℕ) := a (p*i-1)-a (p*(i-1))

theorem recover_floor (hp : 1 < p) (hi : 3 ≤ i)
    (hd : K p i ∣ b) (hu : b < Q p i) :
    b*a i ≤ a (p*i-1) := by
  obtain ⟨c,hc⟩ := hd
  have hk := pitch_pos hp (by omega : 0 < i)
  rw [quotient_formula hp hi,hc,Nat.mul_comm (K p i) c] at hu
  have hh := Nat.lt_of_mul_lt_mul_right hu
  rw [hc,Nat.mul_comm (K p i),Nat.mul_assoc]
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos hk (positive (by omega : 0 < i)))).mp
    (by omega)

theorem recover_gain (hp : 1 < p) (hi : 3 ≤ i)
    (hl : Q p (i-1) ≤ b) (hd : K p i ∣ b) (hu : b < Q p i) :
    (b-Q p (i-1))*a (i-1)+b*(a i-a (i-1)) ≤ interiorGain p i := by
  have hg := recover_floor hp hi hd hu
  have ha := Nat.mul_le_mul_right (a (i-1)) hl
  have hx := Nat.mul_le_mul_left b (term_mono (Nat.sub_le i 1))
  rw [quot] at ha
  rw [interiorGain,Nat.sub_mul,Nat.mul_sub,quot]
  omega

theorem recover_descent (hp : 1 < p) (hi : 26 ≤ i) (hn : i < n)
    (hc : ¬i.Prime) (hl : Q p (i-1) ≤ b) (hd : K p i ∣ b) (hu : b < Q p i)
    (ht : interiorGain p i < (b-Q p (i-1))*a (i-1)+2*b) :
    Earlier n := by
  have hh := recover_gain hp (by omega) hl hd hu
  have hv : b*(a i-a (i-1)) < b*2 := by rw [Nat.mul_comm b 2];omega
  have := Nat.lt_of_mul_lt_mul_left hv
  have := gap (Nat.sub_le i 1)
  exact ⟨i,hn,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq];omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.recover_floor
#print axioms A211384Rounding.LastFall.recover_gain
#print axioms A211384Rounding.LastFall.recover_descent
