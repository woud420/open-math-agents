import A211384Track22FiniteCornerRiseMarks

/-!
# An irreducible family of earlier quotients at every available scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def RiseObstacle (p q z m : Nat) := ∃ l⊆primeRows z, RiseMinimal p q z m l

theorem Peak.rise_obstacle (h : Peak p q z) (hc : ¬IsPrime z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hm : 0<m) (ht : riseRemainder p q z*m≤slots p q z) :
    RiseObstacle p q z m := by
  have hr := h.rise_pressure ha hb
  have hl := (rise_mix_cover h.pair.left h.pair.right h.base hc ha hb).1
  apply rise_minimum hl hm
  apply Nat.lt_of_mul_lt_mul_left (a:=riseRemainder p q z)
  rw [←Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ht) hr

theorem Peak.rise_repeat_obstacle (h : Peak p p z) (hc : ¬IsPrime z)
    (ha : a (p*z)=modulus (p*z)) (hm : 0<m) (ht : m≤slots p p z) :
    RiseObstacle p p z m := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hz := Nat.zero_lt_of_lt h.base
  obtain ⟨hl,hd⟩ := rise_square_cover h.pair.left h.base hc ha
  rw [Nat.one_mul] at hd
  apply rise_minimum hl hm
  have hh := Nat.le_of_dvd (corner_num_pos hz) (rise_floor_dvd (z:=z) (p:=p) (q:=p) hp hp hz
    (fun i hi=>(hl i hi).1))
  have hu := (corner_num_slots h.pair.left.large h.pair.left.large hz).1
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul ht hh)
    (Nat.lt_of_lt_of_le hu (Nat.le_of_dvd (rise_z_pos hp hz) hd))

theorem Peak.rise_obstacle_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hm : 0<m) (ht : riseRemainder p q z*m≤slots p q z)
    (hn : ¬RiseObstacle p q z m) : FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  exact hn (h.rise_obstacle (fun hh=>hc (prime_iff.mp hh)) ha hb hm ht)

end A211384Rounding
#print axioms A211384Rounding.Peak.rise_obstacle
#print axioms A211384Rounding.Peak.rise_repeat_obstacle
#print axioms A211384Rounding.Peak.rise_obstacle_descent
