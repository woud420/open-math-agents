import Init

/-!
# Optimizing a divisor in the earlier composite test
-/
namespace A211384Rounding

variable {a : Nat → Nat} {x y z i j d b c k m p q u v t : Nat}


/-- The first multiple of d strictly above x+1. -/
def next (x d : Nat) := x + (d - (x+1)%d + 1)

theorem next_upper (h : x+1 < y) (hd : d ∣ y) : next x d ≤ y := by
  have hp := Nat.pos_of_dvd_of_pos hd (by omega)
  have hm := Nat.mod_lt (x+1) hp
  have he := Nat.mod_add_div (x+1) d
  have hh := Nat.le_of_dvd (show 0 < y-d*((x+1)/d) by omega)
    (Nat.dvd_sub hd (Nat.dvd_mul_right d _))
  unfold next
  omega

theorem next_unit (hd : d ∣ x+1) : next x d = x+1+d := by
  unfold next
  rw [Nat.mod_eq_zero_of_dvd hd]
  omega

theorem next_full (h : x < y) :
    next x y = if y = x+1 then 2*y else y := by
  by_cases he : y = x+1
  · rw [if_pos he, he, next_unit (Nat.dvd_refl _)]
    omega
  unfold next
  rw [if_neg he, Nat.mod_eq_of_lt (by omega : x+1 < y)]
  omega

theorem next_max (h : x < y) (hd : d ∣ y) : next x d ≤ next x y := by
  rw [next_full h]
  by_cases he : y = x+1
  · rw [if_pos he, he]
    rw [he] at hd
    rw [next_unit hd]
    have := Nat.le_of_dvd (by omega : 0 < x+1) hd
    omega
  rw [if_neg he]
  exact next_upper (by omega) hd

def proposal (a : Nat → Nat) (i d z : Nat) :=
  next (a (i-1)) d + (z-i)

theorem budget_full (hi : a (i-1) < a i) (hd : d ∣ a i) :
    proposal a i d z ≤ proposal a i (a i) z :=
  Nat.add_le_add_right (next_max hi hd) _

theorem proposal_unit (he : a i = a (i-1)+1) (hd : d ∣ a i) :
    proposal a i d z = a i+d+(z-i) := by
  rw [proposal, next_unit (show d ∣ a (i-1)+1 by rw [←he]; exact hd), ←he]

theorem proposal_excess (hi : a (i-1) < a i) (hd : d ∣ a i)
    (hg : a i+(z-i) ≤ a z) :
    a z < proposal a i d z ↔ a i = a (i-1)+1 ∧ a z-(a i+(z-i)) < d := by
  by_cases he : a i = a (i-1)+1
  · rw [proposal_unit he hd]
    omega
  have := next_upper (by omega : a (i-1)+1 < a i) hd
  unfold proposal
  omega

end A211384Rounding
#print axioms A211384Rounding.next_upper
#print axioms A211384Rounding.next_full
#print axioms A211384Rounding.next_max
#print axioms A211384Rounding.budget_full
#print axioms A211384Rounding.proposal_excess
