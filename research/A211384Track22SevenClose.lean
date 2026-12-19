import A211384Track22SevenBound

/-!
# Placing two doubling intervals after seven times the smaller prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def close_windows (q r : Nat) := ∃ u v, 1<u ∧ 1<v ∧ u≤2*q ∧ v≤2*q ∧
    r≤2*u ∧ r≤2*v ∧ 7*q≤5*u ∧ 2*(5*u)≤9*v ∧ 9*v≤7*r

theorem close_placement (hq : 100≤q) (hr : 2*q+3≤r) (hl : 2*r≤7*q) :
    close_windows q r := by
  let u := max ((7*q+4)/5) ((r+1)/2)
  let v := (10*u+8)/9
  have hu : 7*q≤5*u ∧ r≤2*u ∧ (5*u≤7*q+4 ∨ 2*u≤r+1) := by unfold u;omega
  have hv : 10*u≤9*v ∧ 9*v≤10*u+8 := by unfold v;omega
  exact ⟨u,v,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega⟩

theorem Prior.close_one (h : Prior n) (hu : 1<u)
    (hi : u≤2*q) (hr : r≤2*u) (hk : 0<k) (ho : ¬2∣k)
    (hn : 2*(k*u)<n) (hc : Q 2 q≤b) : a r≤Q 2 (k*u)*(b*a q) := by
  have hh := Nat.mul_le_mul_right (a q) hc
  rw [quot] at hh
  have hv := Nat.mul_le_mul (h.scale twoPrime hu hk (.inr ho) hn)
    (Nat.le_trans (term_mono hi) hh)
  rw [quot] at hv
  exact Nat.le_trans (term_mono hr) hv

theorem close_pair (hu : 7*q≤u) (hv : 2*u≤v) (hl : v≤7*r)
    (hc : Q 2 (7*r)≤b) :
    (Q 2 u*Q 2 v)*a (7*q)≤b*a (7*r) := by
  have hh := Nat.mul_le_mul_left (Q 2 u) (term_mono hu)
  rw [quot] at hh
  have hi := Nat.mul_le_mul_left (Q 2 v) (Nat.le_trans hh (term_mono hv))
  rw [quot] at hi
  have ht := Nat.mul_le_mul_right (a (7*r)) hc
  rw [quot] at ht
  rw [Nat.mul_comm (Q 2 u),Nat.mul_assoc]
  exact Nat.le_trans hi (Nat.le_trans (term_mono (by omega)) ht)

end A211384Rounding
#print axioms A211384Rounding.close_placement
#print axioms A211384Rounding.Prior.close_one
#print axioms A211384Rounding.close_pair
