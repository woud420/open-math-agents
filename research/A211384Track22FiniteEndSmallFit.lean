import A211384Track22FiniteEndSmallCube
import A211384Track22InterpSplitLow

/-!
# Three-prime interpolation at the two smaller support primes
-/
namespace A211384Rounding

variable {p q r x n u v : Nat}

theorem small_odd_fit (hp : p=2 ∨ p=3) (hq : IsPrime q) (hr : IsPrime r)
    (hi : p<q) (hj : q<r) (he : p≠2 ∨ q≠3 ∨ r≠5) :
    ∃ k, 0<k ∧ ¬2∣k ∧ p*r≤k*q ∧ 6*k≤5*r := by
  have ho := odd_prime_not_even hq (by omega)
  have ho' := odd_prime_not_even hr (by omega)
  have hl : 3≤q := by omega
  have hh := Nat.mul_le_mul_right r hl
  obtain ⟨k,hk,hk',h₁,h₂⟩ := interp_odd_near (by omega : 0<q)
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<r))
  by_cases ha : q=3
  · have hb : p=2 := by omega
    subst p q
    have hn : r≠9 := by intro h9;subst r;have := hr.factors 3 ⟨3,rfl⟩;omega
    rw [Nat.mul_comm k] at h₂
    exact ⟨k,hk,hk',h₁,by omega⟩
  by_cases ht : r=7
  · have hq' : q=5 := by omega
    subst r q
    rcases hp with rfl|rfl
    · exact ⟨3,by decide⟩
    exact ⟨5,by decide⟩
  refine ⟨k,hk,hk',h₁,?_⟩
  have hd := Nat.mul_le_mul_right r (by omega : 5≤q)
  have hv := Nat.mul_le_mul_right q (by omega : 9≤r)
  rw [Nat.mul_comm r q] at hv
  have hu := Nat.mul_le_mul_right r (by omega : p≤3)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<q)
  rw [Nat.mul_assoc,Nat.mul_assoc 5,Nat.mul_comm r q]
  omega

theorem small_even_fit (hp : 5≤p) (ho : ¬2∣p) (hq : ¬2∣q)
    (hi : p<q) (hj : q<r) :
    ∃ j k, 0<j ∧ 0<k ∧ ¬2∣j ∧ p≤2*j ∧ p*r≤k*(2*q) ∧ 6*(j*(2*k))≤5*(p*r) := by
  let j := (p+1)/4*2+1
  have hj' : 0<j ∧ ¬2∣j ∧ p≤2*j ∧ 6*j≤5*p := by unfold j;omega
  obtain ⟨k,hk,h₁,h₂⟩ := ceil_mul (by omega : 0<2*q)
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<r))
  have ha := Nat.mul_le_mul_right r (by omega : p+2≤q)
  rw [Nat.add_mul] at ha
  have he : 2*k≤r := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<q)
    rw [Nat.mul_assoc,Nat.mul_left_comm 2 k,Nat.mul_comm r q]
    omega
  refine ⟨j,k,hj'.1,hk,hj'.2.1,hj'.2.2.1,h₁,?_⟩
  rw [←Nat.mul_assoc,←Nat.mul_assoc 5]
  exact Nat.mul_le_mul hj'.2.2.2 he

end A211384Rounding
#print axioms A211384Rounding.small_odd_fit
#print axioms A211384Rounding.small_even_fit
