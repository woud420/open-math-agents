import A211384Track22InterpOddFit

/-!
# Comparing a two-prime jump to doubling when both primes are odd
-/
namespace A211384Rounding

variable {r s x i m d : Nat}

theorem interp_odd_place (hr : IsPrime r) (hs : IsPrime s) (ho : 3≤r)
    (hl : r<s) (hx : r≤x) :
    ∃ i m d, 0<i ∧ r*i<s ∧ ¬2∣m ∧ 1<d ∧ d≤i*x ∧
      s*x≤m*d ∧ m*(m*d)<2*(r*(s*x)) := by
  have hp := Nat.mul_pos (by omega : 0<s) (by omega : 0<x)
  by_cases ht : s<2*r
  · refine ⟨1,s,x,by decide,by omega,odd_prime_not_even hs (by omega),by omega,
      by omega,Nat.le_refl _,?_⟩
    rw [←Nat.mul_assoc 2]
    exact Nat.mul_lt_mul_of_pos_right ht hp
  obtain ⟨i,m,hi,hi',hm,hm',hu,hb⟩ := interp_odd_fit hr hs ho (by omega) hx
  have hm₀ : 0<m := by omega
  obtain ⟨d,hd,h₁,h₂⟩ := ceil_mul hm₀ hp
  rw [Nat.mul_comm d] at h₁ h₂
  have hm₂ : m<2*r := by
    have := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hb)
    omega
  have h₃ := Nat.mul_le_mul_right x hu
  rw [Nat.mul_assoc] at h₃
  have h₄ := Nat.le_mul_of_pos_right s (by omega : 0<x)
  have hd' : 1<d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=m)
    rw [Nat.mul_one]
    omega
  refine ⟨i,m,d,hi,hi',hm,hd',?_,h₁,?_⟩
  · apply Nat.le_of_not_lt
    intro hh
    have := Nat.mul_le_mul_left m (show i*x+1≤d by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  have h₅ := Nat.mul_le_mul_left m (show m*d≤s*x+(m-1) by omega)
  rw [Nat.mul_add] at h₅
  rw [Nat.sub_mul,Nat.mul_assoc] at hb
  omega

theorem Prior.interp_odd (h : Prior (2*(r*(s*x)))) (hr : IsPrime r) (hs : IsPrime s)
    (ho : 3≤r) (hl : r<s) (hx : r≤x) :
    ∃ d, 0<d ∧ Q r x ^ 2 * a d ≤ a (r*(s*x)-1) ∧ a (s*x)^2 ≤ a (2*(r*(s*x)))*a d := by
  obtain ⟨i,m,d,hi,hi',hm,hd,h₀,h₁,h₂⟩ := interp_odd_place hr hs ho hl hx
  refine ⟨d,by omega,?_,h.end_square hm hd h₁ h₂⟩
  have hh := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hi'
    (by omega : 0<x)) (by omega : 0<r)
  rw [Nat.mul_assoc r i] at hh
  have hv : r^2*(i*x)<r*(s*x) := by rw [Nat.pow_two,Nat.mul_assoc];exact hh
  have hu := h.tri_repeat (by omega : 0<r) (odd_prime_not_even hr ho)
    (by omega : 1<x) hi (m:=2) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₀)) (Nat.le_trans hu (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.interp_odd_place
#print axioms A211384Rounding.Prior.interp_odd
