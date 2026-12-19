import A211384Track22JointBands

/-!
# Every semiprime step doubles at most under weak prior inequalities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem joint_double (hx : 0<x) : 2*a x≤a (2*x) := by
  have hh := gap (Nat.le_of_lt (lt_index (by decide : 1<2) hx))
  have hi := lt_index (by decide : 1<2) hx
  have := Nat.le_of_dvd (by omega : 0<a (2*x)-a x)
    (Nat.dvd_sub (divides (Nat.dvd_mul_left ..)) (Nat.dvd_refl _))
  omega

theorem joint_two_prime (hp : IsPrime p) : modulus (2*p)≤2*a (2*p-1) := by
  have hl := hp.large
  by_cases he : p=2
  · subst p
    decide +kernel
  have hh := semi_mod twoPrime hp
  rw [show a 2=3 by decide] at hh
  have := prime_ratio hp (by omega)
  have := joint_double (by omega : 0<p-1)
  have := term_mono (by omega : 2*(p-1)≤2*p-1)
  omega

theorem Prior.joint_semi (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hn : p*q<n) :
    a (p*q)≤2*a (p*q-1) := by
  have hh := Nat.mul_le_mul hp.large hq.large
  apply Nat.le_of_not_lt
  intro he
  have hm := reset_large (by omega) he
  have hv : modulus (p*q)≤2*a (p*q-1) := by
    by_cases h₁ : p=2
    · subst p
      exact joint_two_prime hq
    by_cases h₂ : q=2
    · subst q
      rw [Nat.mul_comm]
      exact joint_two_prime hp
    have hp' := hp.large
    have hq' := hq.large
    have ho := offset_not_even (odd_prime_not_even hp (by omega))
      (odd_prime_not_even hq (by omega))
    have ha : p*q=2*(p*q/2)+1 := by omega
    have hs := offset_semi h hp hq ha (by omega)
    rw [←ha] at hs
    have := joint_double (by omega : 0<p*q/2)
    rw [show p*q-1=2*(p*q/2) by omega]
    omega
  omega

theorem Peak.joint_prime_class (h : Peak p q (r*x)) (hr : 1<r)
    (ho : p≠2 ∨ ¬2∣r) (hx : IsPrime x) (hz : 3≤r*x)
    (hs : share p q (r*x) (a (r*x-1)+2))
    (hf : (test p q (r*x)).fits (proposal a (r*x) 1 (r*x)))
    (hd : 0<d) (ho' : p≠2 ∨ ¬2∣d) : q*x≠d*(r*x-1)+1 := by
  intro he
  have hl := hx.large
  have hv := h.joint_fall hr ho (by omega) hz hs hf hd ho' (by omega)
  have hq := h.pair.right.large
  have hp := h.pair.left.large
  have hi := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (lt_index hr (by omega : 0<x))
    (by omega : 0<q)) (lt_index hp (Nat.mul_pos (by omega : 0<q) (by omega : 0<r*x)))
  rw [←Nat.mul_assoc p] at hi
  have hh := h.before.joint_semi h.pair.right hx hi
  rw [show q*x-1=d*(r*x-1) by omega] at hh
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_double
#print axioms A211384Rounding.joint_two_prime
#print axioms A211384Rounding.Prior.joint_semi
#print axioms A211384Rounding.Peak.joint_prime_class
