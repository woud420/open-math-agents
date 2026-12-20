import A211384Track22FiniteGreedyOriginSquareSource

/-!
# A direct recurrence on the square of a greedy term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {f : Nat → Nat}

theorem origin_squared_base (hp : 1<p) (hz : 0<z) (hi : i∣z) (c : Nat) :
    a i^2∣originAxis p z c := by
  have h₁ := Nat.mul_le_mul hp hp
  rw [originAxis,Nat.pow_two]
  exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul (divides hi)
    (Nat.dvd_trans (divides hi) (in_modulus (by omega) hz))) _

theorem origin_squared_step (hp : 0<p) (hi : 0< i) (hh : originLinear p z c i∣v)
    (hd : modulus (p*i)^2∣u^2*originAxis p z c) :
    a (p*i)^2∣(v*u)^2*originAxis p z c := by
  have hv := Nat.mul_pos hp hi
  rw [←multiplier_eq hv,Nat.mul_pow,Nat.mul_pow v]
  apply corner_strip_discount (Nat.pow_pos (mul_pos_of_step hv))
    (Nat.pow_pos (modulus_pos _)) hd
  rw [←Nat.mul_pow,multiplier_eq hv]
  exact Nat.dvd_trans (origin_square_dvd (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))
    (pow_dvd_pow_of_dvd hh 2)

theorem origin_squared_chain (hp : IsPrime p) (hz : 0<z) (hi : CornerIndex z i) (hn : i<2^n)
    (hh : ∀ j,CornerIndex z j → originLinear p z c j∣b*f j) :
    a (p*i)^2∣(b^n*originThrough z f i)^2*originAxis p z c := by
  induction n generalizing i with
  | zero =>
    have := hi.1
    rw [Nat.pow_zero] at hn
    omega
  | succ n ih =>
    rw [show b^(n+1)=b*b^n from Nat.pow_succ',origin_through_add hi,
      show b*b^n*(f i*originThrough z f (i-1))=b*f i*(b^n*originThrough z f (i-1)) by ring]
    apply origin_squared_step (Nat.zero_lt_of_lt hp.large) hi.1 (hh i hi)
    apply origin_mod_pow hp hi.1 (Nat.dvd_mul_left_of_dvd (origin_squared_base
      hp.large hz hi.2.2 _) _)
    intro j hj hl hu
    obtain ⟨r,y,hr,hy,he⟩ := prime_deletion hl hu
    have h₁ := Nat.mul_le_mul_right y hr.large
    have h₂ := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<r*y)) he
    rw [Nat.pow_succ'] at hn
    have hj' : CornerIndex z j := ⟨hj,lt_trans hl hi.2.1,Nat.dvd_trans hu hi.2.2⟩
    exact Nat.dvd_trans (ih hj' (by omega)) (Nat.mul_dvd_mul_right (pow_dvd_pow_of_dvd
      (Nat.mul_dvd_mul_left _ (origin_through_dvd z f (by omega))) _) _)

end A211384Rounding
#print axioms A211384Rounding.origin_squared_base
#print axioms A211384Rounding.origin_squared_step
#print axioms A211384Rounding.origin_squared_chain
