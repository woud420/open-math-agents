import A211384Track22FiniteJointLossPeelCover

/-!
# At odd bases with at most eight distinct primes, a square jump forces a small binary pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_peel_square {P Q Z A B W T X Y U : Nat} (hX : 0<X) (hA : 0<A)
    (hB : 0<B) (hh : Z*X≤A*B*W)
    (ht : 36*W*T^2≤A*B*(Y^2*X))
    (hp : P*A=U) (hq : Q*B=T) (hu : U≤Y) :
    Z*(6*(P*Q))^2≤(Y^2)^2 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hX (Nat.pow_pos (n:=2) (Nat.mul_pos hA hB)))
  have h₀ := Nat.mul_le_mul_right (36*T^2) hh
  have h₁ := Nat.mul_le_mul_left (A*B) ht
  have h₂ := le_trans h₀ (le_trans (le_of_eq (by ring)) h₁)
  have h₃ := Nat.mul_le_mul h₂ (Nat.pow_le_pow_left (hp.le.trans hu) 2)
  rw [←hq] at h₃
  calc
    _ = Z*X*(36*(Q*B)^2)*(P*A)^2 := by ring
    _ ≤ _ := h₃
    _ = _ := by ring

theorem Prior.joint_peel_square (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (ho : ¬2∣15*x) (hm : a (15*x)=modulus (15*x)) (hc : (15*x).primeFactors.card≤8) :
    a (15*x)*(6*(Q 2 (5*x)*Q 2 (3*x)))^2≤(a (15*x-1)^2)^2 := by
  have h₁ := joint_peel_cover (by omega) ho hm
  have h₂ := h.joint_peel_bound hn hx (joint_peel_floor x) (joint_peel_card (by omega) hc)
  exact A211384Rounding.joint_peel_square (positive (by omega)) (positive (by omega))
    (positive (by omega)) h₁ h₂ (quot ..) (by rw [quot,show 2*(3*x)=6*x by omega])
    (term_mono (by omega))

theorem Prior.joint_peel_small (h : Prior n) (hn : 15*x≤n) (hx : 100≤x)
    (ho : ¬2∣15*x) (hm : a (15*x)=modulus (15*x)) (hc : (15*x).primeFactors.card≤8)
    (hh : a (15*x-1)^2<a (15*x)) :
    6*(Q 2 (5*x)*Q 2 (3*x))<a (15*x-1) := by
  by_contra! he
  apply Nat.not_lt_of_ge (h.joint_peel_square hn hx ho hm hc)
  rw [Nat.pow_two (a (15*x-1)^2)]
  exact Nat.mul_lt_mul_of_lt_of_le hh (Nat.pow_le_pow_left he _)
    (Nat.pow_pos (lt_of_lt_of_le (positive (by omega)) he))

end A211384Rounding
#print axioms A211384Rounding.joint_peel_square
#print axioms A211384Rounding.Prior.joint_peel_square
#print axioms A211384Rounding.Prior.joint_peel_small
