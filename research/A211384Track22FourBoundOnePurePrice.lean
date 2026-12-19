import A211384Track22FourBoundOnePure

/-!
# Pricing a deletion by powers of the adjacent half quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem pure_exponent (hp : IsPrime p) (hh : 17≤p) :
    ∃ m, 2^(m+1)<p ∧ p≤4*3^m := by
  have hl := Nat.log2_self_le (by omega : p≠0)
  have hu := Nat.lt_log2_self (n:=p)
  cases he : p.log2 with
  | zero => rw [he] at hu;omega
  | succ m =>
    rw [he] at hl hu
    refine ⟨m,?_,?_⟩
    · have h₂ := Nat.pow_dvd_pow 2 (by omega : 1≤m+1)
      rw [Nat.pow_one] at h₂
      have h₃ := odd_prime_not_even hp (by omega)
      omega
    rw [Nat.pow_succ',Nat.pow_succ'] at hu
    have := Nat.pow_le_pow_left (by decide : 2≤3) m
    omega

theorem SinglePure.price (f : SinglePure n b p A t) (hd : Removed p A d)
    (ht : t≤d) (hu : p≤4*3^m) (hs : halfQ (p*d)^2≤b^2*halfQ y) :
    halfQ (p*d)^(m+1)*Q p d ≤ b^(3*(m+1)+1)*halfQ y^(m+1) := by
  have h₀ := f.lo
  have h₁ := f.large
  obtain ⟨h₂,h₃,hn⟩ := f.part_pair hd.dvd (by omega)
  have h₄ := Nat.mul_le_mul_right d h₀
  have h₅ := f.before.single_cube (by omega : 10000≤d) (by omega) hn h₂ h₃
    (Nat.mul_le_mul_right _ hu)
  rw [←quot p] at h₅
  have h₆ : Q p d ≤ b^(m+2)*halfQ (p*d)^(m+1) :=
    Nat.le_of_mul_le_mul_right h₅ (positive (by omega))
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₆)
  rw [Nat.mul_left_comm,←Nat.pow_two,←Nat.pow_mul,Nat.mul_comm (m+1),Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs (m+1)))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.le_of_eq (by rw [show m+2+2*(m+1)=3*(m+1)+1 by omega])

theorem SinglePure.finish (f : SinglePure n b p A t) (ht : t≤A) (hl : 2^(m+1)<p) :
    halfQ A^(m+1)≤b*Q p A := by
  have h₀ := f.bound
  have h₁ := f.large
  have h₂ := Nat.mul_le_mul_right A (show 2^(m+1)+1≤p from hl)
  rw [Nat.add_mul,Nat.one_mul] at h₂
  have hh := f.before.single_put (by omega : 10000≤A)
    (by rw [Nat.mul_add,Nat.mul_one];omega : 2^(m+1)*(A+1)≤p*A) f.low.2.1 f.low.2.2
  apply Nat.le_of_mul_le_mul_right _ (positive f.pos)
  rwa [Nat.mul_assoc,quot]

end A211384Rounding
#print axioms A211384Rounding.pure_exponent
#print axioms A211384Rounding.SinglePure.price
#print axioms A211384Rounding.SinglePure.finish
