import A211384Track22FinitePowerProductJoint

/-!
# A direct smaller counterexample with no condition on q

If z is composite and the rise on [L,R] is at most the
jump at z, a nonpositive determinant gives a unit step
at z. The same holds if q times the positive discrepancy
is bounded by the predecessor. No minimality assumption.
-/

namespace A211384Rounding.PowerLoss

variable {p z c L R U V J D q w v b e : ℕ}

theorem smaller_at (hz : 26 ≤ z) (hn : ¬z.Prime)
    (hp : 1 < p) (hh : a z = a (z-1)+1) : Earlier (p*z) := by
  refine ⟨z,lt_index hp (by omega),by omega,hn,by omega,by omega,?_⟩
  rwa [←a_eq,←a_eq]

theorem two_rows_descent (hp : 1 < p) (hz : 26 ≤ z) (hn : ¬z.Prime)
    (hL : c*L=p*(z-1)) (hR : c*R=p*z-1) (hl : z < L)
    (hu : a (p*z)=a (p*z-1)+1) (hj : a z=a (z-1)+J)
    (hd : a R=a L+D) (hg : D ≤ J)
    (ht : Q p (z-1)*Q c R ≤ Q c L*Q p z ∨
          Q p z*(Q p z*J-(Q c R*D+1)) ≤ a (z-1) ∨
          Q p z*J ≤ a (z-1) ∧ (Q p z ≤ Q p (z-1) ∨ Q c R ≤ Q c L)) :
    Earlier (p*z) := by
  by_cases hh : 1 < J
  · have t := two_rows hp (by omega) hL hR hl hu hj hd hh
    rcases ht with h|h|⟨h₁,h₂⟩
    · exact False.elim ((t.det hg).1.not_ge h)
    · exact False.elim ((t.quadratic hg).not_ge h)
    · have := t.slender hg h₁
      omega
  have := strict_index (show z-1<z by omega)
  exact smaller_at hz hn hp (by omega)

theorem odd_rows_descent (hp : 3 ≤ p) (hz : 26 ≤ z) (hn : ¬z.Prime)
    (ho : ¬2 ∣ p) (ho' : ¬2 ∣ z)
    (hu : a (p*z)=a (p*z-1)+1)
    (hL : L=p*((z-1)/2)) (hR : R=(p*z-1)/2)
    (hg : a R-a L ≤ a z-a (z-1))
    (ht : Q p (z-1)*Q 2 R ≤ Q 2 L*Q p z ∨
      Q p z*(Q p z*(a z-a (z-1))-(Q 2 R*(a R-a L)+1)) ≤ a (z-1) ∨
      Q p z*(a z-a (z-1)) ≤ a (z-1) ∧ (Q p z ≤ Q p (z-1) ∨ Q 2 R ≤ Q 2 L)) :
    Earlier (p*z) := by
  have h₁ : 2*L = p*(z-1) := by
    rw [hL,Nat.mul_left_comm,show 2*((z-1)/2)=z-1 by omega]
  have h₂ : ¬2 ∣ p*z := fun hdv => (Nat.prime_two.dvd_mul.mp hdv).elim ho ho'
  have h₃ : 2*R=p*z-1 := by omega
  have h₄ : z < L := by
    have := Nat.mul_le_mul_right (z-1) hp
    omega
  have h₅ := Nat.mul_sub_one p z
  have h₆ := Nat.le_mul_of_pos_left z (show 0 < p by omega)
  have h₇ := term_mono (show L ≤ R by omega)
  exact two_rows_descent (by omega) hz hn h₁ h₃ h₄ hu
    (Nat.add_sub_of_le (term_mono (Nat.sub_le z 1))).symm
    (Nat.add_sub_of_le h₇).symm hg ht

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.odd_rows_descent
