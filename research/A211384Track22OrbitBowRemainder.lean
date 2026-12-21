import A211384Track22OrbitBowResidue

/-!
# After removing all full products the difference of the quotients is a least positive inverse
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_remainder {X P L U : Nat} (hx : 1 < X) (hy : X < P)
    (hs : L*X=U*P+1) :
    ∃ h m, 0 < m ∧ m < X ∧ 0 < h ∧ h ≤ P-X ∧
      h*X=m*(P-X)+1 ∧ U=U/X*X+m ∧ L-U=U/X*(P-X)+h ∧
      (h=1 ↔ P-X ∣ X-1) := by
  obtain ⟨z,m,h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := orbit_bow_minimal hx hy hs
  have hh := Nat.mul_le_mul_left m (Nat.le_of_lt hy)
  have hz := Nat.lt_of_mul_lt_mul_right (by omega : m*X<z*X)
  have he : (z-m)*X=m*(P-X)+1 := by rw [Nat.sub_mul,Nat.mul_sub];omega
  have hg : z-m ≤ P-X := by
    have hr := Nat.mul_le_mul_right (P-X) h₂
    rw [Nat.succ_mul,Nat.mul_comm X] at hr
    exact Nat.le_of_mul_le_mul_right (by omega : (z-m)*X ≤ (P-X)*X) (by omega)
  refine ⟨z-m,m,h₁,h₂,by omega,hg,he,h₆,?_,?_⟩
  · have := Nat.mul_le_mul_left (U/X) (Nat.le_of_lt hy)
    rw [Nat.mul_sub]
    omega
  constructor
  · intro hv
    rw [hv,Nat.one_mul] at he
    exact ⟨m,by rw [Nat.mul_comm];omega⟩
  intro hv
  have h₈ := Nat.dvd_mul_left_of_dvd hv (z-m)
  rw [Nat.mul_sub,Nat.mul_one,he] at h₈
  have h₉ : P-X ∣ z-m-1 := by
    have ha := Nat.dvd_sub (Nat.dvd_mul_left (P-X) m) h₈
    rwa [show m*(P-X)-(m*(P-X)+1-(z-m))=z-m-1 by
      have ht := Nat.le_mul_of_pos_right (z-m) (by omega : 0 < X)
      omega] at ha
  by_cases ht : 0 < z-m-1
  · have := Nat.le_of_dvd ht h₉
    omega
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_remainder
