import A211384Track22FixTriple
import A211384Track22FourMod

/-!
# Compressing a quotient across a low doubling interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fo_compress (h : Prior n) (hd : 1<d) (hm : 0<m)
    (hk : 0<k) (ho : ¬2∣m ∨ ¬2∣k) (hz : z≤k*d) (hs : m*(k*d)≤2*x)
    (ht : x≤j*z) (hn : 2*x<n) (hc : Q 2 x≤b) : Q m d≤b*Q j z := by
  have hh := Nat.mul_le_mul (h.row hm hk hd ho (by omega)) (term_mono hz)
  rw [quot] at hh
  have hi := Nat.mul_le_mul_right (a x) hc
  rw [quot] at hi
  have hx := Nat.le_mul_of_pos_left d hk
  have hy := Nat.le_mul_of_pos_left (k*d) hm
  have hp : 0<z := by
    by_cases he : z=0
    · rw [he,Nat.mul_zero] at ht;omega
    omega
  apply Nat.le_of_mul_le_mul_right _ (positive hp)
  rw [Nat.mul_assoc,quot]
  exact Nat.le_trans hh (Nat.le_trans (term_mono hs)
    (Nat.le_trans hi (Nat.mul_le_mul_left _ (term_mono ht))))

theorem fo_first (hx : 100000≤x) (hy : 3*x≤y) :
    ∃ j z, 0<j ∧ x≤9*z ∧ 1000*z≤124*x ∧ y≤5*(j*z) ∧ 9*(j*z)≤2*y := by
  obtain ⟨j,hj,h₁,h₂⟩ := ceil_mul (by omega : 0<100*x) (by omega : 0<163*y)
  rw [Nat.mul_left_comm j 100] at h₁ h₂
  obtain ⟨z,_,hz,hz'⟩ := ceil_mul (by omega : 0<45*j)
    (by omega : 0<max (5*(j*x)) (9*y))
  rw [Nat.mul_comm z,Nat.mul_assoc] at hz hz'
  have hi := Nat.mul_le_mul_left j hx
  rw [Nat.mul_comm j 100000] at hi
  refine ⟨j,z,hj,?_,?_,by omega,by omega⟩
  · apply Nat.le_of_mul_le_mul_left _ hj
    rw [Nat.mul_left_comm j 9]
    omega
  apply Nat.le_of_mul_le_mul_left _ hj
  rw [Nat.mul_left_comm j 1000,Nat.mul_left_comm j 124]
  omega


theorem fo_first_wide (hx : 100000≤x) (hy : 6*x≤y) :
    ∃ j z, 0<j ∧ x≤9*z ∧ 1000*z≤124*x ∧ 43*y≤200*(j*z) ∧ 9*(j*z)≤2*y := by
  obtain ⟨j,hj,h₁,h₂⟩ := ceil_mul (by omega : 0<100*x) (by omega : 0<174*y)
  rw [Nat.mul_left_comm j 100] at h₁ h₂
  obtain ⟨z,_,hz,hz'⟩ := ceil_mul (by omega : 0<1800*j)
    (by omega : 0<max (200*(j*x)) (387*y))
  rw [Nat.mul_comm z,Nat.mul_assoc] at hz hz'
  have hi := Nat.mul_le_mul_left j hx
  rw [Nat.mul_comm j 100000] at hi
  refine ⟨j,z,hj,?_,?_,by omega,by omega⟩
  · apply Nat.le_of_mul_le_mul_left _ hj
    rw [Nat.mul_left_comm j 9]
    omega
  apply Nat.le_of_mul_le_mul_left _ hj
  rw [Nat.mul_left_comm j 1000,Nat.mul_left_comm j 124]
  omega

theorem Prior.fo_sixteen_wide (h : Prior n) (hx : 100000≤x) (hy : 6*x≤y)
    (hn : 2*y<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hd : 1<d) (hl : 100000*d≤x)
    (hu : y≤5*u) (hu' : 200*u≤43*y) : Q 16 d≤b^2*Q 5 u := by
  obtain ⟨j,z,hj,h₁,h₂,h₃,h₄⟩ := fo_first_wide hx hy
  obtain ⟨k,hk,ho,h₅,h₆⟩ := odd_above (by omega : 0<d) (by omega : 0<z)
  have ha := h.fo_compress hd (by decide : 0<16) hk (.inr ho) h₅ (by omega) h₁ (by omega) hc
  have hb := h.fo_compress (by omega : 1<z) (by decide : 0<9) hj (.inl (by decide))
    (by omega : u≤j*z) h₄ hu hn hf
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

theorem Prior.fo_sixteen (h : Prior n) (hx : 100000≤x) (hy : 3*x≤y)
    (hn : 2*y<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hd : 1<d) (hl : 100000*d≤x) :
    ∃ u, 1<u ∧ 9*u≤2*y ∧ Q 16 d≤b^2*Q 5 u := by
  obtain ⟨j,z,hj,h₁,h₂,h₃,h₄⟩ := fo_first hx hy
  obtain ⟨k,hk,ho,h₅,h₆⟩ := odd_above (by omega : 0<d) (by omega : 0<z)
  have ha := h.fo_compress hd (by decide : 0<16) hk (.inr ho) h₅ (by omega) h₁ (by omega) hc
  have hb := h.fo_compress (by omega : 1<z) (by decide : 0<9) hj (.inl (by decide))
    (Nat.le_refl _) h₄ h₃ hn hf
  refine ⟨j*z,by omega,h₄,?_⟩
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

end A211384Rounding
#print axioms A211384Rounding.Prior.fo_compress
#print axioms A211384Rounding.fo_first
#print axioms A211384Rounding.fo_first_wide
#print axioms A211384Rounding.Prior.fo_sixteen_wide
#print axioms A211384Rounding.Prior.fo_sixteen
