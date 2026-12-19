import A211384Track22FixTriple

/-!
# A doubling square from a low quotient and a bounded two-step rise
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.even_low_third (h : Prior n) (hq : 20≤q) (hn : 12*q<n)
    (hc : Q 2 (2*q)≤b) (hs : a (2*q)≤b*a (2*q-2))
    (hi : 3*i≤2*q) (hl : 2*q-2≤3*i) :
    Q 2 i≤b^2 := by
  have ha := h.product (by decide : 0<2) (by decide : 0<3) (by omega : 1<i)
    (.inr (by decide)) (by omega)
  have hb := Nat.mul_le_mul_right (a (2*q)) hc
  rw [quot] at hb
  have he := Nat.le_trans (term_mono (by omega : 2*(3*i)≤2*(2*q))) (Nat.le_trans hb
    (Nat.mul_le_mul_left _ (Nat.le_trans hs (Nat.mul_le_mul_left _ (term_mono hl)))))
  have hh := Nat.le_trans ha (Nat.mul_le_mul_right _ he)
  rw [←Nat.mul_assoc b b,←Nat.pow_two,Nat.mul_right_comm] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<i))
  rw [quot]
  exact Nat.le_of_mul_le_mul_right hh (positive (by omega : 0<3*i))

theorem Prior.even_low_fifth (h : Prior n) (hq : 20≤q) (hn : 12*q<n)
    (hs : a (2*q)≤b*a (2*q-2)) (hl : 6*(q-1)≤5*j) :
    Q 2 q*a (2*q)≤b*a (5*j) := by
  have ha := h.product (by decide : 0<2) (by decide : 0<3) (by omega : 1<q-1)
    (.inr (by decide)) (by omega)
  have hb := Nat.mul_le_mul hs (term_mono (by omega : 2*q≤3*(q-1)))
  rw [show 2*q-2=2*(q-1) by omega,Nat.mul_assoc] at hb
  have he := Nat.le_trans hb (Nat.mul_le_mul_left _ ha)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [Nat.mul_right_comm,quot,Nat.mul_assoc b]
  exact Nat.le_trans he (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (term_mono (by omega)) (term_mono (by omega))))

theorem Prior.even_low_square (h : Prior n) (hq : 20≤q) (hn : 12*q<n)
    (hc : Q 2 (2*q)≤b) (hs : a (2*q)≤b*a (2*q-2)) :
    Q 2 q^2≤b^4*Q 3 (4*q) := by
  let i := 2*q/3
  let j := 6*q/5
  have hi : 2*q-2≤3*i ∧ 3*i≤2*q := by unfold i;omega
  have hj : 6*(q-1)≤5*j ∧ 5*j≤6*q := by unfold j;omega
  have ha := h.even_low_third hq hn hc hs hi.2 hi.1
  have hb := h.even_low_fifth hq hn hs hj.1
  have he := Nat.mul_le_mul_right (a i) ha
  rw [quot] at he
  have hh := Nat.le_trans (term_mono (by omega : j≤2*i))
    (Nat.le_trans he (Nat.mul_le_mul_left _ (term_mono (by omega : i≤q))))
  have hu : Q 2 q≤b^2*Q 2 j := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
    rw [quot,Nat.mul_comm (b^2),Nat.mul_assoc]
    have hv := Nat.mul_le_mul_left (Q 2 j) hh
    rw [quot] at hv
    exact Nat.le_trans (term_mono (by omega)) hv
  have hv := Nat.mul_le_mul hu hb
  rw [←Nat.mul_assoc,←Nat.pow_two,Nat.mul_mul_mul_comm (b^2),←Nat.pow_succ] at hv
  have hw' := Nat.mul_le_mul_right (a (5*j)) (h.scale twoPrime (by omega : 1<j)
    (by decide : 0<5) (.inr (by decide)) (by omega))
  rw [quot] at hw'
  have hv := Nat.le_trans hv (Nat.mul_le_mul_left _ hw')
  have hw := Nat.mul_le_mul_right (a (2*q)) hc
  rw [quot] at hw
  have hx := Nat.mul_le_mul_left (Q 3 (4*q)) hw
  rw [show 2*(2*q)=4*q by omega,quot] at hx
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<2*q))
  apply Nat.le_trans hv
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (term_mono (by omega : 2*(5*j)≤3*(4*q))) hx))
  apply Nat.le_of_eq
  rw [Nat.pow_succ b 3]
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Prior.even_low_third
#print axioms A211384Rounding.Prior.even_low_fifth
#print axioms A211384Rounding.Prior.even_low_square
