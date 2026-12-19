import A211384Track22FourBoundOneSmall

/-!
# Squaring a doubling quotient at a low center with a low third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def halfQ (x : Nat) := Q 2 ((x+1)/2)

theorem Prior.single_half_square (h : Prior n) (hx : 10≤x) (hz : 6*x+7≤z)
    (hn : 2*z<n) (hh : Q 2 ((z-1)/3)≤b) (hc : Q 2 z≤b) :
    halfQ x^2≤b^2*halfQ z := by
  let d := (x+1)/2
  let u := (z-1)/3
  let v := (z+1)/2
  have hd : x≤2*d ∧ 2*d≤x+1 := by unfold d;omega
  have hu : 3*u+1≤z ∧ z≤3*u+3 := by unfold u;omega
  have hv : z≤2*v ∧ 2*v≤z+1 := by unfold v;omega
  obtain ⟨i,hi,ho,hl,ht⟩ := two_odd_above (by omega : 0<d) (by omega : 4*d≤u)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at ht
  let j := 2*i+1
  have hj : j*d=2*(i*d)+d := by unfold j;rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  have ha := h.scale twoPrime (by omega : 1<d) hi (.inr ho) (by omega)
  have hb := h.scale twoPrime (by omega : 1<d) (by unfold j;omega : 0<j)
    (.inr (by unfold j;omega)) (by omega)
  have hr := Nat.mul_le_mul_right (a u) hh
  have hs := Nat.mul_le_mul_right (a z) hc
  rw [quot] at hr hs
  have h₁ := Nat.le_trans (term_mono (by omega : v≤2*u)) (Nat.le_trans hr
    (Nat.mul_le_mul_left _ (term_mono hl)))
  have h₂ := Nat.mul_le_mul ha h₁
  rw [Nat.mul_left_comm (Q 2 (i*d)),quot] at h₂
  have h₃ := Nat.mul_le_mul hb (Nat.le_trans h₂
    (Nat.mul_le_mul_left _ (term_mono (by omega : 2*(i*d)≤j*d))))
  rw [Nat.mul_left_comm (Q 2 (j*d)),quot,←Nat.mul_assoc,←Nat.pow_two] at h₃
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<v))
  unfold halfQ
  rw [Nat.mul_assoc,quot]
  apply Nat.le_trans h₃
  rw [Nat.pow_two b,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (term_mono (by omega : 2*(j*d)≤2*z))
    (Nat.le_trans hs (Nat.mul_le_mul_left _ (term_mono hv.1))))

end A211384Rounding
#print axioms A211384Rounding.Prior.single_half_square
