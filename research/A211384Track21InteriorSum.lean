import A211384Track21InteriorRound

/-!
# A bounded quotient cannot cover all the odd multiples across a doubling
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


theorem cross_odd (he : ¬Decrease n) (g : ExactWidth n l V d)
    (hi : 2*l< i) (ho : ¬2∣i) (ht : (l+1)*(i*d)< n)
    (hf : mult (l+1) (i*d)≤V+1) :
    V*(a ((i+2)*d)-a (i*d))< a (i*d) := by
  have hl := g.height
  have hd := g.width
  have h₀ : l*(i+2)<(l+1)*i := by rw [mul_add,add_mul,one_mul,mul_two];omega
  have hx := Nat.mul_lt_mul_of_pos_right h₀ (show 0< d by omega)
  rw [mul_assoc l,mul_assoc (l+1)] at hx
  have h₁ := mono_product he (by omega : 0< l) hd (show 0< i+2 by omega) (.inr (by omega))
    (by rw [mul_assoc];exact hx.trans ht)
  rw [g.low] at h₁
  have h₂ := increasing hx
  rw [mult_eq l,mult_eq (l+1)] at h₂
  have h₃ := (Nat.mul_le_mul_right _ h₁).trans_lt (h₂.trans_le (Nat.mul_le_mul_right _ hf))
  rw [Nat.mul_sub]
  rw [add_mul V,one_mul] at h₃
  have hx' := pos _ (Nat.mul_pos (show 0< i by omega) (show 0< d by omega))
  omega

theorem cross_sum (he : ¬Decrease n) (g : ExactWidth n l V d)
    (ht : (l+1)*((4*l+1)*d)< n)
    (hf : ∀ x, 1< x → x≤(4*l+1)*d → mult (l+1) x≤V+1)
    (hj : j≤ l+1) :
    V*(a ((2*l+1+2*j)*d)-a ((2*l+1)*d)) ≤ j*a ((4*l+1)*d) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let i := 2*l+1+2*j
    have hl := g.height
    have hd := g.width
    have hi : 2*l< i := by unfold i;omega
    have ho : ¬2∣i := by unfold i;omega
    have hx := Nat.mul_le_mul_right d (show i≤4*l+1 by unfold i;omega)
    have hx' : 1< i*d := by
      have := Nat.le_mul_of_pos_left d (show 0< i by omega)
      omega
    have h₀ := cross_odd he g hi ho ((Nat.mul_le_mul_left _ hx).trans_lt ht) (hf _ hx' hx)
    have h₁ := h₀.trans_le (increasing.monotone hx)
    have h₂ := ih (by omega)
    change V*(a (i*d)-a ((2*l+1)*d))≤_ at h₂
    rw [show 2*l+1+2*(j+1)=i+2 by unfold i;omega,Nat.succ_mul j,Nat.mul_sub]
    rw [Nat.mul_sub] at h₁ h₂
    omega

theorem cross_excluded (he : ¬Decrease n) (g : ExactWidth n l V d)
    (ht : (l+1)*((4*l+1)*d)< n)
    (hf : ∀ x, 1< x → x≤(4*l+1)*d → mult (l+1) x≤V+1)
    (hv : 2*(l+1)≤V) : False := by
  have hl := g.height
  have hd := g.width
  have h₀ := cross_sum he g ht hf (le_refl (l+1))
  rw [show 2*l+1+2*(l+1)=4*l+3 by omega] at h₀
  have h₁ := A211384Prong.double_le (Nat.mul_pos (show 0<2*l+1 by omega) (show 0< d by omega))
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_right (show 2*(2*l+1)<4*l+3 by omega)
    (show 0< d by omega))
  rw [mul_assoc] at h₂
  have h₃ := increasing (Nat.mul_lt_mul_of_pos_right (show 4*l+1<4*l+3 by omega)
    (show 0< d by omega))
  have h₄ := Nat.mul_le_mul_right (a ((4*l+3)*d)-a ((2*l+1)*d)) hv
  rw [mul_comm 2,mul_assoc] at h₄
  exact (Nat.mul_lt_mul_of_pos_left (by omega :
    a ((4*l+1)*d)<2*(a ((4*l+3)*d)-a ((2*l+1)*d))) (Nat.succ_pos l)).not_ge (h₄.trans h₀)

end A211384Track20
#print axioms A211384Track20.cross_odd
#print axioms A211384Track20.cross_sum
#print axioms A211384Track20.cross_excluded
