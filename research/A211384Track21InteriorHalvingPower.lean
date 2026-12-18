import A211384Track21InteriorHalving

/-!
# Iterating the halving estimate

Up to 2+2^d the quotient is at most the (d+3)-rd power of the doubling
quotient, as long as the index is also at most (r+5)/2. One final step
then bounds the quotient at r itself.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


private theorem flat_step_bound (he : ¬Decrease n) (ht : 1<t) (hn : r*r*t<n)
    (hr : 21≤r) (ho : ¬2∣r)
    (hf : ∀ i : ℕ, 0< i → i≤r → mult r (i*t)=mult r t)
    (hi : 0< i) (hu : 2*i≤r+5) (hd : i≤2+2^d) :
    mult i t ≤ mult 2 t ^ (d+3) := by
  induction d generalizing i with
  | zero =>
    have hx : mult i t ≤ mult 3 t := by
      apply Nat.le_of_mul_le_mul_right _ (pos t (by omega))
      rw [←mult_eq,←mult_eq]
      exact increasing.monotone (Nat.mul_le_mul_right _ (by norm_num at hd;omega))
    exact hx.trans (flat_three_from_half he ht hn hr ho hf)
  | succ d ih =>
    let j := (i+1)/2
    have hj : 0<j := by unfold j;omega
    have h₁ : 3*j≤r := by unfold j;omega
    have h₂ := flat_half he ht hn hr ho hf hj (show 0<j+1 by omega) (by omega)
      (by rw [mul_add,mul_add,mul_comm j r];omega)
    have h₃ : mult i t ≤ mult (2*j) t := by
      apply Nat.le_of_mul_le_mul_right _ (pos t (by omega))
      rw [←mult_eq,←mult_eq]
      exact increasing.monotone (Nat.mul_le_mul_right _ (by unfold j;omega))
    rw [pow_succ] at hd
    have h₄ := ih (show 0< j+1 by omega) (by omega) (by unfold j;omega)
    rw [show d.succ+3=d+3+1 by omega,pow_succ]
    exact h₃.trans (h₂.trans (Nat.mul_le_mul_right _ h₄))

theorem flat_half_power (he : ¬Decrease n) (ht : 1<t) (hn : r*r*t<n)
    (hr : 21≤r) (ho : ¬2∣r)
    (hf : ∀ i : ℕ, 0< i → i≤r → mult r (i*t)=mult r t)
    (hd : r<2^(d+1)) :
    mult r t ≤ mult 2 t ^ (d+4) := by
  obtain ⟨i,hi⟩ : ∃ i, r+1=2*i := by exact ⟨(r+1)/2,by omega⟩
  have h₀ := flat_half he ht hn hr ho hf (show 0< i by omega)
    (show 0< i+2 by omega) (by omega) (by rw [mul_add,mul_add,mul_comm i r];omega)
  have h₁ : mult r t≤ mult (2*i) t := by
    apply Nat.le_of_mul_le_mul_right _ (pos t (by omega))
    rw [←mult_eq,←mult_eq]
    exact increasing.monotone (Nat.mul_le_mul_right _ (by omega))
  rw [pow_succ] at hd
  have h₂ := flat_step_bound (d:=d) he ht hn hr ho hf (show 0< i+2 by omega)
    (by omega) (by omega)
  rw [show d+4=d+3+1 by omega,pow_succ]
  exact h₁.trans (h₀.trans (Nat.mul_le_mul_right _ h₂))

end A211384Track20
#print axioms A211384Track20.flat_half_power
