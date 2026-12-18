import A211384Track21InteriorSquare

/-!
# The remaining upper factor forces a decrease at a doubling

Write k = l+1. At a reduced base d with gap kd, the term at
(k²−1)d is squeezed between the preceding multiple of a(ld) and
the term at k²d. Its exact value forces a decrease at a dyadic pair.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


private theorem interior_factor (x y : ℕ) (hd : 0< d) :
    mult (x*y) d = mult x (y*d)*mult y d := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ hd)
  rw [←mult_eq,mul_assoc,mul_assoc,←mult_eq,←mult_eq]

theorem interior_before_square (f : ExactWidth n l V ((l+1)*d)) (g : ExactWidth n l V d) :
    mult (l+2) (l*d) = V+2 ∧ mult (l*(l+2)) d=V*(V+2) := by
  have hl := g.height
  have hd : 0< d := by have := g.width;omega
  have h₁ := mult_increasing (Nat.mul_pos (show 0< l by omega) hd)
    (show l+1< l+2 by omega)
  have h₂ := factor_identity l (l+1) hd
  rw [g.low,g.high,g.across,mul_comm (V+1)] at h₂
  have hv := (show 0< l by omega).trans_le ((mult_lower hd l).trans_eq g.low)
  have h₃ := Nat.eq_of_mul_eq_mul_left hv h₂
  have h₄ := mult_increasing hd (show l*(l+2)<(l+1)*(l+1) by nlinarith)
  dsimp only at h₁ h₄
  rw [mul_comm l,interior_factor _ _ hd,g.low,interior_factor _ _ hd,f.high,g.high] at h₄
  have h₅ := Nat.le_of_mul_le_mul_right (show mult (l+2) (l*d)*V≤(V+2)*V by nlinarith) hv
  have h₆ : mult (l+2) (l*d)=V+2 := by omega
  rw [mul_comm l (l+2),interior_factor _ _ hd,g.low,h₆,mul_comm (V+2)]
  exact ⟨rfl,rfl⟩

theorem forced_binary_drop (he : ¬Decrease n) (hd : 2≤d)
    (hx : ¬2∣x) (hy : 0< y) (ht : 2*x*y*d< n)
    (hf : mult (2*x*y) d< mult (2*x) d*mult y d) :
    mult 2 (y*d)< mult 2 d := by
  have hx₀ : 0< x := by omega
  have hd₀ : 0< d := by omega
  have h₀ := mono_product he hx₀ (show 1<2*d by omega) hy (.inl hx)
    (by convert ht using 1;ring)
  rw [mul_left_comm y] at h₀
  rw [mul_comm 2 x,interior_factor _ _ hd₀,interior_factor _ _ hd₀,
    interior_factor _ _ (Nat.mul_pos hy hd₀)] at hf
  by_contra! hh
  exact hf.not_ge (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₀ hh))

theorem dyadic_drop (he : ¬Decrease n) (hd : 2≤d)
    (hy : 0< y) (ht : 2*y*d< n) (hf : mult 2 (y*d)< mult 2 d) :
    ∃ j : ℕ, 2^(j+1)∣y ∧ mult 2 (2*(2^j*d))< mult 2 (2^j*d) := by
  obtain ⟨w,u,hu,hw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hy.ne' 2 Nat.prime_two.ne_one
  have h₀ := Nat.pos_of_mul_pos_left (by rwa [←hw] : 0<2^w*u)
  have h₁ := mono_product he (by decide : 0<2)
    (hd.trans (Nat.le_mul_of_pos_left d (by positivity : 0<2^w))) h₀ (.inr hu)
    (by rw [hw] at ht;convert ht using 1;ring)
  rw [mul_left_comm u,←mul_assoc (2^w),←hw] at h₁
  by_contra! hh
  have h₂ (i : ℕ) (hi : i≤w) : mult 2 d ≤ mult 2 (2^i*d) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact (ih (by omega)).trans (hh i (by rw [hw];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hi) _))
  exact hf.not_ge ((h₂ w le_rfl).trans h₁)

end A211384Track20
#print axioms A211384Track20.interior_before_square
#print axioms A211384Track20.forced_binary_drop
#print axioms A211384Track20.dyadic_drop
