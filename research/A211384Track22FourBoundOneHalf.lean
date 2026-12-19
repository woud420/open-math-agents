import A211384Track22FourBoundOneLeast
import A211384Track22OffsetLFiveSquare

/-!
# Nonintegral transfers across one low doubling interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem Prior.single_half (h : Prior n) (hx : 10000≤x) (hy : x≤y)
    (ht : 2*y+100≤t) (hn : 2*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hh : Q 2 t≤b)
    (hs : y≤6*5^(k+1)*x) :
    a y≤b^(2*(k+1)+2)*Q 2 ((t+1)/2)^(k+2)*a x := by
  obtain ⟨u,hu,hu',ha⟩ := h.off_five_three (by omega) ht hn hh
  have h₁ : u≤5^(k+1)*(2*x) := by
    rw [Nat.mul_assoc] at hs
    rw [Nat.mul_left_comm (5^(k+1)) 2]
    omega
  have h₂ := h.off_five_steps (by omega : 1<2*x) hu (by omega) hn hf hh (by omega) h₁
  have h₃ := Nat.mul_le_mul_right (a x) hc
  rw [quot] at h₃
  apply Nat.le_trans ha
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans h₂ (Nat.mul_le_mul_left _ h₃)))
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.pow_add b,Nat.pow_two b,Nat.pow_succ (Q 2 _) (k+1)]
  exact Nat.le_of_eq (by ac_rfl)

theorem Prior.single_put (h : Prior n) (hx : 10000≤x) (hy : 2^m*(x+1)≤y)
    (hn : 2*y<n) (hh : Q 2 y≤b) :
    Q 2 ((x+1)/2)^m*a x≤b*a y := by
  have hi := Nat.mul_le_mul_left (2^m) (by omega : 4*((x+1)/2)≤2*(x+1))
  rw [Nat.mul_left_comm _ 2] at hi
  have he := h.repeat_odd (by omega : 1<(x+1)/2) (by decide : 0<3) (by decide)
    (m:=m) (v:=2*y) (by change 2^m*(4*((x+1)/2))≤_;omega) hn
  have hg := Nat.mul_le_mul_right (a y) hh
  rw [quot] at hg
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega :
    x≤3*((x+1)/2)))) (Nat.le_trans he hg)

end A211384Rounding
#print axioms A211384Rounding.Prior.single_half
#print axioms A211384Rounding.Prior.single_put
