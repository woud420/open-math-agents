import A211384Track22FiniteGreedyOriginWideCharge

/-!
# An unconditional prime count for any family with a small residual
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_wide_count {X Y C U : Nat} (hx : Y^3<36*X) (hy : 36≤Y)
    (hc : X^j*U<C*Y^(j+d)) (he : C*36^d≤U) :
    2*j<d := by
  by_contra! hl
  have h₁ := Nat.pow_le_pow_left hx.le j
  rw [←Nat.pow_mul,Nat.mul_pow] at h₁
  have h₂ : C*36^j≤U*Y^(2*j-d) := by
    apply le_trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (by decide : 0<36) (show j≤d+(2*j-d) by omega)))
    rw [Nat.pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul he (Nat.pow_le_pow_left hy _)
  apply Nat.not_le_of_gt hc
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=36) (n:=j) (by decide))
  calc
    _ = C*36^j*Y^(j+d) := by ac_rfl
    _ ≤ U*Y^(2*j-d)*Y^(j+d) := Nat.mul_le_mul_right _ h₂
    _ = Y^(3*j)*U := by
      rw [Nat.mul_assoc,←Nat.pow_add,show 2*j-d+(j+d)=3*j by omega,Nat.mul_comm]
    _ ≤ 36^j*X^j*U := Nat.mul_le_mul_right _ h₁
    _ = _ := by ac_rfl

theorem Peak.origin_wide_count (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hi : 0< i) (hw : 8*i≤z-1) (hp : 32*i^2≤p)
    (j : Nat) (S : Finset Nat) (ht : S⊆z.primeFactors)
    (f : Nat → Nat) (hu : ∀ r∈S,0<f r ∧ originShortTerm p z r≤a (f r*(z-1)))
    (he : (∏ r∈S,f r)*2^j*(p+3*i)≤p*p)
    (hc : originWideRemainder p z S*36^S.card≤∏ r∈S,a (z/r)) :
    2*(i*j)<S.card := by
  have ha := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  exact A211384Rounding.origin_wide_count ha (by have := step_base_size (by omega : 26≤z);omega)
    (h.origin_wide_paid hz hi hw hp j S ht f hu he) hc

end A211384Rounding
#print axioms A211384Rounding.origin_wide_count
#print axioms A211384Rounding.Peak.origin_wide_count
