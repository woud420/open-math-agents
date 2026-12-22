import A211384Track22ActualRatioCap

/-!
# A necessary comparison involving only indices through p+1
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem window_exact (he : a (p^2) = a p^2)
    (hu : 1 < t) (ht : t < p) (hv : p+1 < 2*t)
    (hs : (a (t-1)).Coprime (a p))
    (hw : a p-a t ≤ freePart p t) :
    firstMult (a (t-1)*a p) (insideLow p t) <
      roundTo (a t*a p-1) (insideHigh p t) := by
  apply window_fit hu ht hv
  · exact Nat.le_of_dvd (positive (Nat.mul_pos (by omega) (by omega)))
      (hs.mul_dvd_of_dvd_of_dvd (divides (Nat.dvd_mul_right ..))
        (divides (Nat.dvd_mul_left ..)))
  rw [←quot t p]
  exact Nat.mul_le_mul_right _ (free_upper he ht hw)

theorem window_strict (hp : p.Prime) (hu : 1 < t) (ht : t < p) (hv : p+1 < 2*t)
    (hs : (a (t-1)).Coprime (a p)) (hw : a p-a t ≤ freePart p t)
    (hf : roundTo (a t*a p-1) (insideHigh p t) ≤
      firstMult (a (t-1)*a p) (insideLow p t)) :
    a p^2 < a (p^2) := by
  have hl := (square_bounds hp (by omega)).1
  have hx := strict_index (show p^2-1 < p^2 by have := Nat.pow_pos (n:=2) hp.pos; omega)
  have hn := hl.trans hx
  rw [sq p,←quot p p,Nat.mul_comm (a p)] at hn
  have hh := Nat.lt_of_mul_lt_mul_right hn
  have ht' := prime_step (prime_iff.mpr hp) (by omega)
  have hi : a p^2 ≤ a (p^2) := by
    rw [sq,sq,←quot p p]
    exact Nat.mul_le_mul_right _ (by omega)
  by_contra! h
  exact hf.not_gt (window_exact (le_antisymm h hi) hu ht hv hs hw)

theorem window_bounds (hu : 1 < t) (ht : t < p) (hv : p+1 < 2*t)
    (hl : l ≤ a ((t-1)*p)) (hh : a (t*p) ≤ u) :
    firstMult (l+(p-t)-1) (insideLow p t) + (2*t-(p+1)) ≤
      roundTo (u-(p+1-t)) (insideHigh p t) := by
  obtain ⟨h₁,h₂,h₃⟩ := interleave hu ht hv
  refine block_multiples hl (strict_index h₁) (strict_index h₂) ((strict_index h₃).trans_le hh)
    (product_divisor ..) (product_divisor ..) ?_ ?_ ?_
  · have h := gap h₂.le
    have : (t-1)*(p+1)-t*(p-1) = 2*t-(p+1) := by
      have := Nat.le_mul_of_pos_left p (by omega : 0 < t)
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.mul_sub,Nat.mul_one]
      omega
    omega
  · have := gap h₁.le
    have : t*(p-1)-(t-1)*p = p-t := by
      have := Nat.le_mul_of_pos_left p (by omega : 0 < t)
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one];omega
    omega
  have := gap h₃.le
  have : t*p-(t-1)*(p+1) = p+1-t := by
    have := Nat.le_mul_of_pos_left p (by omega : 0 < t)
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one];omega
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.window_exact
#print axioms A211384Rounding.LastFall.window_strict
#print axioms A211384Rounding.LastFall.window_bounds
