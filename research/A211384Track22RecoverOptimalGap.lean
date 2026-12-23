import A211384Track22RecoverOptimalShift

/-!
# Prime endpoints force a lower bound on the unrounded product
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.prime_tail (h : BestTie n z x y) (hp : y.Prime)
    (hl : x+1 < y) :
    (n+1)*z+x+1 ≤ x*y+y := by
  have hz := h.after_two
  have hy := h.right
  have hr : 3*z < y := by
    by_contra! hh
    have := (Nat.dvd_prime hp).mp (show 3 ∣ y from ⟨z,by omega⟩)
    omega
  exact le_of_not_gt fun he => hl.ne' ((h.shift hr he).2 (by omega)
    (prime_step (prime_iff.mpr hp) (by omega)))

theorem BestTie.narrow_ratio (h : BestTie n z x y)
    (hx : 2*z < x) (hy : x ≤ y) (hf : a x=a (x-1)+1) :
    (a (y+1)-a y)*a (x-1) ≤ a y := by
  have hh := h.right
  have hz := h.after_two
  have ht := h.fit
  have ha := h.best (x-1) (y+1) (by omega) (by omega) (by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul];omega)
  rw [Nat.mul_comm,Nat.mul_comm (a x)] at ha
  have hr := shift_jump (by omega : y ≤ y+1) (by omega : x-1 ≤ x) ha
  rwa [hf,Nat.add_sub_cancel_left,Nat.mul_one] at hr

theorem BestTie.unit_or_gap (h : BestTie n z x y)
    (hx : 2*z < x) (hy : x ≤ y) (hf : a x=a (x-1)+1)
    (hc : ¬(y+1).Prime) (hs : 26 ≤ y+1) :
    Earlier n ∨ 2*a (x-1) ≤ a y := by
  have hh := h.narrow_ratio hx hy hf
  have hg := h.floor
  have hi := increases y
  by_cases he : a (y+1)=a y+1
  · exact .inl ⟨y+1,by omega,by omega,hc,by omega,by omega,by
      rw [←a_eq,←a_eq,Nat.add_sub_cancel];exact he⟩
  exact .inr ((Nat.mul_le_mul_right _ (by omega : 2 ≤ a (y+1)-a y)).trans hh)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.prime_tail
#print axioms A211384Rounding.LastFall.BestTie.narrow_ratio
#print axioms A211384Rounding.LastFall.BestTie.unit_or_gap
