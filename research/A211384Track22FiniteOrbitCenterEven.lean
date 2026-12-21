import A211384Track22FiniteOrbitCenterMixed

/-!
# A common factor for arbitrary mixed families including two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Peak.orbit_center_even (h : Peak p q (2*x))
    (hl : ∀ r∈l, ¬2∣r ∧ r∣2*x) (hk : 0<k)
    (hq : 2^k*((∏ r∈l,r)^k+1)<q) :
    Q p (2*x)^k<orbitCommon p (2*x) (insert 2 l)^k*Q q (2*x) := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hz := Nat.zero_lt_of_lt h.base
  have hv := orbit_center_union (l:=insert 2 l) hp hz (by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hi
    · exact Nat.dvd_mul_right ..
    exact (hl r hi).2)
  have hd : 2∉l := fun h₂=>(hl 2 h₂).1 (by decide)
  rw [Finset.prod_insert hd,Nat.mul_div_cancel_left _ (by decide : 0<2)] at hv
  have h₁ := Nat.pow_le_pow_left hv k
  rw [Nat.mul_pow] at h₁
  exact lt_of_le_of_lt h₁ (Nat.mul_lt_mul_of_pos_left (h.orbit_center_mixed hl hk hq)
    (Nat.pow_pos (Nat.pos_of_mul_pos_right (lt_of_lt_of_le (q_pos hp hz) hv))))

theorem Peak.orbit_center_even_equal (h : Peak p p (2*x))
    (hl : ∀ r∈l, ¬2∣r ∧ r∣2*x)
    (hp : 2^(k+1)*((∏ r∈l,r)^(k+1)+1)<p) :
    Q p (2*x)^k<orbitCommon p (2*x) (insert 2 l)^(k+1) := by
  have he := h.orbit_center_even hl (Nat.succ_pos k) hp
  rw [Nat.pow_succ (Q ..)] at he
  exact Nat.lt_of_mul_lt_mul_right he

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center_even
#print axioms A211384Rounding.Peak.orbit_center_even_equal
