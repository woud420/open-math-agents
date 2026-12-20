import A211384Track22OriginHigh

/-!
# A uniform alternative for the quotient loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_high (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    a (z-1)^2<4*a z ∧ Q p z*a (z-1)^2<5*Q p (q*z)*a z := by
  have hy := step_base_size hz
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have ht := h.crossing (by omega)
  rcases h.origin_count hz hs hf (by omega : 0<a (z-1)/2) (by omega) with
    ⟨_,_⟩|⟨v,_,hc,ha⟩
  · omega
  exact origin_high_loss (mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega)
    (by omega)) (by omega))) ht.slots_ge (by omega) hh
    (origin_high_aux (by omega) hh hc) ha ht.loss_slots
    (q_pos (by omega) (Nat.mul_pos (by omega) (by omega)))

theorem Peak.origin_split (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hk : 0<k) (hh : k*a z≤Q p (q*z)*a (z-1)) :
    k*multiplier (p*q*z)*Q p z^2<2*Q p (q*z)^3 ∨
    (a (z-1)^2<4*a z ∧ k*Q p z*a (z-1)<5*Q p (q*z)^2) := by
  by_cases hc : 2*(slots p q z+1)≤a (z-1)
  · exact .inl (h.origin_cubic hz hs hf hc hk hh)
  obtain ⟨ha,hb⟩ := h.origin_high hz hs hf (by omega)
  refine .inr ⟨ha,?_⟩
  have ht := Nat.mul_lt_mul_of_pos_left hb hk
  rw [Nat.mul_left_comm k (5*_),Nat.pow_two] at ht
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [Nat.pow_two]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_trans (Nat.mul_le_mul_left _ hh) (Nat.le_of_eq (by ac_rfl))))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_high
#print axioms A211384Rounding.Peak.origin_split
