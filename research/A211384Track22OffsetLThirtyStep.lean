import A211384Track22OffsetLThirtyLast

/-!
# Eliminating thirty one as a least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem thirtyOnePrime : IsPrime 31 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<31) hd
  revert hd
  interval_cases d <;> decide

theorem off_thirty_plan : NinePlan 31 17 := by
  refine ⟨thirtyOnePrime,by decide,by decide,by decide,?_,?_,?_⟩
  · intro n x t b h hx ht hn hc hf hh hg
    have hl' : OffFivePlan 31 0 5 := ⟨.inr (.inl rfl),by decide,by decide,
      by intro;exact ⟨by decide,by decide⟩,by omega⟩
    exact Nat.le_trans (h.off_five_square (by decide) hl' hx ht hn hc hf hh hg)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hc) (by decide)))
  · intro n y z t b h hy hz _ ht hn hf hg hh hi hu hj hk
    have ha := h.off_thirty_middle hy hz (by omega) (by omega) hf hg hi hu hj
    have hb := h.off_thirty_last (by decide) (by decide) (by omega) (by omega) (by omega) hh hi hj
    have hc := h.off_thirty_pack (by decide) (by omega) hn hk
    have hd := Nat.mul_le_mul ha hb
    rw [Nat.mul_mul_mul_comm,←Nat.pow_add] at hd
    rw [Nat.pow_succ b 16,Nat.mul_assoc (b^16)]
    exact Nat.le_trans hd (Nat.mul_le_mul_left _ hc)
  intro n y z t b h hy hz hu
  omega

theorem fixed_step_31 (b c : Nat) : FixedStep 31 b c := off_thirty_plan.step b c

end A211384Rounding
#print axioms A211384Rounding.thirtyOnePrime
#print axioms A211384Rounding.off_thirty_plan
#print axioms A211384Rounding.fixed_step_31
