import A211384Track22InterpCount

/-!
# Pointwise obstructions to passing the one-sided test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def LossWindow (p q z k : Nat) :=
  Q p z≤2*Q p (q*z) ∨
    (2*k<Q p (q*z) ∧ (k*Q p z<2*Q p (q*z)^2 ∨ k*(z-4)<4*Q p (q*z)))

theorem Peak.loss_window (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hk : 0<k) (ha : k*a z≤Q p z*a (z-1)) : LossWindow p q z k := by
  have hc := h.crossing (by omega)
  have ht := hc.loss_slots
  have hp := hc.hp
  have hq := hc.hq
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega : 0<p)
    (by omega : 0<q)) (by omega : 0<z))
  have hj := Nat.lt_of_lt_of_le hm hc.slots_ge
  rcases h.step_branch hz hs hf with ⟨he,he'⟩|⟨v,hv,h₁,h₂⟩
  · rw [he,he',Nat.one_mul] at ht
    exact .inl ht
  obtain ⟨h₃,h₄⟩ := interp_count hj hm ha ht h₂ h₁ hk
  exact .inr ⟨Nat.lt_of_le_of_lt (by rw [Nat.mul_comm];exact Nat.mul_le_mul_left k hv) h₃,h₄⟩

theorem Peak.third_window (h : Peak p q z) (hz : 26≤z) (hp : 4≤p ∨ p=3 ∧ 3∣z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) :
    LossWindow p q z (Q 2 ((z+2)/3)) :=
  h.loss_window hz hs hf (q_pos (by decide) (by omega)) (h.interp_gain hz hp)

theorem Peak.unit_window (h : Peak p q z) (hz : 26≤z) (hp : JumpBound p z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) :
    LossWindow p q z 1 :=
  h.loss_window hz hs hf (by decide) (by rw [Nat.one_mul];exact hp)

end A211384Rounding
#print axioms A211384Rounding.Peak.loss_window
#print axioms A211384Rounding.Peak.third_window
#print axioms A211384Rounding.Peak.unit_window
