import A211384Track22InterpOddStrong

/-!
# Charging the product of two deletion terms to an earlier quotient
-/
namespace A211384Rounding

variable {n x r s u v b c i d k m : Nat}

theorem Prior.interp_extra_shift (h : Prior n) (hx : 1<x)
    (hu : 0<u) (hv : 0<v) (hd : 0<d) (hk : 0<k) (hi : 0<i)
    (ho : ¬2∣u ∨ ¬2∣v) (ho' : ¬2∣k ∨ ¬2∣i)
    (hr : r≤u*d) (hs : s≤v*d) (hl : u*(v*d)≤i*b)
    (hy : 0<b) (ht : k*(i*b)<m) (hn : m*x≤n) :
    (Q r x*a (s*x))*Q k (b*x)≤a (m*x-1)*Q d x := by
  have h₀ := Nat.mul_lt_mul_of_pos_right ht (by omega : 0<x)
  rw [Nat.mul_assoc,Nat.mul_assoc i] at h₀
  have h₁ := Nat.mul_le_mul_right x hr
  have h₂ := Nat.mul_le_mul_right x hs
  have h₃ := Nat.mul_le_mul_right x hl
  rw [Nat.mul_assoc] at h₁ h₂
  rw [Nat.mul_assoc,Nat.mul_assoc v,Nat.mul_assoc i] at h₃
  have h₄ := Nat.le_mul_of_pos_left (i*(b*x)) hk
  have h₅ := Nat.le_mul_of_pos_left x hd
  have h₆ := Nat.le_mul_of_pos_left x hy
  have h₇ := Nat.le_trans (Nat.mul_le_mul (term_mono h₁) (term_mono h₂))
    (Nat.le_trans (h.product hu hv (by omega) ho (by omega))
      (Nat.mul_le_mul_right _ (term_mono h₃)))
  have h₈ := h.interp_move hk (by omega : 1<b*x) hi ho' (by omega)
  have h₉ := Nat.le_trans h₈ (term_mono (by omega : k*(i*(b*x))≤m*x-1))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [Nat.mul_right_comm,Nat.mul_right_comm (Q r x),quot,Nat.mul_assoc _ (Q d x),quot]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₇)
  rw [Nat.mul_right_comm,Nat.mul_comm (a (i*(b*x)))]
  exact Nat.mul_le_mul_right _ h₉

def InterpShiftPlan (r s d b k m : Nat) :=
  ∃ u v i, 0<u ∧ 0<v ∧ 0<i ∧ (¬2∣u ∨ ¬2∣v) ∧ (¬2∣k ∨ ¬2∣i) ∧
    r≤u*d ∧ s≤v*d ∧ u*(v*d)≤i*b ∧ k*(i*b)<m

theorem InterpShiftPlan.bound (he : InterpShiftPlan r s d b k m)
    (h : Prior n) (hx : 1<x) (hd : 0<d) (hy : 0<b) (hk : 0<k) (hn : m*x≤n) :
    (Q r x*a (s*x))*Q k (b*x)≤a (m*x-1)*Q d x := by
  obtain ⟨u,v,i,hu,hv,hi,ho,ho',hr,hs,hl,ht⟩ := he
  exact h.interp_extra_shift hx hu hv hd hk hi ho ho' hr hs hl hy ht hn

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_extra_shift
#print axioms A211384Rounding.InterpShiftPlan.bound
