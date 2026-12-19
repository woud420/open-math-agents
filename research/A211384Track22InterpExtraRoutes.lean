import A211384Track22InterpExtraWindow

/-!
# Two interpolation routes controlling the square of a deletion product
-/
namespace A211384Rounding

variable {r s d k b m x n u v i : Nat}

def ExtraSquare (r s x : Nat) :=
  (Q r x*a (s*x))^2 ≤ a (r*(s*x)-1)^2*Q 2 x

def ExtraStraight (r s : Nat) :=
  ∃ d k, 0<d ∧ 0<k ∧ InterpShiftPlan r s d 2 k (r*s) ∧
    InterpShiftPlan r s (k*2) 1 d (r*s)

def ExtraFold (r s : Nat) :=
  ∃ i u v k b, 0<i ∧ 0<u ∧ 0<v ∧ 0<k ∧ 0<b ∧
    (¬2∣u ∨ ¬2∣v) ∧ (¬2∣k ∨ ¬2∣b) ∧ r*r≤u*i ∧ s≤v*i ∧ i≤k*2 ∧ s≤b*2 ∧
    u*(v*i)<r*s ∧ k*(b*2)<r*s

theorem ExtraStraight.sq (he : ExtraStraight r s) (h : Prior n) (hx : 1<x)
    (hn : r*(s*x)≤n) : ExtraSquare r s x := by
  obtain ⟨d,k,hd,hk,h₁,h₂⟩ := he
  unfold ExtraSquare
  rw [←Nat.mul_assoc] at hn ⊢
  have ha := h₁.bound h hx hd (by decide) hk hn
  have hb := h₂.bound h hx (by omega) (by decide) hd hn
  rw [Nat.one_mul] at hb
  have hc := interp_extra_product (q_pos hd (by omega)) ha hb
  rw [q_mul (by decide : 0<2) (by omega : 0<x),
    Nat.mul_comm (Q k (2*x)),←Nat.mul_assoc] at hc
  exact Nat.le_of_mul_le_mul_right hc (q_pos hk (by omega))

theorem Prior.interp_extra_fold (h : Prior n) (hx : 1<x)
    (hu : 0<u) (hv : 0<v) (hi : 0<i) (ho : ¬2∣u ∨ ¬2∣v)
    (hl : r≤u*i) (hr : s≤v*i) (hs : u*(v*i)<m) (hn : m*x≤n) :
    a (r*x)*a (s*x)≤a (m*x-1)*a (i*x) := by
  have h₁ := Nat.mul_lt_mul_of_pos_right hs (by omega : 0<x)
  have h₂ := Nat.mul_le_mul_right x hl
  have h₃ := Nat.mul_le_mul_right x hr
  rw [Nat.mul_assoc,Nat.mul_assoc v] at h₁
  rw [Nat.mul_assoc] at h₂ h₃
  have h₄ := Nat.le_mul_of_pos_left x hi
  exact Nat.le_trans (Nat.mul_le_mul (term_mono h₂) (term_mono h₃))
    (Nat.le_trans (h.product hu hv (by omega) ho (by omega))
      (Nat.mul_le_mul_right _ (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.ExtraStraight.sq
#print axioms A211384Rounding.Prior.interp_extra_fold
