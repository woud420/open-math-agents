import A211384Track22GridFourth

/-!
# Reordering three shifted intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def Lane (r s t k m : Nat) :=
  0<k ∧ 0<m ∧ ¬2∣k ∧ ¬2∣m ∧ 2*s≤k*t ∧ 2*k*r≤m*s ∧ 2*m<r

theorem Prior.lane (h : Prior n) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hx : 0<x)
    (hn : r*(s*(t*x))<n) (hl : Lane r s t k m) :
    Q 2 (s*(t*x))*Q 2 (r*(t*x))*Q 2 (r*(s*x))*a (r*(s*x))≤a (r*(s*(t*x))-1) := by
  obtain ⟨hk,hm,ho,ho',h₁,h₂,h₃⟩ := hl
  have ha := Nat.mul_pos (by omega : 0<t) hx
  have hb := Nat.mul_pos (by omega : 0<r) hx
  have hv := Nat.lt_of_lt_of_le hr (Nat.le_mul_of_pos_right _ ha)
  have hw := Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_right _ ha)
  have h₄ : 2*(r*(s*x))≤k*(r*(t*x)) := by
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : 2*(r*(s*x))=2*s*(r*x)))
      (Nat.le_trans (Nat.mul_le_mul_right _ h₁) (Nat.le_of_eq (by ac_rfl)))
  have h₅ : 2*(k*(r*(t*x)))≤m*(s*(t*x)) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (t*x) h₂
  have h₆ : 2*(m*(s*(t*x)))<r*(s*(t*x)) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h₃ (by omega)
  have he := h.scale twoPrime hv hk (.inr ho) (by omega)
  have hf := h.scale twoPrime hw hm (.inr ho') (by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc,quot]
  have hi := Nat.mul_le_mul he (term_mono h₄)
  rw [quot] at hi
  have hj := Nat.mul_le_mul hf (Nat.le_trans hi (term_mono h₅))
  rw [quot] at hj
  exact Nat.le_trans hj (term_mono (by omega))

def Lanes (r s t : Nat) :=
  (∃ k m, Lane r s t k m) ∨ (∃ k m, Lane s r t k m) ∨
    (∃ k m, Lane r t s k m) ∨ (∃ k m, Lane t r s k m) ∨
    (∃ k m, Lane s t r k m) ∨ (∃ k m, Lane t s r k m)

end A211384Rounding
#print axioms A211384Rounding.Prior.lane
