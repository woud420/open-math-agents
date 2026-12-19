import A211384Track22FiniteSpanDelete
import A211384Track22FiniteRatioObstruction

/-!
# Three deletions with smallest prime three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TernaryLane (r s t k m : Nat) :=
  0<k ∧ 0<m ∧ 3*s≤k*t ∧ 3*k*r≤m*s ∧ 6*m≤5*r

theorem Prior.ternary_lane (h : Prior n) (hr : 3≤r) (hs : 3≤s) (ht : 1<t) (hx : 0<x)
    (hn : v<n) (he : 5*(3*(r*(s*(t*x))))≤6*v) (hl : TernaryLane r s t k m) :
    Q 3 (s*(t*x))*Q 3 (r*(t*x))*Q 3 (r*(s*x))*a (r*(s*x))≤a v := by
  obtain ⟨hk,hm,h₁,h₂,h₃⟩ := hl
  have ha := Nat.mul_pos (by omega : 0<t) hx
  have hv := Nat.lt_of_lt_of_le (by omega : 1<r) (Nat.le_mul_of_pos_right _ ha)
  have hw := Nat.lt_of_lt_of_le (by omega : 1<s) (Nat.le_mul_of_pos_right _ ha)
  have h₄ : 3*(r*(s*x))≤k*(r*(t*x)) := by
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : 3*(r*(s*x))=3*s*(r*x)))
      (Nat.le_trans (Nat.mul_le_mul_right _ h₁) (Nat.le_of_eq (by ac_rfl)))
  have h₅ : 3*(k*(r*(t*x)))≤m*(s*(t*x)) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (t*x) h₂
  have h₆ := Nat.mul_le_mul_right (s*(t*x)) h₃
  rw [Nat.mul_assoc,Nat.mul_assoc 5] at h₆
  have h₇ := h.scale threePrime hv hk (.inl (by decide)) (by omega)
  have h₈ := h.scale threePrime hw hm (.inl (by decide)) (by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc,quot]
  have hi := Nat.mul_le_mul h₇ (term_mono h₄)
  rw [quot] at hi
  have hj := Nat.mul_le_mul h₈ (Nat.le_trans hi (term_mono h₅))
  rw [quot] at hj
  exact Nat.le_trans hj (term_mono (by omega))

theorem Prior.ternary_cost (h : Prior n) (hr : 3≤r) (hs : 3≤s) (ht : 1<t) (hx : 0<x)
    (hd : 3*(r*(s*(t*x)))≤2*u) (hn : v<n) (he : 5*(3*(r*(s*(t*x))))≤6*v)
    (hc : SpanSupport 3 r s t x) (hl : TernaryLane r s t k m) (hb : b≤a (r*(s*x))) :
    b*modulus (3*(r*(s*(t*x))))≤a u*a v := by
  have hh := h.ternary_lane hr hs ht hx hn he hl
  have ha := span_delete threePrime (by omega : 1<r) (by omega : 1<s) ht hx hc
  have hp := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s)
    (Nat.mul_pos (by omega : 0<t) hx))
  rw [←pitch (by decide) hp]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul (term_mono (by omega : r*(s*(t*x))≤u)) (Nat.le_trans (Nat.mul_le_mul ha hb) hh))

theorem ternary_fit (hr : 7≤r) (hs : r<s) (ht : s<t)
    (hh : 11≤r ∨ (r=7 ∧ 11≤s ∧ 17≤t ∧ s≠12)) :
    ∃ k m, TernaryLane r s t k m := by
  rcases hh with hl|⟨rfl,h₁,h₂,h₃⟩
  · exact ⟨3,9,by unfold TernaryLane;omega⟩
  by_cases he : s=11
  · exact ⟨2,4,by unfold TernaryLane;omega⟩
  exact ⟨3,5,by unfold TernaryLane;omega⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.ternary_lane
#print axioms A211384Rounding.Prior.ternary_cost
#print axioms A211384Rounding.ternary_fit
