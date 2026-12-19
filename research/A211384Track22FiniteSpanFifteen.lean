import A211384Track22FiniteEndSmallInitial
import A211384Track22GridLaneSupport

/-!
# Paying the remaining doubling quotient above fifteen
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_fifteen (h : Prior n) (ht : 11≤t) (hx : 0<x)
    (hw : 2869≤30*(t*x)) (hn : 3*(t*x)<n) :
    Q 2 (15*x)*(30*(t*x)) ≤ a (3*(t*x)) := by
  have h₁ : 0<15*x := by omega
  apply Nat.le_of_mul_le_mul_right _ (positive h₁)
  rw [Nat.mul_right_comm,quot,show 2*(15*x)=30*x by omega]
  by_cases hh : 20≤t
  · let k := t/20
    have hk : 0<k ∧ 20*k≤t ∧ t≤39*k := by unfold k;omega
    have hv := Nat.mul_le_mul_right x hk.2.1
    have hu := Nat.mul_le_mul_right x hk.2.2
    rw [Nat.mul_assoc] at hv hu
    have hh' := growth.scale (by omega : 0<30*x) k
    have h₂ := Nat.le_trans hh' (term_mono
      (by rw [show k*(30*x)=30*(k*x) by ac_rfl];omega : k*(30*x)≤3*(t*x)/2))
    have h₃ := Nat.mul_le_mul (h.pack_thirtySeven (by omega : 96≤3*(t*x)/2) (by omega)) h₂
    rw [quot,←Nat.mul_assoc] at h₃
    have h₄ := Nat.le_trans h₃ (term_mono (by omega : 2*(3*(t*x)/2)≤3*(t*x)))
    have h₅ := growth.scale (by decide : 0<15) x
    rw [show a 15=56 by decide,Nat.mul_comm x 15,Nat.mul_comm x 56] at h₅
    have h₆ := Nat.mul_le_mul_left (37*k) h₅
    rw [show 37*k*(56*x)=2072*(k*x) by rw [show 2072=37*56 by decide];ac_rfl] at h₆
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : 30*(t*x)≤37*k*a (15*x)))
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right _ h₄))
  have hl := Nat.mul_le_mul_right x (by omega : t≤19)
  have he := Nat.mul_le_mul_right x ht
  have ha := h.small_square (by omega : 58≤15*x) (by omega)
  have hb := Nat.mul_le_mul_right (15*x) (by omega : 38≤15*x)
  exact Nat.mul_le_mul (term_mono (by omega)) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_fifteen
