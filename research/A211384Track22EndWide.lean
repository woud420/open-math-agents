import A211384Track22EndFit
import A211384Track22OffsetLEndTwo

/-!
# A doubling quotient below the endpoint for any sufficiently large odd pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem EndCost.wide (he : EndCost p q x b) (h : Prior (2*(p*(q*x))))
    (hp : 3≤p) (ho : ¬2∣p) (hq : p<q) (hx : p≤x) (hu : 120≤q) :
    ∃ d, x≤2*d ∧ q≤2*d ∧ 2*d<2*(p*(q*x)) ∧ Q 2 d≤b^2 := by
  obtain ⟨m,i,hm,h₁,h₂,hi,h₃,h₄,h₅⟩ := end_room_wide hp hq hx hu
  obtain ⟨d,hd,h₆,h₇⟩ := ceil_mul (by omega : 0<m)
    (Nat.mul_pos (by omega : 0<q) (by omega : 0<x))
  rw [Nat.mul_comm d] at h₆ h₇
  have h₈ : m*(m*d)<2*(p*(q*x)) := by
    have ha := Nat.mul_lt_mul_of_pos_left h₇ (by omega : 0<m)
    rw [Nat.mul_add] at ha
    rw [Nat.sub_mul,Nat.mul_assoc] at h₅
    have := Nat.mul_le_mul_right (q*x) (Nat.le_of_lt h₂)
    rw [Nat.mul_assoc] at this
    omega
  have hv : x≤2*d := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<q)
    rw [←Nat.mul_assoc]
    exact Nat.le_trans h₆ (Nat.mul_le_mul_right _ (by omega))
  have hv' : q≤2*d := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<x)
    rw [Nat.mul_comm x q,←Nat.mul_assoc]
    exact Nat.le_trans h₆ (Nat.mul_le_mul_right _ (by omega))
  have hh : 2*d≤i*x := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<m)
    have ha := Nat.mul_le_mul_right x h₄
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at ha
    rw [Nat.mul_left_comm]
    omega
  have ht := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right h₃ (by omega : 0<x)) (by omega : 0<p)
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm p 2] at ht
  have ha := Nat.le_mul_of_pos_left (i*x) (by omega : 0<p)
  have hb := Nat.le_mul_of_pos_left (p*(i*x)) (by omega : 0<p)
  refine ⟨d,hv,hv',by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (positive hd)
  rw [quot]
  exact he.compare (by omega) (by omega) (by omega)
    (h.end_repeat ho (by omega) (by omega) hh ht)
    (h.end_square hm (by omega) h₆ h₈)

end A211384Rounding
#print axioms A211384Rounding.EndCost.wide
