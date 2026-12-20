import A211384Track22CofaceShift
import A211384Track22Back

/-!
# A short earlier interval controls a pair of prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.face_window (h : Prior n) (hr : 3≤r) (hs : r≤s) (hx : s≤x)
    (ho : ¬2∣r) (hn : r*(s*x)≤n) :
    L r s x*G r s x*a x≤a (r*(s*x)-1)*a (faceShift r x) := by
  have hw : ¬2∣r-2 := by omega
  obtain ⟨hd,hi,hj,hl⟩ := face_shift_room hr hs hx
  have hv := h.face_shift hn (by omega) (by omega) (.inl hw) hd hi hj hl
  have he : G r s x*a x=Nat.gcd (a (r*x)) (a (s*x)) := by
    rw [G,←Nat.gcd_mul_right,quot,quot]
  rw [Nat.mul_assoc,he,L,Nat.mul_comm (Nat.lcm ..),Nat.gcd_mul_lcm]
  exact hv

theorem face_window_fee (hx : 2≤x) (hy : x≤y)
    (hb : ∀ d, x<d → d≤y → modulus d≤b) :
    a y≤a x+(y-x)*b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hy
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc]
    generalize he : x+k=y at *
    have hy : x≤y := by omega
    have hu := ih hy (fun d hd hl=>hb d hd (by omega))
    have hv := step_le (by omega : 3≤y+1)
    rw [Nat.add_sub_cancel] at hv
    have := hb (y+1) (by omega) (by omega)
    rw [show y+1-x=y-x+1 by omega,Nat.succ_mul]
    omega

end A211384Rounding
#print axioms A211384Rounding.Prior.face_window
#print axioms A211384Rounding.face_window_fee
