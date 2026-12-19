import A211384Track22JointFixedLast

/-!
# Concentrating the square of the first charge at the final third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fixed_nineteen_fit (hz : 10000≤z) (ht : 38*z+100≤t) :
    ∃ d k, 19*z≤5*d ∧ d≤4*z ∧ 0<k ∧ t≤3*(k*d) ∧ 5*(k*d)≤2*t := by
  by_cases he : t≤48*z
  · exact ⟨max ((19*z+4)/5) ((t+11)/12),4,by omega,by omega,by decide,by omega,by omega⟩
  let d := (19*z+4)/5
  have hd : 19*z≤5*d ∧ 5*d≤19*z+4 := by unfold d;omega
  obtain ⟨k,hk,h₄,h₅⟩ := ceil_mul (by omega : 0<3*d) (by omega : 0<t)
  rw [Nat.mul_left_comm k 3] at h₄ h₅
  have h₆ : 5*(k*d)≤2*t := by
    by_cases hk' : k≤5
    · have := Nat.mul_le_mul_right d hk';omega
    have := Nat.mul_le_mul_right d (by omega : 6≤k)
    omega
  exact ⟨d,k,hd.1,by omega,hk,h₄,h₆⟩

theorem Prior.fixed_nineteen_pair (h : Prior n) (hy : 10000≤y)
    (hz : 6*y+100≤z) (hu : 2*z+100≤19*y) (ht : 38*z+100≤t) (hn : 2*t<n)
    (hh : Q 2 (19*y)≤b) (hi : Q 2 (19*z)≤b) (hj : Q 2 t≤b) :
    Q 3 ((z+2)/3)^2≤b^3*Q 3 ((t+2)/3) := by
  let v := (z+2)/3
  have hv : z≤3*v ∧ 3*v≤z+2 := by unfold v;omega
  have ha := h.row (by decide : 0<3) (by decide : 0<4) (by omega : 1<v)
    (.inl (by decide)) (by omega)
  have hb := h.row (by decide : 0<3) (by decide : 0<10) (by omega : 1<v)
    (.inl (by decide)) (by omega)
  have hc := tri_overlap (by omega : 0<4*v) (Nat.le_refl _)
    (by omega : 3*(4*v)≤2*(19*y)) (by omega : 19*y≤10*v) (by omega : 3*(10*v)≤8*(4*v)) hh
  obtain ⟨d,k,hd,he,hk,hl,hm⟩ := fixed_nineteen_fit (by omega) ht
  have h₁ := h.fo_compress (by omega : 1<4*v) (by decide : 0<8) (by decide : 0<3)
    (.inr (by decide)) (by omega : d≤3*(4*v)) (by omega) hd (by omega) hi
  have h₂ := h.fo_compress (by omega : 1<d) (by decide : 0<5) hk (.inl (by decide))
    (by omega : (t+2)/3≤k*d) hm (by omega : t≤3*((t+2)/3)) hn hj
  rw [Nat.pow_two,Nat.pow_succ',Nat.pow_two,Nat.mul_assoc b,Nat.mul_assoc b]
  exact Nat.le_trans (Nat.mul_le_mul hb ha) (Nat.le_trans hc
    (Nat.mul_le_mul_left _ (Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₂))))

end A211384Rounding
#print axioms A211384Rounding.fixed_nineteen_fit
#print axioms A211384Rounding.Prior.fixed_nineteen_pair
