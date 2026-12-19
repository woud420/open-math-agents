import A211384Track22OffsetLSevFirst

/-!
# Transferring two compressed copies to the last low centre
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem off_sev_place (hz : 10000≤z) (ht : 34*z+100≤t) :
    ∃ d k, 17*z≤5*d ∧ d≤4*z ∧ 0<k ∧ t≤3*(k*d) ∧ 5*(k*d)≤2*t := by
  by_cases h₁ : t≤36*z
  · exact ⟨4*z,3,by omega,by omega,by decide,by omega,by omega⟩
  by_cases h₂ : t≤48*z
  · exact ⟨max ((17*z+4)/5) ((t+11)/12),4,by omega,by omega,by decide,by omega,by omega⟩
  by_cases h₃ : t≤60*z
  · exact ⟨max ((17*z+4)/5) ((t+14)/15),5,by omega,by omega,by decide,by omega,by omega⟩
  let d := (17*z+4)/5
  have hd : 17*z≤5*d ∧ 5*d≤17*z+4 := by unfold d;omega
  obtain ⟨k,hk,h₄,h₅⟩ := ceil_mul (by omega : 0<3*d) (by omega : 0<t)
  rw [Nat.mul_left_comm k 3] at h₄ h₅
  exact ⟨d,k,hd.1,by omega,hk,h₄,by omega⟩

theorem Prior.off_sev_pair (h : Prior n) (hy : 10000≤y)
    (hz : 6*y+100≤z) (hu : 2*z+100≤17*y) (ht : 34*z+100≤t) (hn : 34*t<n)
    (hh : Q 2 (17*y)≤b) (hi : Q 2 (17*z)≤b) (hj : Q 2 t≤b) :
    Q 3 ((z+2)/3)^2≤b^3*Q 3 ((t+2)/3) := by
  let v := (z+2)/3
  have hv : z≤3*v ∧ 3*v≤z+2 := by unfold v;omega
  have ha := h.row (by decide : 0<3) (by decide : 0<4) (by omega : 1<v)
    (.inl (by decide)) (by omega)
  have hb := h.row (by decide : 0<3) (by decide : 0<9) (by omega : 1<v)
    (.inl (by decide)) (by omega)
  have hc := tri_overlap (by omega : 0<4*v) (Nat.le_refl _)
    (by omega : 3*(4*v)≤2*(17*y)) (by omega : 17*y≤9*v) (by omega : 3*(9*v)≤7*(4*v)) hh
  obtain ⟨d,k,hd,he,hk,hl,hm⟩ := off_sev_place (by omega) ht
  have h₁ := h.fo_compress (by omega : 1<4*v) (by decide : 0<7) (by decide : 0<3)
    (.inl (by decide)) (by omega : d≤3*(4*v)) (by omega) hd (by omega) hi
  have h₂ := h.fo_compress (by omega : 1<d) (by decide : 0<5) hk (.inl (by decide))
    (by omega : (t+2)/3≤k*d) hm (by omega : t≤3*((t+2)/3)) (by omega) hj
  rw [Nat.pow_two,Nat.pow_succ',Nat.pow_two,Nat.mul_assoc b,Nat.mul_assoc b]
  exact Nat.le_trans (Nat.mul_le_mul hb ha) (Nat.le_trans hc
    (Nat.mul_le_mul_left _ (Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₂))))

end A211384Rounding
#print axioms A211384Rounding.off_sev_place
#print axioms A211384Rounding.Prior.off_sev_pair
