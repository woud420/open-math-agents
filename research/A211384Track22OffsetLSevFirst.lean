import A211384Track22OffsetLSevLast

/-!
# The first deletion compressed through the other two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_sev_first (h : Prior n) (hx : 10000≤x) (hy : 34*x≤y)
    (hz : 6*y≤z) (hu : 2*z+100≤17*y) (hn : 2*z<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hh : Q 2 z≤b) :
    Q 17 x≤b^4*Q 3 ((z+2)/3) := by
  let d := max ((y+1)/2) ((z+14)/15)
  have hd : z≤15*d ∧ 30*d≤17*y+29 ∧ (2*d≤y+1 ∨ 15*d≤z+14) := by unfold d;omega
  have ha : Q 17 x≤b^3*(Q 2 d*Q 2 ((y+1)/2)) := by
    have hs := h.off_seventeen_nine (by omega : 2≤x) (by decide : 0<1) (by omega) hc
    rw [Nat.one_mul,show 9=3*3 from rfl,q_mul (by decide) (by omega : 0<2*x)] at hs
    have hl := h.off_sev_cube (by omega : 1<3*(2*x)) (by omega : 5*(3*(2*x))≤y)
      (by omega) hf
    obtain ⟨k,hk,h₁,h₂⟩ := ceil_mul (by omega : 0<2*x) (by omega : 0<d)
    have hv := h.fo_compress (by omega : 1<2*x) (by decide : 0<3) hk (.inl (by decide))
      h₁ (by omega) (by omega : y≤2*d) (by omega) hf
    have hh' := Nat.mul_le_mul hl hv
    rw [Nat.mul_mul_mul_comm,←Nat.pow_two,Nat.mul_comm (Q 2 ((y+1)/2))] at hh'
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans hs (Nat.mul_le_mul_left _ hh')
  let e := (y+1)/2
  have he : y≤2*e ∧ 2*e≤y+1 := by unfold e;omega
  let v := (z+2)/3
  have hv : z≤3*v ∧ 3*v≤z+2 := by unfold v;omega
  have h₂ := h.row (by decide : 0<2) (by decide : 0<5) (by omega : 1<d)
    (.inr (by decide)) (by omega)
  obtain ⟨j,hj,ho,h₀,h₁⟩ : ∃ j, 0<j ∧ ¬2∣j ∧ 2*(5*d)≤j*e ∧ j*e≤z := by
    by_cases he' : 13*e≤z
    · exact ⟨13,by decide,by decide,by omega,by omega⟩
    exact ⟨11,by decide,by decide,by omega,by omega⟩
  have h₃ := h.row (by decide : 0<2) hj (by omega : 1<e)
    (.inr ho) (by omega)
  have h₄ := Nat.mul_le_mul h₂ (term_mono (by omega : v≤5*d))
  rw [quot] at h₄
  have h₅ := Nat.mul_le_mul h₃ (Nat.le_trans h₄ (term_mono (by omega : 2*(5*d)≤j*e)))
  rw [quot] at h₅
  have h₆ := Nat.mul_le_mul_right (a z) hh
  rw [quot] at h₆
  have h₇ : Q 2 e*Q 2 d≤b*Q 3 v := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<v))
    rw [Nat.mul_assoc,Nat.mul_assoc b,quot]
    exact Nat.le_trans h₅ (Nat.le_trans (term_mono (by omega))
      (Nat.le_trans h₆ (Nat.mul_le_mul_left _ (term_mono hv.1))))
  rw [Nat.pow_succ b 3,Nat.mul_assoc]
  rw [Nat.mul_comm (Q 2 d)] at ha
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ h₇)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_sev_first
