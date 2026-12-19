import A211384Track22OffsetLSeventeenBound

/-!
# The first deletion when the largest prime dominates the middle two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem off_seventeen_small_fit (hw : 10000≤w) (hy : 35*w≤y) :
    ∃ i d, 0<i ∧ 17*w≤9*d ∧ 2*d≤5*w+2 ∧ y≤5*(i*d) ∧ 9*(i*d)≤2*y := by
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<25*w) (by omega : 0<2*y)
  rw [Nat.mul_left_comm i 25] at h₁ h₂
  obtain ⟨u,_,h₃,h₄⟩ := ceil_mul (by omega : 0<5*i) (by omega : 0<y)
  rw [Nat.mul_comm u,Nat.mul_assoc] at h₃ h₄
  have h₅ := Nat.mul_le_mul_left i hw
  rw [Nat.mul_comm i 10000] at h₅
  have h₆ : 2*u≤5*w+2 := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_left i (Nat.le_of_lt he)
    rw [Nat.mul_add,Nat.mul_left_comm i 5,Nat.mul_comm i 2,Nat.mul_left_comm i 2] at this
    omega
  let v := (17*w+8)/9
  have hv : 17*w≤9*v ∧ 9*v≤17*w+8 := by unfold v;omega
  have h₇ := Nat.mul_le_mul_left i hv.2
  rw [Nat.mul_add,Nat.mul_left_comm i 9,Nat.mul_left_comm i 17,Nat.mul_comm i 8] at h₇
  by_cases he : v≤u
  · exact ⟨i,u,hi,by omega,h₆,h₃,by omega⟩
  have := Nat.mul_le_mul_left i (by omega : u≤v)
  exact ⟨i,v,hi,hv.1,by omega,by omega,by omega⟩

theorem Prior.off_seventeen_small_start (h : Prior n) (hx : 2≤x) (hi : 1<i)
    (hw : 36*x≤w) (hu : 10000*i≤w) (hy : 35*w≤y) (hz : 6*y≤z) (hn : 2*z<n)
    (hc : Q 2 x≤b) (hf : Q 2 w≤b) (hg : Q 2 (17*w)≤b)
    (hh : Q 2 y≤b) (hj : Q 2 z≤b) :
    Q 17 x*Q 2 i≤b^5*Q 3 ((z+2)/3) := by
  let u := (w+12)/13
  have hu' : w≤13*u ∧ 13*u≤w+12 := by unfold u;omega
  obtain ⟨k,v,hk,h₁,h₂,h₃,h₄⟩ := off_seventeen_small_fit (by omega) hy
  have ha := h.off_seventeen_tiny hx hi hw (by omega) (by omega) hc hf
  have hb := h.fo_compress (by omega : 1<u) (by decide : 0<13) (by decide : 0<33)
    (.inl (by decide)) (by omega : v≤33*u) (by omega) h₁ (by omega) hg
  have hd := h.fo_compress (by omega : 1<v) (by decide : 0<9) hk (.inl (by decide))
    (Nat.le_refl _) h₄ h₃ (by omega) hh
  obtain ⟨j,hj',h₅,h₆⟩ := ceil_mul (by omega : 0<3*(k*v)) (by omega : 0<z)
  rw [Nat.mul_left_comm j 3] at h₅ h₆
  have he := h.fo_compress (by omega : 1<k*v) (by decide : 0<5) hj' (.inl (by decide))
    (by omega : (z+2)/3≤j*(k*v)) (by omega) (by omega : z≤3*((z+2)/3)) hn hj
  have ha' := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hb
    (Nat.mul_le_mul_left _ (Nat.le_trans hd (Nat.mul_le_mul_left _ he)))))
  rw [←Nat.mul_assoc (b^2) b,←Nat.pow_succ,←Nat.mul_assoc (b^3) b,
    ←Nat.pow_succ,←Nat.mul_assoc,←Nat.pow_succ] at ha'
  exact ha'

end A211384Rounding
#print axioms A211384Rounding.off_seventeen_small_fit
#print axioms A211384Rounding.Prior.off_seventeen_small_start
