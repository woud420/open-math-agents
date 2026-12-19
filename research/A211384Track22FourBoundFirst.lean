import A211384Track22FourBoundSquare

/-!
# Compressing the first deletion through two larger ones
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_start (hx : 1000≤x) (hy : 14*x≤y) :
    ∃ d, FbFit x d ∧ y≤3*d ∧ 2*d≤y := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<6*x) (by omega : 0<y)
  rw [Nat.mul_left_comm i 6] at h₁ h₂
  have hk := Nat.mul_le_mul_left i hx
  rw [Nat.mul_comm i 1000] at hk
  have ht : 71*(i*x)≤20*y := by
    by_cases hs : i≤3
    · have := Nat.mul_le_mul_right x hs
      omega
    have := Nat.mul_le_mul_right x (by omega : 5≤i)
    omega
  obtain ⟨d,_,hd,hd'⟩ := ceil_mul (by omega : 0<3*i) (by omega : 0<y)
  rw [Nat.mul_comm d,Nat.mul_assoc] at hd hd'
  let e := max d ((7*x+3)/4)
  have hh : 7*x≤4*((7*x+3)/4) ∧ 4*((7*x+3)/4)≤7*x+3 := by omega
  have h₃ := Nat.mul_le_mul_left i hh.2
  rw [Nat.mul_left_comm i 4,Nat.mul_add,Nat.mul_left_comm i 7,Nat.mul_comm i 3] at h₃
  have h₄ : d≤2*x := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_le_mul_left i (show 2*x+1≤d by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at this
    omega
  refine ⟨i*e,⟨e,i,by unfold e;omega,by unfold e;omega,hi,ho,rfl⟩,?_,?_⟩
  · exact Nat.le_trans hd (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_max_left ..)))
  unfold e
  by_cases he : d≤(7*x+3)/4
  · rw [Nat.max_eq_right he]
    omega
  rw [Nat.max_eq_left (by omega)]
  omega

theorem Prior.fb_first (h : Prior n) (hx : 1000≤x) (hy : 14*x≤y) (hz : 2*y≤z)
    (hn : 14*z<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b) :
    Q 7 x≤b^3*Q 2 ((z+1)/2) := by
  obtain ⟨d,⟨v,i,h₁,h₂,hi,ho,rfl⟩,h₃,h₄⟩ := fb_start hx hy
  let u := (y+2)/3
  have hu : y≤3*u ∧ 3*u≤y+2 := by unfold u;omega
  have ha := h.fb_four (by omega) h₁ h₂ hi ho (by omega) hc
  have hb := h.fo_compress (by omega : 1<i*v) (by decide : 0<4) (by decide : 0<1)
    (.inr (by decide)) (by rw [Nat.one_mul];omega : u≤1*(i*v)) (by omega)
    hu.1 (by omega) hf
  obtain ⟨j,hj,h₅,h₆⟩ := ceil_mul (by omega : 0<2*u) (by omega : 0<z)
  rw [Nat.mul_left_comm j 2] at h₅ h₆
  have h₇ : 3*(j*u)≤2*z := by
    by_cases he : j≤3
    · have := Nat.mul_le_mul_right u he
      omega
    have := Nat.mul_le_mul_right u (by omega : 4≤j)
    omega
  have hh := h.fo_compress (by omega : 1<u) (by decide : 0<3) hj (.inl (by decide))
    (by omega : (z+1)/2≤j*u) h₇ (by omega : z≤2*((z+1)/2)) (by omega) hg
  rw [Nat.pow_succ',Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans hb (Nat.mul_le_mul_left _ hh)))

end A211384Rounding
#print axioms A211384Rounding.fb_start
#print axioms A211384Rounding.Prior.fb_first
