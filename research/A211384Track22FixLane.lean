import A211384Track22FixLast

/-!
# Moving a compressed doubling quotient to each later interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fix_lane (ht : 1000≤t) (hy : 9*t≤y) (hu : y≤2*(p*t)) :
    ∃ j u, 0<j ∧ ¬2∣j ∧ t≤2*u ∧ 100*u≤64*t ∧ y≤j*u ∧ j*u≤y+4*p := by
  obtain ⟨j,hj,ho,h₁,h₂⟩ := odd_above (by omega : 0<3*t) (by omega : 0<5*y)
  rw [Nat.mul_left_comm] at h₁ h₂
  have hd : j≤4*p := Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc];omega :
    j*t≤4*p*t) (by omega)
  obtain ⟨u,_,hu',hv⟩ := ceil_mul hj (by omega : 0<y)
  rw [Nat.mul_comm u] at hu' hv
  have hh := Nat.mul_le_mul_left j ht
  rw [Nat.mul_comm j 1000] at hh
  refine ⟨j,u,hj,ho,?_,?_,hu',by omega⟩
  · apply Nat.le_of_mul_le_mul_left _ hj
    rw [Nat.mul_left_comm j 2]
    omega
  apply Nat.le_of_mul_le_mul_left _ hj
  rw [Nat.mul_left_comm j 100,Nat.mul_left_comm j 64]
  omega

theorem Prior.fix_lane_step (h : Prior n) (hd : 1<d) (hx : 5*d≤x)
    (ht : 1000*x≤t) (hy : 9*t≤y) (hu : 2*(y+8*p)≤2*(p*t))
    (hn : 2*(p*t)<n) (hc : Q 2 x≤b) (hf : Q 2 t≤b) :
    ∃ w, y≤w ∧ w+8*p≤2*(y+8*p) ∧ Q 2 d^2*a y≤b^2*a w := by
  obtain ⟨z,hz,hz',hs⟩ := h.fix_low_cube hd hx (by omega) hc
  obtain ⟨j,u,hj,ho,h₁,h₂,h₃,h₄⟩ :=
    fix_lane (by omega : 1000≤t) hy (p:=p) (by omega)
  obtain ⟨i,hi,h₅,h₆⟩ := ceil_mul (by omega : 0<z) (by omega : 0<u)
  have ha := h.scale threePrime hz hi (.inl (by decide)) (by omega)
  have hb := h.scale twoPrime (by omega : 1<u) hj (.inr ho) (by omega)
  have hh := Nat.mul_le_mul ha (term_mono h₅)
  rw [quot] at hh
  have hi' := Nat.mul_le_mul_right (a t) hf
  rw [quot] at hi'
  have hh' : Q 3 z≤b*Q 2 u := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<u))
    rw [Nat.mul_assoc,quot]
    exact Nat.le_trans hh (Nat.le_trans (term_mono (by omega : 3*(i*z)≤2*t))
      (Nat.le_trans hi' (Nat.mul_le_mul_left _ (term_mono h₁))))
  have hv := Nat.le_trans hs (Nat.mul_le_mul_left b
    (Nat.le_trans hh' (Nat.mul_le_mul_left _ hb)))
  have hw := Nat.mul_le_mul hv (term_mono h₃)
  rw [←Nat.mul_assoc b,←Nat.pow_two,Nat.mul_assoc (b^2),quot] at hw
  exact ⟨2*(j*u),by omega,by omega,hw⟩

end A211384Rounding
#print axioms A211384Rounding.fix_lane
#print axioms A211384Rounding.Prior.fix_lane_step
