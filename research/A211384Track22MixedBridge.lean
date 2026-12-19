import A211384Track22MixedSupport

/-!
# Compressing a single sevenfold quotient and a pair of them through a low interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.mixed_single (h : Prior n) (hx : 1000≤x) (hy : 14*x≤y)
    (hn : 2*y<n) (hc : Q 2 x≤b) (hf : Q 2 y≤b) :
    Q 7 x≤b^2*Q 3 ((y+2)/3) := by
  obtain ⟨d,⟨v,i,h₁,h₂,hi,ho,rfl⟩,h₃,h₄⟩ := fb_start hx hy
  let u := (y+2)/3
  have hu : y≤3*u ∧ 3*u≤y+2 := by unfold u;omega
  have ha := h.fb_four (by omega) h₁ h₂ hi ho (by omega) hc
  have hb := h.fo_compress (by omega : 1<i*v) (by decide : 0<4) (by decide : 0<1)
    (.inr (by decide)) (by rw [Nat.one_mul];omega : u≤1*(i*v)) (by omega)
    hu.1 hn hf
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans ha (Nat.mul_le_mul_left _ hb)

theorem Prior.mixed_double (h : Prior n) (hz : 1000≤z) (hn : 20*z<n)
    (hf : Q 2 (7*z)≤b) (hl : 15*z+15≤3*d) (hu : 2*d≤13*z) :
    Q 2 ((z+1)/2)^2≤b*Q 3 d := by
  let u := (z+1)/2
  have ht : z≤2*u ∧ 2*u≤z+1 := by unfold u;omega
  obtain ⟨i,j,hi,hj,ho,hp,ha,hb,hc,hd⟩ :
      ∃ i j : Nat, 0<i ∧ 0<j ∧ ¬2∣i ∧ ¬2∣j ∧ i*u≤7*z ∧ 7*z≤j*u ∧
        d≤i*u ∧ 2*(j*u)≤3*d := by
    exact ⟨13,15,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  have hh := h.straddle (by omega) hi hj ho hp ha hb (by omega) hf
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
  rw [Nat.pow_two,Nat.mul_assoc b,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hc))
    (Nat.le_trans hh (Nat.mul_le_mul_left _ (term_mono hd)))

end A211384Rounding
#print axioms A211384Rounding.Prior.mixed_single
#print axioms A211384Rounding.Prior.mixed_double
