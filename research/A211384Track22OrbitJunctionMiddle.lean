import A211384Track22OrbitJunctionStrict

/-!
# The intermediate doubling quotient is determined without an upper growth assumption
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_middle {L U : Nat} (hj : 0<j) (hx : x=t*j) (hl : x≤ i)
    (hh : i≤d) (he : L=Q 2 x) (hf : L=Q 2 d) (hg : L*(a d-a x)=U+1)
    (hu : U*a j≤a x) (ht : 1<t) (hb : 1<j) :
    Q 2 i=L := by
  have hy := lt_index ht hj
  have hw := above hb
  have ha := gap (by omega : j≤x)
  have hp : 0<U := by
    apply Nat.lt_of_not_ge
    intro hm
    have hh' := orbit_junction_two (by omega : 0<d)
    have ho := Nat.le_mul_of_pos_right L (by
      by_cases hv : a d-a x=0
      · rw [hv,Nat.mul_zero] at hg
        omega
      omega : 0<a d-a x)
    omega
  have hu' := Nat.mul_le_mul_left U (by omega : 3≤a j)
  have hk : U+1<a x := by omega
  have h₀ : L*a x=a (2*x) := by rw [he,quot]
  have h₁ : L*a d=a (2*d) := by rw [hf,quot]
  have h₂ := term_mono (Nat.mul_le_mul_left 2 hl)
  have h₃ := term_mono (Nat.mul_le_mul_left 2 hh)
  have h₄ := term_mono hl
  have h₅ := term_mono hh
  rw [Nat.mul_sub,h₁,h₀] at hg
  have h₆ := Nat.mul_le_mul_left L h₄
  have h₇ := Nat.mul_le_mul_left L h₅
  rw [h₀] at h₆
  rw [h₁] at h₇
  rcases Nat.lt_trichotomy (Q 2 i) L with h|h|h
  · have := Nat.mul_le_mul_right (a i) h
    rw [Nat.succ_mul,quot] at this
    omega
  · exact h
  have := Nat.mul_le_mul_right (a i) h
  rw [Nat.succ_mul,quot] at this
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_middle
