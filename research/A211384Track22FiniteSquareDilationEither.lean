import A211384Track22FiniteSquareDilationProper

/-!
# Removing the twin exception at the cost of one square-root reduction
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


theorem DilationSmall.weaken (hc : DilationSmall k H b)
    (h₀ : 3≤d) (h₁ : a 40≤d) (h₂ : d≤b) : DilationSmall k H d :=
  ⟨hc.depth,hc.bits,hc.room,h₀,h₁,Nat.le_trans (Nat.pow_le_pow_left h₂ _) hc.cap⟩

def DilationLocation (x y : ℕ) :=
  x-4<y ∨ ∃ u, x-4<u ∧ u≤x ∧ (u+1=(y+1)^2 ∨ u+1=(y+2)^2)

theorem DilationSmall.either (hc : DilationSmall k H (b^16)) (h : Prior n)
    (hr : 3≤b) (ht : a 40≤b)
    (hx : 2*(2*dilationStart k H^2+4)^2+4≤x) (hn : 2*x<n) (hb : Q 2 x≤b) :
    ∃ y, DilationLocation x y ∧ y≤x ∧ b*a (y-1)<a y ∧ a y=modulus y ∧
      Q 2 y≤b^16 ∧ ThreeDistinct y ∧ JointSparse y := by
  have h₁ := Nat.le_pow (a:=2*dilationStart k H^2+4) (by decide : 0<2)
  have h₂ : b≤b^4 := Nat.le_pow (by decide)
  have h₃ : b^4≤b^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₄ : b*b^3=b^4 := (Nat.pow_succ' ..).symm
  have h₅ : b^4*(b^4)^3=b^16 := by rw [←Nat.pow_succ',←Nat.pow_mul]
  have hd : DilationSmall k H (b*b^3) := by
    rw [h₄]
    exact hc.weaken (by omega) (by omega) h₃
  obtain ⟨u,hu,hu',_,hj,hm,hq,hd',_,_⟩ := hd.reset h (by omega) (by omega) hn hb
  rw [h₄] at hq
  by_cases hs : JointSparse u
  · exact ⟨u,.inl hu,hu',hj,hm,Nat.le_trans hq h₃,hd',hs⟩
  have he : DilationSmall k H (b^4*(b^4)^3) := by rw [h₅];exact hc
  obtain ⟨y,hy,h₆,⟨h₇,h₈,h₉,h₁₀,_⟩,h₁₁⟩ :=
    he.nested_sparse h (by omega) le_rfl (by omega) (by omega) hq hs
  rw [h₅] at h₉
  exact ⟨y,.inr ⟨u,hu,hu',hy⟩,by omega,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h₂) h₇,h₈,h₉,h₁₀,h₁₁⟩

end A211384Rounding
#print axioms A211384Rounding.DilationSmall.either
