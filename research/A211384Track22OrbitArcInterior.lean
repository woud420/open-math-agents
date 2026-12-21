import A211384Track22OrbitArcSquare

/-!
# A pointwise bound by the original doubling quotient throughout the half interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_arc_inside (hb : x ≤ i) (he : i ≤ y) (hk : Q 2 x=Q 2 y)
    (hw : a (2*y) < a (2*x)+a x) : Q 2 i = Q 2 x := by
  have h₁ := term_mono (Nat.mul_le_mul_left 2 hb)
  have h₂ := term_mono (Nat.mul_le_mul_left 2 he)
  have h₃ := term_mono hb
  have h₄ := term_mono he
  have h₅ := Nat.mul_le_mul_left (Q 2 x) h₃
  have h₆ := Nat.mul_le_mul_left (Q 2 y) h₄
  rw [quot] at h₅
  rw [quot,←hk] at h₆
  rcases Nat.lt_trichotomy (Q 2 i) (Q 2 x) with h|h|h
  · have := Nat.mul_le_mul_right (a i) h
    rw [Nat.succ_mul,quot] at this
    omega
  · exact h
  have := Nat.mul_le_mul_right (a i) h
  rw [Nat.succ_mul,quot] at this
  omega

theorem Prior.orbit_arc_project (h : Prior (p*p)) (hp : IsPrime p) (hj : 1<j)
    (he : p=2*j+1) (hs : a (p*p)=a (p*p-1)+1)
    (hw : a (p*(p-1))+a p=a (p*p)) (hu : Q 2 (p*j)=Q 2 (p*j+j))
    (hx : 1<x) (ho : ¬2∣u) (hl : p*j≤u*x) (hr : u*x≤p*j+j) :
    Q 2 x≤Q 2 j := by
  have hi := lt_index hp.large (by omega : 0<j)
  have hn : p*p=2*(p*j+j)+1 := by
    have h₀ : p*p=p*(2*j+1) := by rw [←he]
    rw [Nat.mul_succ,Nat.mul_left_comm p] at h₀
    omega
  have hf := h.row (by decide : 0<2) (by omega : 0<u) hx (.inr ho) (by omega)
  have h₁ := (h.orbit_arc_square hp hj he hs hw hu).1
  have h₂ : a (2*(p*j+j)) < a (2*(p*j))+a (p*j) := by
    have hv := Nat.le_mul_of_pos_right p (by omega : 0<j)
    have hh := term_mono hv
    rw [show 2*(p*j)=p*(p-1) by rw [Nat.mul_left_comm,show p-1=2*j by omega],
      show 2*(p*j+j)=p*p-1 by omega]
    omega
  rwa [orbit_arc_inside hl hr hu h₂,h₁] at hf

end A211384Rounding
#print axioms A211384Rounding.orbit_arc_inside
#print axioms A211384Rounding.Prior.orbit_arc_project
