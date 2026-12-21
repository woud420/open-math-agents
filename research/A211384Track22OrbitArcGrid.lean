import A211384Track22OrbitArcMirror

/-!
# A square-root interval of low doubling quotients around a prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_grid (h : Prior (p*p)) (hp : IsPrime p) (hj : 1<j)
    (he : p=2*j+1) (hs : a (p*p)=a (p*p-1)+1)
    (hw : a (p*(p-1))+a p=a (p*p)) (hu : Q 2 (p*j)=Q 2 (p*j+j))
    (h₀ : 4∣x) (h₁ : x ≤ p+r) (h₂ : p ≤ x+r) (h₃ : r*r≤p) (hx : 1<x) :
    Q 2 x≤Q 2 j := by
  obtain ⟨z,hz⟩ := h₀
  have hr : r≤p := by
    by_cases hh : r=0
    · omega
    have := Nat.le_mul_of_pos_left r (by omega : 0<r)
    omega
  have hx' : x < 2*p := by omega
  by_cases hh : x≤p
  · let s := j-2*z
    have h₄ : j-s=2*z ∧ s<j ∧ 2*s+1≤r := by unfold s;omega
    have h₅ := Nat.mul_le_mul h₄.2.2 h₄.2.2
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_add,Nat.mul_one,
      Nat.mul_left_comm s 2] at h₅
    have h₆ := (h.orbit_arc_mirror hp hj he hs hw hu h₄.2.1 (by rw [Nat.mul_succ];omega)).2 (by omega)
    rwa [show 2*(j-s)=x by omega] at h₆
  let s := 2*z-j-1
  have h₄ : j+1+s=2*z ∧ s<j ∧ 2*s+1≤r := by unfold s;omega
  have h₅ := Nat.mul_le_mul h₄.2.2 h₄.2.2
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_add,Nat.mul_one,
    Nat.mul_left_comm s 2] at h₅
  have h₆ := (h.orbit_arc_mirror hp hj he hs hw hu h₄.2.1 (by rw [Nat.mul_succ];omega)).1 (by omega)
  rwa [show 2*(j+1+s)=x by omega] at h₆

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_grid
