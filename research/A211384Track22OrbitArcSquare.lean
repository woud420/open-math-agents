import A211384Track22OrbitArc

/-!
# Equal doubling quotients at the ends of a prime-square half interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_arc_point (hp : IsPrime p) (hj : 1<j) (he : p=2*j+1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q 2 (p*j) = Q 2 (p*j+j)) :
    Q 2 (p*j) ∣ Q 2 j ∧
    Q 2 (p*j)*(a (p*j+j)-a (p*j))=a (2*j) := by
  have h₀ : p*p-1=2*(p*j+j) := by
    have hh : p*p=p*(2*j+1) := by rw [←he]
    rw [Nat.mul_succ,Nat.mul_left_comm p] at hh
    omega
  have h₁ : 2*(p*j)=p*(p-1) := by rw [Nat.mul_left_comm,show p-1=2*j by omega]
  have h₂ := prime_step hp (by omega)
  rw [show p-1=2*j by omega] at h₂
  have h₃ : Q 2 (p*j)*(a (p*j+j)-a (p*j))=a (2*j) := by
    rw [Nat.mul_sub,hu,quot,←hu,quot,←h₀,h₁]
    omega
  have hd := Nat.dvd_sub (divides (Nat.dvd_add (Nat.dvd_mul_left j p) (Nat.dvd_refl _)))
    (divides (Nat.dvd_mul_left j p))
  obtain ⟨u,hu'⟩ := hd
  refine ⟨⟨u,?_⟩,h₃⟩
  apply Nat.eq_of_mul_eq_mul_right (positive (by omega : 0<j))
  rw [quot,←h₃,hu',Nat.mul_assoc,Nat.mul_comm u]

theorem Prior.orbit_arc_square (h : Prior (p*p)) (hp : IsPrime p) (hj : 1<j)
    (he : p=2*j+1) (hs : a (p*p)=a (p*p-1)+1)
    (hw : a (p*(p-1))+a p=a (p*p)) (hu : Q 2 (p*j)=Q 2 (p*j+j)) :
    Q 2 (p*j) = Q 2 j ∧ Q 2 (2*j) ≤ Q 2 j ∧ a (p*j+j)=a (p*j)+a j := by
  obtain ⟨hd,hh⟩ := orbit_arc_point hp hj he hs hw hu
  have hn : 2*(p*j+j)<p*p := by
    have h₀ : p*p=p*(2*j+1) := by rw [←he]
    rw [Nat.mul_succ,Nat.mul_left_comm p] at h₀
    omega
  have hi := h.row (by decide : 0<2) (by omega : 0<p) hj (.inr (by omega)) (by omega)
  have hk := Nat.le_of_dvd (q_pos (by decide : 0<2) (by omega : 0<j)) hd
  have hk' := Nat.le_antisymm hk hi
  have hg := gap (by omega : p*j≤p*j+j)
  rw [hk',←quot 2 j] at hh
  have := Nat.eq_of_mul_eq_mul_left (q_pos (by decide : 0<2) (by omega : 0<j)) hh
  exact ⟨hk',h.orbit_arc_binary hj hp he hn hk (by omega),by omega⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_arc_point
#print axioms A211384Rounding.Prior.orbit_arc_square
