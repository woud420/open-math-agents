import A211384Track22OrbitJunctionMod

/-!
# A prime half index requires an earlier residue or a strict decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_junction_prime (hj : 1<j) (hq : IsPrime q) (hr : 3≤q)
    (he : q=2*j+1) (hl : d=3*j+2) (hs : a (2*d)=a (2*d-1)+1)
    (hu : Q 2 (3*j)≤Q 2 d) (hv : Q 3 q≤Q 3 (q-1))
    (hm : Q 3 (q-1)≤a (q-1)) (ha : a d=a (3*j)+3) (hd : IsPrime d)
    (ht : Q 2 j≤Q 2 (3*j)) :
    a j%3=2 ∧ Q 2 j%12=3 ∧ Q 3 j+1=3*Q 2 j ∧ Q 3 j%12=8 ∧
      Q 2 (d-1)=Q 2 j ∧ a (d-1)%4=2 ∧ a (2*(d-1))%4=2 := by
  obtain ⟨h₀,h₁,h₂,w,hw,h₃,h₄,_⟩ := orbit_junction_recover (by omega) hq hr he hl hs hu hv hm
  have ht' := Nat.le_mul_of_pos_left (Q 2 d) hw
  have hh : Q 2 j=Q 2 d := by omega
  have hp := q_pos (by decide : 0<2) (by omega : 0<d)
  have hw' : w=1 := Nat.eq_of_mul_eq_mul_right hp (by rw [←h₃,Nat.one_mul,hh])
  rw [hw',Nat.one_mul] at h₄
  have h₅ := orbit_junction_mod hq hr he hl hs
  have h₆ := orbit_junction_four hq hr (by rw [h₁,show q-1=2*j by omega])
  obtain ⟨h₇,h₈⟩ := orbit_junction_mod_half hd (by omega) hl ha
  have h₉ := orbit_junction_middle (t:=3) (x:=3*j) (i:=d-1) (by omega) rfl
    (by omega) (by omega) h₀.symm rfl h₂ (by rw [←h₄,quot];exact Nat.le_refl _) (by decide) hj
  rw [show a d-a (3*j)=3 by omega] at h₂
  have h₁₀ := divides (Nat.dvd_mul_right 3 j)
  rw [show a 3=4 by decide] at h₁₀
  have h₁₁ := h₇
  rw [←quot 3 j,Nat.mul_mod,show Q 3 j%3=2 by omega] at h₁₁
  have h₁₂ := divides (Nat.dvd_mul_right 2 d)
  rw [show a 2=3 by decide,←quot 2 d,Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,
    show a d%3=1 by omega,Nat.mul_one,Nat.mod_mod] at h₁₂
  have h₁₃ : a (2*(d-1))%4=2 := by
    rw [←quot 2 (d-1),Nat.mul_mod,show Q 2 (d-1)%4=3 by omega,
      show a (d-1)%4=2 by omega]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_junction_prime
