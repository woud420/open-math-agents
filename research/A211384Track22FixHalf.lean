import A211384Track22TriBound

/-!
# Moving a half-scale quotient past a second prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem fix_place (hp : 11≤p) (hq : 11≤q) :
    ∃ u k, 0<u ∧ 0<k ∧ ¬2∣k ∧ p≤2*u ∧ q≤2*k ∧ 4*(u*(k*2))≤3*(p*q) := by
  let u := (p+1)/2
  have hu : p≤2*u ∧ 2*u≤p+1 := by unfold u;omega
  obtain ⟨k,hk,ho,h₁,h₂⟩ := odd_above (by decide : 0<2) (by omega : 0<q)
  have hi := Nat.mul_le_mul (show 11*u≤6*p by omega) (show 11*(k*2)≤14*q by omega)
  rw [Nat.mul_mul_mul_comm 11 u 11,Nat.mul_mul_mul_comm 6 p 14] at hi
  exact ⟨u,k,by omega,hk,ho,hu.1,by omega,by omega⟩

theorem Prior.fix_place (h : Prior n) (hp : 11≤p) (hq : 11≤q) (hr : 0<r)
    (hn : 2*(p*(q*r))<n) (hc : Q 2 r≤b) :
    ∃ z, q*r≤z ∧ 4*z≤3*(p*(q*r)) ∧ Q p r*a (q*r)≤b*a z := by
  obtain ⟨u,k,hu,hk,ho,h₁,h₂,h₃⟩ := A211384Rounding.fix_place hp hq
  have hi := Nat.mul_le_mul_right r h₁
  have hj := Nat.mul_le_mul_right r h₂
  have hs := Nat.mul_le_mul_right r h₃
  rw [Nat.mul_comm 2 u,Nat.mul_assoc] at hi
  rw [Nat.mul_comm 2 k,Nat.mul_assoc] at hj
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hs
  have ha := h.row hu hk (by omega : 1<2*r) (.inr ho) (by omega)
  have hh := Nat.mul_le_mul_right (a r) hc
  rw [quot] at hh
  have hv := Nat.le_trans (term_mono hi) (Nat.le_trans (Nat.le_of_eq (quot u (2*r)).symm)
    (Nat.mul_le_mul ha hh))
  rw [←quot p r,Nat.mul_left_comm] at hv
  have hx := Nat.le_of_mul_le_mul_right
    (by rw [Nat.mul_assoc b];exact hv : Q p r*a r≤b*Q u (k*(2*r))*a r) (positive hr)
  have hw := Nat.mul_le_mul hx (term_mono hj)
  rw [Nat.mul_assoc,quot] at hw
  exact ⟨u*(k*(2*r)),Nat.le_trans hj (Nat.le_mul_of_pos_left _ hu),hs,hw⟩

end A211384Rounding
#print axioms A211384Rounding.fix_place
#print axioms A211384Rounding.Prior.fix_place
