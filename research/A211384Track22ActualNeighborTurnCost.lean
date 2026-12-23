import A211384Track22ActualNeighborTurn

/-!
# Combining the two upper residues on either side of a drop
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem joint_gap_factor (hx : p*x ≤ y) (hd : u ∣ a y)
    (hw : u ∣ a y-a (p*x)+Q p x*(a (x-1)+1)) :
    u ∣ (a x-(a (x-1)+1))*Q p x := by
  have hv := Nat.dvd_sub hd hw
  have hl := term_mono hx
  rw [Nat.mul_comm _ (Q p x),Nat.mul_sub (Q p x),quot]
  rwa [show a y-(a y-a (p*x)+Q p x*(a (x-1)+1)) =
    a (p*x)-Q p x*(a (x-1)+1) by omega] at hv

theorem joint_unit_iff (hx : 1 < x) (hp : 0 < p) (hy : p*x ≤ y) (hz : p*x ≤ z)
    (hu : u ∣ a y) (hv : v ∣ a z) (hc : Nat.Coprime u v)
    (hw : (a x-a (x-1)-1)*Q p x < u*v) :
    a x=a (x-1)+1 ↔
      u ∣ a y-a (p*x)+Q p x*(a (x-1)+1) ∧
      v ∣ a z-a (p*x)+Q p x*(a (x-1)+1) := by
  constructor
  · intro hj
    rw [←hj,quot,Nat.sub_add_cancel (term_mono hy),Nat.sub_add_cancel (term_mono hz)]
    exact ⟨hu,hv⟩
  rintro ⟨h₁,h₂⟩
  have hd := hc.mul_dvd_of_dvd_of_dvd (joint_gap_factor hy hu h₁) (joint_gap_factor hz hv h₂)
  have hh := gap (by omega : x-1 ≤ x)
  by_contra! he
  rw [Nat.sub_sub] at hw
  exact hw.not_ge (Nat.le_of_dvd (Nat.mul_pos (by omega) (q_pos hp (by omega))) hd)

theorem upper_coprime (he : 2 ∣ u) (hl : 2 ≤ u) : Nat.Coprime (u+1) (u-1) := by
  have hd := Nat.dvd_sub (Nat.gcd_dvd_left (u+1) (u-1)) (Nat.gcd_dvd_right ..)
  rw [show u+1-(u-1)=2 by omega] at hd
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
  · exact h
  have hh := Nat.gcd_dvd_left (u+1) (u-1)
  rw [h] at hh
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.joint_gap_factor
#print axioms A211384Rounding.LastFall.joint_unit_iff
#print axioms A211384Rounding.LastFall.upper_coprime
