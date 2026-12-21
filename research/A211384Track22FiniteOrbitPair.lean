import A211384Track22FiniteOrbitExponent

/-!
# Pairing two binary deletions at six times their common base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_pair_room (hr : 32≤r) (hs : 32≤s) :
    ∃ i j, 0< i ∧ 0<j ∧ ¬2∣i ∧ 2*r≤6*i ∧ 2*s≤6*j ∧ 6*i*j<r*s := by
  let i := 2*((r+3)/6)+1
  let j := (s+2)/3
  have h₀ : 5*i≤2*r := by dsimp [i];omega
  have h₁ : 5*j≤2*s := by dsimp [j];omega
  have h₂ := Nat.mul_le_mul h₀ h₁
  rw [show 5*i*(5*j)=25*(i*j) by ring,show 2*r*(2*s)=4*(r*s) by ring] at h₂
  have hp := Nat.mul_pos (by omega : 0<r) (by omega : 0<s)
  refine ⟨i,j,by dsimp [i];omega,by dsimp [j];omega,by dsimp [i];omega,
    by dsimp [i];omega,by dsimp [j];omega,?_⟩
  rw [Nat.mul_assoc]
  omega

theorem Prior.orbit_pair (h : Prior n) (hr : 32≤r) (hs : 32≤s) (hx : 0<x)
    (he : r*s*x=z) (hn : z≤n) :
    Nat.lcm (a (2*(r*x))) (a (2*(s*x))) ≤ a (z-1)*Q 3 (2*x) := by
  obtain ⟨i,j,hi,hj,ho,h₁,h₂,h₃⟩ := orbit_pair_room hr hs
  have h₄ : i*(j*(6*x))<z :=
    lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right h₃ hx) he)
  have h₅ := h.product hi hj (by omega : 1<6*x) (.inl ho) (lt_of_lt_of_le h₄ hn)
  have h₆ := term_mono (show 2*(r*x)≤ i*(6*x) by
    rw [Nat.mul_left_comm i,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h₁)
  have h₇ := term_mono (show 2*(s*x)≤j*(6*x) by
    rw [Nat.mul_left_comm j,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h₂)
  have h₈ := le_trans (Nat.mul_le_mul h₆ h₇) (le_trans h₅
    (Nat.mul_le_mul_right _ (term_mono (show i*(j*(6*x))≤z-1 by omega))))
  have h₉ : a (2*x)∣Nat.gcd (a (2*(r*x))) (a (2*(s*x))) :=
    Nat.dvd_gcd (divides (by rw [Nat.mul_left_comm 2 r];exact Nat.dvd_mul_left ..))
      (divides (by rw [Nat.mul_left_comm 2 s];exact Nat.dvd_mul_left ..))
  apply Nat.le_of_mul_le_mul_left _ (positive (by omega : 0<2*x))
  refine le_trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (positive (by positivity))) h₉)) ?_
  rw [Nat.gcd_mul_lcm,Nat.mul_left_comm (a (2*x)),Nat.mul_comm (a (2*x)),quot,
    ←Nat.mul_assoc 3]
  exact h₈

end A211384Rounding
#print axioms A211384Rounding.orbit_pair_room
#print axioms A211384Rounding.Prior.orbit_pair
