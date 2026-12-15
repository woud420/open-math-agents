import A211384ProngThree

/-!
# A gap equation at successive doubling quotients four and six
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem four_six {r : ℕ} (hr : r.Prime) (hl : 14≤r)
    (hv : mult 2 (2*r)=2) (hw : 2 < mult 2 (2*r-1))
    (hk : mult 2 r=6) (hL : mult 2 (r-1)=4) :
    let x := a (2*r-1)-a (2*(r-1))
    let y := a (4*r-1)-a (4*r-2)
    let z := a (4*r)-a (4*r-1)
    mult 2 (2*r-1)=3 ∧ 0<x ∧ 0<y ∧ 0<z ∧
      3*x+y+z=12 ∧ x≤3 ∧
      (3∣2*r-1 → 4∣x) ∧ (3∣4*r-1 → 4∣z) := by
  intro x y z
  obtain ⟨_,_,_,hA,_⟩ := twice_prime hr (by omega) hv hw
  rw [hk] at hA
  have h₀ := OMA.A211384.prime_increment r (by omega) hr
  have h₁ := mult_eq 2 (r-1)
  rw [hL] at h₁
  have h₂ := increasing (show 2*(r-1)<2*r-1 by omega)
  have h₃ := increasing (show 4*r-2<4*r-1 by omega)
  have h₄ := increasing (show 4*r-1<4*r by omega)
  have h₅ : mult 2 (2*r-1)=3 := by
    by_contra! h
    have h₆ := Nat.mul_le_mul_right (a (2*r-1)) (show 4 ≤ mult 2 (2*r-1) by omega)
    rw [←mult_eq,show 2*(2*r-1)=4*r-2 by omega] at h₆
    have h₇ : r-1≤a (r-1) := increasing.id_le (r-1)
    omega
  have h₆ := mult_eq 2 (2*r-1)
  rw [h₅,show 2*(2*r-1)=4*r-2 by omega] at h₆
  have h₇ : 4∣a (2*(r-1)) := by rw [h₁];exact dvd_mul_right ..
  have h₈ : 4∣a (4*r) := by rw [hA]; exact dvd_mul_of_dvd_left (by decide) _
  refine ⟨h₅, Nat.sub_pos_of_lt h₂,Nat.sub_pos_of_lt h₃,Nat.sub_pos_of_lt h₄,?_,?_,?_,?_⟩
  · unfold x y z; omega
  · unfold x;omega
  · intro h
    exact Nat.dvd_sub ((by decide : 4∣a 3).trans (term_dvd h)) h₇
  · intro h
    exact Nat.dvd_sub h₈ ((by decide : 4∣a 3).trans (term_dvd h))

#print axioms four_six
end A211384Prong
