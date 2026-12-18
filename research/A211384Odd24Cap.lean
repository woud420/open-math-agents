import A211384Odd24Triple

namespace A211384Odd24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

open A211384Tri A211384Odd22
variable {s : ℕ}
variable {K L H U V X Y Z B D j : ℕ}

theorem jump_size (hu : Bad (2*d)) (hp : q.Prime) (hd : 2*d-1=3*q)
    (hr : mult 2 (d-1)< mult 2 d) :
    mult 2 d≤ mult 2 (d-1)+3 ∧ ¬4∣a q ∧
    (2∣a q → q%12=11 ∧ mult 2 d=mult 2 (d-1)+1 ∧
      mult 2 d+a d≤2*a q+2 ∧ mult 2 d<a q) := by
  have hn : 5000000<2*d := lt_of_not_ge fun h => bounded _ h hu
  have h₀ := A211384Odd23.rise_bound hu (by omega) hr
  have h₁ := A211384Odd23.modulus Nat.prime_three hp
  rw [show a 3=4 by decide] at h₁
  rw [hd] at h₀
  have h₂ := increasing (by omega : q<d-2)
  have h₃ := increasing (by omega : d-2<d-1)
  have h₄ := increasing (by omega : d-1<d)
  have h₅ := OMA.A211384.prime_increment q (by omega) hp
  have h₆ := semi_upper Nat.prime_three hp
  rw [show a 3=4 by decide] at h₆
  have h₇ : 0<a q := pos _ hp.pos
  have h₈ := Nat.le_mul_of_pos_left (a d) (Nat.sub_pos_of_lt hr)
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have := Nat.mul_le_mul_right (a d) (show 4≤ mult 2 d-mult 2 (d-1) by omega)
    omega
  · intro h
    have := Nat.le_of_dvd h₇ (h₆.trans (Nat.lcm_dvd h dvd_rfl))
    omega
  intro ht
  have h₉ := Nat.le_of_dvd (Nat.mul_pos (by decide : 0<2) h₇)
    (h₆.trans (Nat.lcm_dvd (by omega : 4∣2*a q) (dvd_mul_left ..)))
  have h₁₀ := Nat.mul_le_mul_left (mult 2 (d-1)) (by omega : 1≤a d-a (d-1))
  rw [mul_one] at h₁₀
  have h₁₁ : mult 2 d=mult 2 (d-1)+1 := by
    by_contra! h
    have := Nat.mul_le_mul_right (a d) (show 2≤ mult 2 d-mult 2 (d-1) by omega)
    omega
  have h₁₂ : ¬4∣q-1 := fun h => by have := four_even h;omega
  have h₁₃ : ¬3∣q-1 := fun h => by have := (by decide : 2∣a 3).trans (term_dvd h);omega
  have h₁₄ : ¬3∣q := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₁₅ : q%12<12 := Nat.mod_lt _ (by decide)
  exact ⟨by interval_cases hx : q%12 <;> omega,h₁₁,by omega,by omega⟩

end A211384Odd24
#print axioms A211384Odd24.jump_size
