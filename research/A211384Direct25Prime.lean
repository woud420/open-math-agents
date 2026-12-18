import A211384Direct24Pair

/-!
# Prime previous multiplier at a bad double with total rise L
-/
namespace A211384Direct25
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23 A211384Direct24

theorem prime_case (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (he : ¬Earlier (2*d)) (ht : rise d=mult 2 (d-1))
    (hp : (mult 2 (d-1)).Prime) :
    mult 2 (d-1)=3 ∧ rise d=3 ∧ mult 2 d=2 ∧
    2*a d=3*a (d-1)+3 ∧ 3∣d ∧ a (d-1)%8=7 ∧
    a (2*d-1)=3*a (d-1)+2 ∧ a (2*d-1)%24=23 := by
  obtain ⟨h₀,_,_,h₁⟩ := data (by omega) hu
  rw [ht] at h₁
  have hl := (Nat.dvd_prime hp).mp h₁
  have h₂ : mult 2 (d-1)=3 := by omega
  have h₃ := mult_lower (show 0<d by omega) 2
  obtain ⟨s,hs,h₄,_,_⟩ := positive hd hn hu he (by omega)
  have h₅ : mult 2 d=2 := by omega
  rw [prior_eq hu,mult_eq 2 (d-1),ht,h₂,h₅] at h₀
  have h₆ := hu.2.2.2.2
  rw [mult_eq 2 d,h₅] at h₆
  have h₇ : ¬3∣d-1 := by
    intro hh
    have := (show 4∣a 3 by decide).trans (term_dvd hh)
    omega
  have h₈ : ¬3∣2*d-1 := by
    intro hh
    have := (show 4∣a 3 by decide).trans (term_dvd hh)
    omega
  have h₉ : 3∣d := by
    have := Nat.div_add_mod d 3
    have := Nat.mod_lt d (show 0<3 by decide)
    interval_cases d%3 <;> omega
  have h₁₀ := (show 4∣a 3 by decide).trans (term_dvd h₉)
  refine ⟨h₂,by omega,h₅,by omega,h₉,?_,by omega,?_⟩ <;> omega

theorem prime_descent (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (hp : mult 2 (d-1)=3) (hj : M (2*d-1)+1 < 3+anchor d 3)
    (hx : ¬3∣d ∨ a (d-1)%8≠7 ∨ mult 2 d≠2) : Earlier (2*d) := by
  by_contra he
  have h₀ := upper (by omega) hu hj
  have h₁ := (data (by omega) hu).2.1
  obtain ⟨_,_,_,_,_,_,_,_⟩ := prime_case hd hn hu he (by omega) (by rw [hp];decide)
  omega

end A211384Direct25
#print axioms A211384Direct25.prime_descent
#print axioms A211384Direct25.prime_case
