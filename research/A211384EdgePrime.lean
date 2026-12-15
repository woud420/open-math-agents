import A211384EdgePowerStep

/-!
# Edges immediately following a prime

At an edge n=2m after a prime, 3 divides m−1. The doubling quotient
at n−2 is at most three, while 24 divides 2(n−2). Thus 9 divides a(n−2),
so 9 cannot divide a(2n). Every s dividing m must have a(2s) odd and
Q₂(2s) congruent to two modulo four. Its term a(4s) has exactly one
factor of three. For a prime divisor s, Q₂(s) itself supplies that factor.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
set_option maxHeartbeats 2000000

theorem prime_nine {m : ℕ} (hm : 13≤ m) (hp : (2*m-1).Prime)
    (ha : a (2*m)=2*a (2*m-1)+1) (hw : mult 2 (2*m-1)=3) :
    m%6=1 ∧ (mult 2 (2*m-2)=2 ∨ mult 2 (2*m-2)=3) ∧
      9∣a (2*m-2) ∧ a (2*m)%18=3 := by
  obtain ⟨h₀,h₁,_⟩ := half_facts hm ha
  have h₂ : ¬3∣2*m-1 := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have h₃ : m%6=1 := by
    have hx : m=6*(m/6)+m%6 := (Nat.div_add_mod m 6).symm
    have hj : m%6<6 := Nat.mod_lt _ (by decide)
    interval_cases m%6 <;> omega
  have h₄ := OMA.A211384.prime_increment (2*m-1) (by omega) hp
  rw [show 2*m-1-1=2*m-2 by omega] at h₄
  have h₅ := increasing (show 2*(2*m-2)<2*(2*m-1) by omega)
  rw [mult_eq 2 (2*m-2),mult_eq 2 (2*m-1),hw] at h₅
  have h₆ := mult_lower (show 0<2*m-2 by omega) 2
  have h₇ : mult 2 (2*m-2)≤3 := by
    by_contra! h
    have h₈ := Nat.mul_le_mul_right (a (2*m-2)) (show 4≤ mult 2 (2*m-2) by omega)
    have h₉ : 4≤a (2*m-2) := (show 4≤2*m-2 by omega).trans (increasing.id_le _)
    omega
  have h₈ := (show 27∣a 24 by decide +kernel).trans
    (term_dvd (show 24∣2*(2*m-2) by omega))
  rw [mult_eq 2 (2*m-2)] at h₈
  have h₉ : 9∣a (2*m-2) := by
    rcases (show mult 2 (2*m-2)=2 ∨ mult 2 (2*m-2)=3 by omega) with h|h <;>
      rw [h] at h₈ <;> omega
  exact ⟨h₃,by omega,h₉,by omega⟩

theorem prime_restriction {m s : ℕ} (hm : 13≤ m) (hp : (2*m-1).Prime)
    (ha : a (2*m)=2*a (2*m-1)+1) (hw : mult 2 (2*m-1)=3)
    (hv : mult 2 (2*m)=2) (hs : s∣m) :
    ¬2∣a (2*s) ∧ 3∣a (2*s) ∧ ¬9∣a (4*s) ∧
      mult 2 (2*s)%4=2 ∧ ¬3∣mult 2 (2*s) ∧
      (s.Prime → 3∣mult 2 s ∧ ¬9∣mult 2 s) := by
  have h₀ := (prime_nine hm hp ha hw).2.2.2
  have h₁ := (half_facts hm ha).2.2.2.1 s hs
  have h₂ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 s))
  have h₃ := term_dvd (Nat.mul_dvd_mul_left 4 hs)
  rw [show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),hv] at h₃
  have h₄ : ¬9∣a (4*s) := fun h => (show ¬9∣2*a (2*m) by omega) (h.trans h₃)
  have h₅ : ¬4∣a (4*s) := fun h => (show ¬4∣2*a (2*m) by omega) (h.trans h₃)
  have h₆ := (show 2∣a 4 by decide).trans (term_dvd (dvd_mul_right 4 s))
  have h₇ : a (4*s)=mult 2 (2*s)*a (2*s) := by
    rw [show 4*s=2*(2*s) by omega];exact mult_eq ..
  have h₈ : 2∣mult 2 (2*s) := (Nat.prime_two.dvd_mul.mp
    (by rwa [←h₇] : 2∣mult 2 (2*s)*a (2*s))).resolve_right h₁
  have h₉ : ¬4∣mult 2 (2*s) := fun h => h₅ (by rw [h₇];exact dvd_mul_of_dvd_left h _)
  refine ⟨h₁,h₂,h₄,by omega,fun h => h₄ (by rw [h₇];exact Nat.mul_dvd_mul h h₂),?_⟩
  intro hr
  have h₁₀ : 3≤ s := by
    have h₁₁ := hr.two_le
    have h₁₂ := (half_facts hm ha).1
    by_contra! h;rw [show s=2 by omega] at hs;omega
  refine ⟨prime_multiple hr h₁₀,?_⟩
  intro h
  apply h₄
  rw [h₇,mult_eq 2 s]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _

#print axioms prime_nine
#print axioms prime_restriction
end A211384Edge
