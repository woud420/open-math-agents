import A211384Track20FloorPower

/-!
# A prime power doubling quotient forces a composite half and excludes equal total rise
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {b : ℕ}

theorem drop_only (hu : Bad (2*d)) (hp : p.Prime)
    (hi : 2*d-1=p^2) (hr : r.Prime) (hs : a (2*d-1)=r^k)
    (hq : q.Prime) (hl : mult 2 (d-1)=q^b) :
    ¬d.Prime ∧ mult 2 (d-1)≤a (d-1) ∧
      A211384Direct22.rise d≠ mult 2 (d-1) ∧
      (mult 2 d< mult 2 (d-1) ∨ 2*mult 2 d≤A211384Direct22.rise d) := by
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have h₀ := floor_power hd hu hp hi hr hs hq hl
  have h₁ : A211384Direct22.rise d≠mult 2 (d-1) := by
    intro ht
    have h₂ := (A211384Direct22.data (by omega) hu).2.2.2
    rw [ht,hl] at h₂
    have h₃ := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
      (Nat.prime_three.dvd_of_dvd_pow h₂)
    exact no_three_power hd hu hp hi hr hs (e:=b) (by rw [ht,hl,h₃])
  have h₄ := increasing (show d-1<d by omega)
  refine ⟨?_,h₀,h₁,?_⟩
  · intro hn
    obtain ⟨h₅,h₆,_⟩ := A211384Direct22.prime_half (by omega) hu hn
      (half_control (by omega) hr hs) (h₀.trans h₄.le)
    exact h₁ (h₅.trans h₆.symm)
  have h₅ := nonincrease (by omega) hr hs hu
  rcases h₅.eq_or_lt with he|he
  · right
    have h₆ := (A211384Direct22.data (by omega) hu).1
    rw [A211384Direct22.prior_eq hu,mult_eq 2 (d-1),←he] at h₆
    have h₇ := Nat.mul_le_mul_left (mult 2 d) (show a (d-1)+1≤a d by omega)
    rw [mul_add,mul_one] at h₇
    have h₈ : mult 2 d∣A211384Direct22.rise d :=
      (Nat.dvd_add_right (dvd_mul_right ..)).mp (h₆.symm ▸ dvd_mul_right ..)
    have := Nat.le_of_dvd (show 0<A211384Direct22.rise d-mult 2 d by omega)
      (Nat.dvd_sub h₈ dvd_rfl)
    omega
  exact .inl he

theorem prime_half_exclusion (hu : Bad (2*d)) (hp : p.Prime)
    (hi : 2*d-1=p^2) (hr : r.Prime) (hs : a (2*d-1)=r^k)
    (hd : d.Prime) (hq : q.Prime) : mult 2 (d-1)≠q^b :=
  fun hl => (drop_only hu hp hi hr hs hq hl).1 hd

end A211384Track20
#print axioms A211384Track20.drop_only
#print axioms A211384Track20.prime_half_exclusion
