import A211384GreedyRiseEdge
import A211384DropSplit

/-!
# The odd half of a doubled edge

At n=2m with a(n)=M(n)=2a(n−1)+1, the doubling quotient T at m
is odd. Comparing the increments at m and 2m−1 forces one of two
different large moduli. The lower one can also be bounded using
the lcm of the doubled proper divisors of m.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
set_option maxHeartbeats 2000000

theorem half_facts {m : ℕ} (_hm : 13≤ m)
    (ha : a (2*m)=2*a (2*m-1)+1) :
    ¬2∣m ∧ ¬3∣m ∧ ¬2∣mult 2 m ∧ (∀ s, s∣m → ¬2∣a (2*s)) ∧
      (∀ s, s∣2*m-1 → ¬3∣a s) := by
  have ht : ¬2∣a (2*m) := by omega
  have h₀ (s : ℕ) (hs : s∣m) : ¬2∣a (2*s) :=
    fun h => ht (h.trans (term_dvd (Nat.mul_dvd_mul_left 2 hs)))
  have h₁ := (show 3∣a 2 from by decide).trans (term_dvd (dvd_mul_right 2 m))
  have h₂ : ¬3∣a (2*m-1) := by omega
  exact ⟨fun h => h₀ 2 h (by decide),fun h => h₀ 3 h (by decide),
    fun h => ht (by rw [mult_eq];exact dvd_mul_of_dvd_left h _),h₀,
    fun s hs h => h₂ (h.trans (term_dvd hs))⟩

theorem half_margin {m : ℕ} (hm : 13≤ m)
    (ha : a (2*m)=2*a (2*m-1)+1) :
    (2*mult 2 (m-1)< mult 2 m ∧ a m<2*M (2*m-1)+1) ∨
    (mult 2 m<2*mult 2 (m-1) ∧ a (m-1)+1< mult 2 m*M m) := by
  have ht := (half_facts hm ha).2.2.1
  have h₀ := increasing (show 2*(m-1)<2*m-1 by omega)
  have h₁ := increasing (show m-1< m by omega)
  have h₂ := greedy m (by omega)
  have h₃ := greedy (2*m-1) (by omega)
  rw [show 2*m-1-1=2*(m-1) by omega] at h₃
  rw [mult_eq 2 (m-1)] at h₀ h₃
  rw [mult_eq 2 m] at ha
  rcases lt_or_ge (2*mult 2 (m-1)) (mult 2 m) with h|h
  · left
    refine ⟨h,?_⟩
    have h₄ := Nat.mul_le_mul_right (a m) (show 2*mult 2 (m-1)+1≤ mult 2 m by omega)
    have h₅ := Nat.mul_lt_mul_of_pos_left h₁
      (show 0< mult 2 (m-1) from lt_of_lt_of_le (by decide : 0<2) (mult_lower (by omega) _))
    rw [add_mul,one_mul,mul_assoc 2] at h₄
    omega
  right
  have h₄ : mult 2 m<2*mult 2 (m-1) := by omega
  have h₅ := Nat.mul_le_mul_right (a (m-1)) (show mult 2 m+1≤2*mult 2 (m-1) by omega)
  have h₆ := Nat.mul_le_mul_left (mult 2 m) (show a m≤a (m-1)+M m by omega)
  rw [add_mul,one_mul,mul_assoc 2] at h₅
  rw [mul_add] at h₆
  exact ⟨h₄,by omega⟩

theorem twice_cofactors {m b : ℕ} (hm : 0< m) (hb : a m∣b)
    (hs : ∀ s ∈ m.properDivisors, a (2*s)∣b) : M (2*m)∣b := by
  apply from_cofactors (by omega)
  intro p hp
  obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases h : p=2
  · subst p
    rwa [Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have h₀ := (hr.dvd_mul.mp hd).resolve_left
    (fun h' => h (((Nat.dvd_prime Nat.prime_two).mp h').resolve_left hr.ne_one))
  rw [Nat.mul_div_assoc _ h₀]
  exact hs _ (Nat.mem_properDivisors.mpr
    ⟨Nat.div_dvd_of_dvd h₀,Nat.div_lt_self hm hr.one_lt⟩)

theorem odd_step {m : ℕ} (hm : 3≤ m) (hM : a (2*m)=M (2*m)) :
    mult 2 m ∣ carry 2 m := by
  have ht := (scaled_dvd (n:=m) (k:=2) (by decide)).mp (dvd_refl _)
  have h := twice_cofactors (by omega : 0< m) (dvd_mul_right (a m) (carry 2 m))
    (fun s hs => (ht s hs).trans (Nat.mul_dvd_mul_right (modulus_dvd hm) _))
  rw [←hM,mult_eq 2 m,mul_comm (a m)] at h
  exact Nat.dvd_of_mul_dvd_mul_right (pos _ (by omega)) h

#print axioms half_margin
#print axioms odd_step
end A211384Edge
