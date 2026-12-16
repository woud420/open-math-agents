import A211384EvenTripleThree

/-!
# The first doubling quotient below four at twice a prime

At a first such index 2q, the possibility Q₂(q)=6 is inconsistent
with factorization of Q₄(q-1). In the remaining case 4q is a
multiple of four, so 6 divides 27a(q).
-/
namespace A211384EvenTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Prong A211384Short
set_option maxHeartbeats 2200000
set_option maxRecDepth 48000

variable {p q m k h i b T R j z : ℕ}


open A211384Edge A211384GreedyTable.Fifth
variable {t n N : ℕ}

def FirstLow (t : ℕ) : Prop :=
  155 ≤ t ∧ mult 2 t ≤ 3 ∧ ∀ i, 155 ≤ i → i < t → 4 ≤ mult 2 i

theorem FirstLow.large (hl : FirstLow t) : 2500000 < t := low_three hl.1 hl.2.1

theorem FirstLow.prev (hl : FirstLow t) : 4 ≤ mult 2 (t-1) :=
  hl.2.2 _ (by have := hl.large;omega) (by have := hl.large;omega)

theorem FirstLow.composite (hl : FirstLow t) : ¬t.Prime := by
  intro hp
  have h := (three_jump hl.1 hl.2.1 hl.prev).1
  rw [OMA.A211384.prime_increment t (by have := hl.1;omega) hp] at h
  have := hl.large
  have hx : t-1≤a (t-1) := increasing.id_le _
  omega

theorem first_below (ht : 155≤t) (hv : mult 2 t ≤ 3) :
    ∃ s, s ≤ t ∧ FirstLow s := by
  classical
  have hh : ∃ s, 155≤ s ∧ mult 2 s ≤ 3 := ⟨t,ht,hv⟩
  have hx := Nat.find_spec hh
  exact ⟨Nat.find hh,Nat.find_min' hh ⟨ht,hv⟩,hx.1,hx.2,fun i hi h =>
    le_of_not_gt fun h' => Nat.find_min hh h ⟨hi,by omega⟩⟩

theorem FirstLow.twice (hl : FirstLow (2*q)) (hq : q.Prime) (he : ¬Earlier (4*q)) :
    2^128 < q ∧ mult 2 (2*q)=3 ∧ mult 2 q=9 ∧ a (4*q)=27*a q ∧
    q%12=11 ∧ mult 2 (2*q-1)=4 ∧
    (mult 2 (q-1)=4 ∧ (mult 2 (2*q-2)=5 ∨ mult 2 (2*q-2)=6) ∨
     mult 2 (q-1)=6 ∧ mult 2 (2*q-2)=4) := by
  have hq' := hl.large
  have h₁ := hl.2.1
  have h₀ := hl.prev
  have hd := hl.2.2 (q-1) (by omega) (by omega)
  have hd' := hl.2.2 (2*q-2) (by omega) (by omega)
  have ha := (three_jump hl.1 h₁ h₀).2.1
  have hb := twice_modulus hq
  have hc := prime_multiple hq (by omega)
  have hp := Nat.mul_le_mul_right (a q) (four_eighteen (by omega : 200≤q) le_rfl he)
  rw [←mult_eq,show 4*q=2*(2*q) by omega,mult_eq 2 (2*q)] at hp
  have hp' := Nat.mul_le_mul_right (a (q-1)) (four_eighteen (by omega : 200≤q-1) (by omega) he)
  have hq₀ := OMA.A211384.prime_increment q (by omega) hq
  have hq₁ : q-1 ≤ a (q-1) := increasing.id_le _
  have hq₂ := pos _ hq.pos
  have hq₃ := mult_eq 2 q
  have hq₄ := increasing (show 2*(2*q-1)<2*(2*q) by omega)
  have hq₅ := increasing (show 2*(2*q-2)<2*(2*q-1) by omega)
  have hq₆ := increasing (show 2*(q-1)<2*q-1 by omega)
  rw [mult_eq 2 (2*q-1),mult_eq 2 (2*q)] at hq₄
  rw [mult_eq 2 (2*q-2),mult_eq 2 (2*q-1)] at hq₅
  rw [mult_eq 2 (q-1)] at hq₆
  rw [←mult_eq,show 4*(q-1)=2*(2*q-2) by omega,mult_eq 2 (2*q-2)] at hp'
  rw [show 2*q-2=2*(q-1) by omega,mult_eq 2 (q-1)] at hp' hq₅
  have hh : mult 2 (2*q)=3 := by
    by_contra! h
    have ht := mult_lower (show 0<2*q by omega) 2
    have he' := binary_descent hq (by decide : 0≤3) (by simp;omega)
      (by simp;omega) (by simp;omega)
    exact he (by simpa using he')
  rw [hh] at hp hq₄
  have hi : mult 2 q=6 ∨ mult 2 q=9 := by
    have ha₁ := Nat.le_of_mul_le_mul_right (show 6*a q ≤ mult 2 q*a q by omega) hq₂
    have ha₂ := Nat.le_of_mul_le_mul_right (show mult 2 q*a q ≤ 9*a q by omega) hq₂
    omega
  have hj := Nat.mul_le_mul_right (a (2*q-1)) h₀
  have hk := Nat.mul_le_mul_right (a (q-1)) hd
  have hr : mult 2 q=9 := by
    rcases hi with h|h
    · rw [h] at hq₃
      have hx : mult 2 (q-1)=4 := by
        by_contra! hx
        have := Nat.mul_le_mul_right (a (q-1)) (show 5 ≤ mult 2 (q-1) by omega)
        omega
      simp only [show 2*(q-1)=2*q-2 by omega,hx] at hp' hq₅
      have hy : 5 ≤ mult 2 (2*q-2) := by
        by_contra! hy
        rw [show mult 2 (2*q-2)=4 by omega] at hp'
        omega
      have := Nat.mul_le_mul_right (4*a (q-1)) hy
      omega
    exact h
  rw [hr] at hq₃
  have ht : a (4*q)=27*a q := by
    rw [show 4*q=2*(2*q) by omega,mult_eq 2 (2*q),hh,hq₃];omega
  have hx : 2^128 < q := by
    by_contra! hx
    have := forty_three (by omega) hx
    omega
  have he₁ := (show 6∣a 4 by decide).trans (term_dvd (dvd_mul_right 4 q))
  rw [ht] at he₁
  have he₂ : ¬2∣a (q-1) := by omega
  have he₃ (s : ℕ) (hs : 2∣a s) : ¬s∣q-1 := fun hi => he₂ (hs.trans (term_dvd hi))
  have he₄ : ¬3∣q-1 := he₃ 3 (by decide)
  have he₅ : ¬4∣q-1 := he₃ 4 (by decide)
  have he₆ : ¬3∣q := fun h => ((Nat.dvd_prime hq).mp h).elim (by omega) (by omega)
  have he₇ : ¬2∣q := fun h => ((Nat.dvd_prime hq).mp h).elim (by omega) (by omega)
  have he₈ : q%12=11 := by
    have := Nat.mod_lt q (by decide : 0<12)
    have := Nat.div_add_mod q 12
    interval_cases q%12 <;> omega
  have he₉ := (by decide : 2∣a 4).trans (term_dvd (show 4∣2*(q-1) by omega))
  rw [mult_eq 2 (q-1)] at he₉
  have he₁₀ := (Nat.prime_two.dvd_mul.mp he₉).resolve_right he₂
  have hg := greedy (2*q) (by omega)
  have hi' : mult 2 (2*q-1)=4 := by
    by_contra! hi'
    have := Nat.mul_le_mul_right (a (2*q-1)) (show 5 ≤ mult 2 (2*q-1) by omega)
    omega
  refine ⟨hx,hh,hr,ht,he₈,hi',?_⟩
  have hl' : mult 2 (q-1)=4 ∨ mult 2 (q-1)=6 := by
    by_contra! hl'
    have := Nat.mul_le_mul_right (a (q-1)) (show 8 ≤ mult 2 (q-1) by omega)
    omega
  rw [show 2*(q-1)=2*q-2 by omega] at hp' hq₅
  rcases hl' with h|h
  · rw [h] at hp' hq₅
    have hb' : 5 ≤ mult 2 (2*q-2) := by
      by_contra! hb'
      rw [show mult 2 (2*q-2)=4 by omega] at hp'
      omega
    by_contra! hh'
    have := Nat.mul_le_mul_right (4*a (q-1)) (show 7 ≤ mult 2 (2*q-2) by omega)
    omega
  rw [h] at hp' hq₅
  by_contra! hh'
  have := Nat.mul_le_mul_right (6*a (q-1)) (show 5 ≤ mult 2 (2*q-2) by omega)
  omega

end A211384EvenTriple
#print axioms A211384EvenTriple.first_below
#print axioms A211384EvenTriple.FirstLow.twice
