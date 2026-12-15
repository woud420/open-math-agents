import A211384EdgePrime

/-!
# A second proper divisor supplies a large surviving factor

If 2m−1 is prime and both edge equations hold, every maximal proper divisor
s of m has a(4s) < a(m−1) < M(m) Q₂(m).
Even after removing a(2s) from the lcm of the doubled proper divisors,
the remainder exceeds Q₂(2s) and is coprime to six.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
set_option maxHeartbeats 2000000

def pool (m : ℕ) := m.properDivisors.lcm fun s => a (2*s)

theorem pool_eq {m : ℕ} (_hm : 3≤ m) : pool m=M m*carry 2 m := by
  have h₀ := (scaled_dvd (n:=m) (k:=2) (by decide)).mp (dvd_refl _)
  apply Nat.dvd_antisymm (Finset.lcm_dvd h₀)
  have h₁ (s : ℕ) (hs : s∈m.properDivisors) : a (2*s)∣pool m :=
    Finset.dvd_lcm (f:=fun i => a (2*i)) hs
  have h₂ : M m∣pool m := Finset.lcm_dvd fun i hi =>
    (term_dvd (dvd_mul_left i 2)).trans (h₁ i hi)
  obtain ⟨b,hb⟩ := h₂
  change M m * carry 2 m ∣ pool m
  rw [hb]
  exact Nat.mul_dvd_mul_left _ ((scaled_dvd (by decide)).mpr (by rw [←hb];exact h₁))

theorem small_proper {m s : ℕ} (hm : 13≤ m)
    (ha : a (2*m)=2*a (2*m-1)+1) (hs : s∈m.properDivisors) : 4*s≤ m-1 := by
  obtain ⟨⟨q,hq⟩,hl⟩ := Nat.mem_properDivisors.mp hs
  obtain ⟨h₀,h₁,_⟩ := half_facts hm ha
  have h₂ : 5≤q := by
    have h₃ : 1<q := by
      by_contra! h;interval_cases q <;> simp at hq <;> omega
    have h₄ : q∣m := ⟨s,by rwa [mul_comm]⟩
    by_contra! h
    interval_cases q <;> omega
  have h₃ := Nat.mul_le_mul_left s h₂
  have h₄ := Nat.pos_of_mem_properDivisors hs
  omega

theorem prime_pressure {m : ℕ} (hm : 13≤ m) (hp : (2*m-1).Prime)
    (ha : a (2*m)=2*a (2*m-1)+1) (hM : a (2*m)=M (2*m)) :
    mult 2 m<2*mult 2 (m-1) ∧ a (m-1)+1< mult 2 m*M m ∧
      a m/M m ≤ mult 2 m ∧ a (m-1)+1<pool m := by
  have h₀ := OMA.A211384.prime_increment (2*m-1) (by omega) hp
  have h₁ := increasing (show m-1< m by omega)
  rw [show 2*m-1-1=2*(m-1) by omega,mult_eq 2 (m-1)] at h₀
  rw [mult_eq 2 m] at ha
  have h₂ : mult 2 m<2*mult 2 (m-1) := by
    by_contra! h
    have h₃ := Nat.mul_le_mul_right (a (m-1)) h
    have h₄ := Nat.mul_le_mul_left (mult 2 m) (show a (m-1)+1≤a m by omega)
    have h₅ := (half_facts hm (by rw [mult_eq];exact ha)).2.2.1
    have h₆ := Nat.mul_le_mul_right (a (m-1))
      (show 2*mult 2 (m-1)+1≤ mult 2 m by omega)
    have h₇ : 4≤a (m-1) := (show 4≤ m-1 by omega).trans (increasing.id_le _)
    rw [add_mul,one_mul,mul_assoc 2] at h₆
    rw [mul_add,mul_one] at h₄
    omega
  rw [←mult_eq] at ha
  have h₃ := ((half_margin hm ha).resolve_left (by omega)).2
  refine ⟨h₂,h₃,?_,?_⟩
  · have h₄ := greedy m (by omega)
    have h₅ := Nat.div_mul_cancel (modulus_dvd (show 3≤ m by omega))
    by_contra! h
    have h₆ := Nat.mul_le_mul_right (M m) (show mult 2 m+1≤a m/M m by omega)
    rw [add_mul,one_mul] at h₆
    omega
  rw [pool_eq (by omega),mul_comm]
  have h₄ : 0<carry 2 m := Nat.pos_of_dvd_of_pos
    ((dvd_mul_left (carry 2 m) (M m)).trans (at_dilation (by decide)))
    (modulus_pos (by omega))
  exact h₃.trans_le (Nat.mul_le_mul_right _ (Nat.le_of_dvd h₄ (odd_step (by omega) hM)))

theorem exchange_size {m s : ℕ} (hm : 13≤ m) (hp : (2*m-1).Prime)
    (ha : a (2*m)=2*a (2*m-1)+1) (hM : a (2*m)=M (2*m))
    (hw : mult 2 (2*m-1)=3) (hv : mult 2 (2*m)=2)
    (hs : s∈m.properDivisors) :
    ∃ b, pool m=a (2*s)*b ∧ mult 2 (2*s)<b ∧ ¬2∣b ∧ ¬3∣b := by
  have h₀ := (prime_pressure hm hp ha hM).2.2.2
  have h₁ := increasing.monotone (small_proper hm ha hs)
  have h₂ : a (2*s)∣pool m := Finset.dvd_lcm (f:=fun i => a (2*i)) hs
  obtain ⟨b,hb⟩ := h₂
  have h₃ : mult 2 (2*s)<b := by
    apply Nat.lt_of_mul_lt_mul_right (show mult 2 (2*s)*a (2*s)<b*a (2*s) from ?_)
    rw [←mult_eq,show 2*(2*s)=4*s by omega,mul_comm b,←hb]
    omega
  have h₄ : pool m∣a (2*m) := Finset.lcm_dvd fun d hd =>
    term_dvd (Nat.mul_dvd_mul_left 2 (Nat.mem_properDivisors.mp hd).1)
  have h₅ := (prime_nine hm hp ha hw).2.2.2
  have h₆ := (prime_restriction hm hp ha hw hv (Nat.mem_properDivisors.mp hs).1).2.1
  rw [hb] at h₄
  refine ⟨b,hb,h₃,fun h => ?_,fun h => ?_⟩
  · have := (dvd_mul_of_dvd_right h (a (2*s))).trans h₄;omega
  have := (Nat.mul_dvd_mul h₆ h).trans h₄
  omega

#print axioms prime_pressure
#print axioms exchange_size
end A211384Edge
