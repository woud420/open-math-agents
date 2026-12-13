import A211384BridgeRecord

/-!
# Locating each later copy after the upper half index

When q=(p+1)/2 is prime, every divisor of p²−1 either divides
2(p−1) or is a multiple of q. In the latter case the first occurrence
of a higher power at a divisor has a rounding contribution at tq.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Research Finset Filter
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 10000000000000

theorem first_power {p q r k : ℕ} (hq : q.Prime) (hpq : p+1=2*q)
    (hp₀ : 5≤p) (hr : r.Prime) (hd : r^k ∣ a (p^2-1))
    (hp : ¬r^k ∣ a (p+1)) (h₂ : ¬r^k ∣ a (2*(p-1))) :
    ∃ t : ℕ, 3≤ t ∧ t ∣ 2*(p-1) ∧ r^k ∣ a (t*q) ∧
      (∀ j : ℕ, j ∣ 2*(p-1) → j< t → ¬r^k ∣ a (j*q)) ∧
      (modulus (t*q)).factorization r < k ∧
      k ≤ (modulus (t*q)).factorization r + copies r (t*q) ∧
      (r^(k-(modulus (t*q)).factorization r)-1)*modulus (t*q) ≤ a (t*q-1) := by
  let M := 2*(p-1)
  have hm : 0<M := by unfold M;omega
  have hsq : p^2-1=M*q := by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,hpq]
    unfold M;ring
  let S := M.divisors.filter fun i => r^k ∣ a (i*q)
  have hs : S.Nonempty := ⟨M,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl,hm.ne'⟩,by rwa [←hsq]⟩⟩
  let t := S.min' hs
  obtain ⟨ht,htr⟩ := mem_filter.mp (show t ∈ S from S.min'_mem hs)
  have htm := (Nat.mem_divisors.mp ht).1
  have ht₀ := Nat.pos_of_dvd_of_pos htm hm
  have ht₁ : 3≤ t := by
    by_contra! h
    apply hp
    apply htr.trans
    apply term_dvd
    rw [hpq]
    exact Nat.mul_dvd_mul (by interval_cases t <;> decide) dvd_rfl
  have prev (j : ℕ) (hj : j∣M) (hj' : j< t) (h : r^k∣a (j*q)) : False :=
    hj'.not_ge (Finset.min'_le S j (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hj,hm.ne'⟩,h⟩))
  have h₀ : 3≤ t*q := ht₁.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have h₁ : ∀ i ∈ (t*q).properDivisors, 0<a i := fun i hi =>
    pos i (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hi).1 (by omega))
  have hmo : modulus (t*q) ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    exact fun i hi => (h₁ i hi).ne'
  have hk : 0<k := Nat.pos_of_ne_zero (by intro h;apply hp;rw [h,pow_zero];exact one_dvd _)
  have hl : (modulus (t*q)).factorization r < k := by
    rcases lcm_attained (r:=r) h₁ with h|⟨i,hi,h⟩
    · change ((t*q).properDivisors.lcm a).factorization r < k
      rwa [h]
    change ((t*q).properDivisors.lcm a).factorization r < k
    rw [h]
    by_contra! he
    have hd' := (hr.pow_dvd_iff_le_factorization (h₁ i hi).ne').mpr he
    obtain ⟨hi₁,hi₂⟩ := Nat.mem_properDivisors.mp hi
    have hi₃ := hi₁.trans (Nat.mul_dvd_mul htm (dvd_refl q))
    by_cases hq' : q∣i
    · obtain ⟨j,hj⟩ := hq'
      rw [mul_comm] at hj
      rw [hj] at hi₃ hi₂ hd'
      exact prev j (Nat.dvd_of_mul_dvd_mul_right hq.pos hi₃) (Nat.lt_of_mul_lt_mul_right hi₂) hd'
    exact h₂ (hd'.trans (term_dvd ((hq.coprime_iff_not_dvd.mpr hq').symm.dvd_of_dvd_mul_right hi₃)))
  have hr₀ : 0<A211384LowMass.round (t*q) := Nat.succ_pos _
  have hr₁ := (hr.pow_dvd_iff_le_factorization (pos _ (by omega : 0< t*q)).ne').mp htr
  rw [show a (t*q)=A211384LowMass.round (t*q)*modulus (t*q) from recurrence _ h₀,
    Nat.factorization_mul hr₀.ne' hmo,Finsupp.add_apply,add_comm] at hr₁
  refine ⟨t,ht₁,htm,htr,prev,hl,hr₁,?_⟩
  have hl₁ := Nat.le_of_dvd hr₀ ((hr.pow_dvd_iff_le_factorization hr₀.ne').mpr
    (show k-(modulus (t*q)).factorization r≤(A211384LowMass.round (t*q)).factorization r by omega))
  unfold A211384LowMass.round at hl₁
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add.mpr hl₁)).trans (Nat.div_mul_le_self ..)

#print axioms first_power
end A211384Bridge
