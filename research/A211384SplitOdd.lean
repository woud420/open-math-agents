import A211384SplitHalf

/-!
# Odd divisors of the normalized predecessor

For p=2q−1 with both primes, q≥5, one has 6∣q−1.
If E=a(q) is coprime to V, cancellation forces E∣K.
The next rounding then gives a(p+1)=Y+3E, so V has
an odd divisor at least 1+a(q−1)/3.
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

theorem pair_six {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₅ : 5≤q)
    (he : p+1=2*q) :
    12∣a (q-1) ∧ a q=a (q-1)+1 := by
  have h₀ : ¬3∣p := fun h => (hp.eq_one_or_self_of_dvd _ h).elim (by decide) (by omega)
  have h₁ : ¬3∣q := fun h => (hq.eq_one_or_self_of_dvd _ h).elim (by decide) (by omega)
  obtain ⟨k,hk⟩ := hq.odd_of_ne_two (by omega)
  have h₂ : 6∣q-1 := by
    have h₃ : k≠3*(k/3)+1 := fun h => h₁ ⟨2*(k/3)+1,by omega⟩
    have h₄ : k≠3*(k/3)+2 := fun h => h₀ ⟨4*(k/3)+3,by omega⟩
    exact ⟨k/3,by omega⟩
  exact ⟨(show 12∣a 6 by decide).trans (term_dvd h₂),OMA.A211384.prime_increment _ (by omega) hq⟩

theorem pair_round {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₅ : 5≤q)
    (he : p+1=2*q) :
    3*a q∣a (p+1) ∧ a (p+1)≤a p+3*a q := by
  obtain ⟨h₀,h₁⟩ := pair_six hp hq hq₅ he
  have h₂ := term_dvd (show q∣p+1 by rw [he];exact dvd_mul_left ..)
  have h₃ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣p+1 from ⟨q,he⟩))
  have h₄ : Nat.Coprime 3 (a q) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  refine ⟨h₄.mul_dvd_of_dvd_of_dvd h₃ h₂,?_⟩
  have h₅ := (gap_divisors (show 0<q by omega) (W:=3) (by
    intro r hr
    rw [hq.primeFactors,Finset.mem_singleton] at hr
    subst r
    rw [gapDivisor,if_neg (by omega : q≠2),Nat.div_self hq.pos,mul_one]
    decide)).2
  rw [←he] at h₅
  have h₆ := Nat.le_of_dvd (Nat.mul_pos (by decide : 0<3) (pos _ hq.pos))
    (h₅.trans (Nat.lcm_dvd (dvd_mul_left ..) (dvd_mul_right ..)))
  refine le_trans ?_ (Nat.add_le_add_left h₆ (a p))
  rw [recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem odd_structure {p q V : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₅ : 5≤q)
    (he : p+1=2*q) (hv : a (p^2-1)=a (p-1)*V) (hc : (a q).Coprime V) :
    a (p+1)=a (p-1)+3*a q ∧
    ∃ u, u∣V ∧ u%4=1 ∧ a (q-1)+3≤3*u ∧
      a (p-1)+3*a q=3*a q*u ∧ a (q-1)∣3*(u-1) := by
  have hx := OMA.A211384.prime_increment p (by omega) hp
  obtain ⟨h₀,h₁⟩ := pair_six hp hq hq₅ he
  obtain ⟨h₂,h₃⟩ := pair_round hp hq hq₅ he
  have h₄ := increasing (Nat.lt_succ_self p)
  have h₅ := term_dvd (show p+1∣p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  rw [hv] at h₅
  have h₆ : a q∣a (p-1) :=
    hc.dvd_of_dvd_mul_right ((dvd_mul_left (a q) 3).trans (h₂.trans h₅))
  have h₇ : (a q).Coprime (a (q-1)) := by rw [h₁,Nat.coprime_self_add_left];simp
  have h₈ := term_dvd (show q-1∣p-1 from ⟨2,by omega⟩)
  obtain ⟨t,ht⟩ := h₇.mul_dvd_of_dvd_of_dvd h₆ h₈
  have ht₀ := Nat.pos_of_mul_pos_left (show 0<a q*a (q-1)*t by
    rw [←ht];exact pos _ (by omega))
  obtain ⟨b,hb⟩ := dvd_mul_of_dvd_left h₀ t
  have ht' : a (p-1)=3*a q*(4*b) := by
    rw [ht,mul_assoc,hb];ring
  have h₉ := Nat.dvd_sub h₂ (show 3*a q∣a (p-1) from ⟨_,ht'⟩)
  change a p<a (p+1) at h₄
  have h₁₁ : a (p+1)=a (p-1)+3*a q := by
    obtain ⟨s,hs⟩ := h₉
    have hs₀ : s<2 := Nat.lt_of_mul_lt_mul_left
      (show 3*a q*s<3*a q*2 by have := pos _ hq.pos;omega)
    interval_cases s <;> omega
  refine ⟨h₁₁,4*b+1,?_,by omega,?_⟩
  · rw [h₁₁,ht',←Nat.mul_succ,mul_assoc (3*a q) (4*b)] at h₅
    have h₁₂ := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (by decide) (pos _ hq.pos)) h₅
    exact (show (4*b+1).Coprime (4*b) by rw [Nat.coprime_self_add_left];simp).dvd_of_dvd_mul_left h₁₂
  have := Nat.le_mul_of_pos_right (a (q-1)) ht₀
  refine ⟨by omega,by rw [ht',Nat.mul_succ],t,by omega⟩

theorem no_two_power {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₅ : 5≤q)
    (he : p+1=2*q) : a (p^2-1) ≠ a (p-1)*2^e := by
  intro hv
  obtain ⟨h₀,h₁⟩ := pair_six hp hq hq₅ he
  have hc : (a q).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  obtain ⟨_,u,h₂,h₃,h₄,_,_⟩ := odd_structure hp hq hq₅ he hv (hc.pow_right e)
  have hu : u.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have := (hu.pow_right e).eq_one_of_dvd h₂
  have := pos (q-1) (by omega)
  omega

#print axioms odd_structure
#print axioms no_two_power
end A211384Split
