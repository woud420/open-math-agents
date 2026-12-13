import A211384MillionPrefix
import A211384MillionBound
import A211384Even

/-! # Half-index exclusion and the exponent floor using six divisors of 990990 -/

namespace A211384Million
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxRecDepth 24000

theorem no_prime {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11) (hu : p ≤ 1000000) :
    a p ≠ 4^j := by
  intro he
  have hl := A211384Stream.prime_lower hp hr he
  have hj := exponent hp.two_le hu he
  have hj0 : 0 < j := lt_of_lt_of_le (by decide : 0 < 230) (A211384Floor.exponent hp hr he)
  let b := (p-1)/2
  have hbl : 250000 < b := by unfold b; omega
  have hbu : b ≤ 500000 := by unfold b; omega
  have hd : a b ∣ 4^j-1 := by
    rw [← he,OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel]
    exact term_dvd ⟨2,by unfold b; omega⟩
  have hodd : a b % 2 ≠ 0 := by
    intro ht
    have := (Nat.dvd_of_mod_eq_zero ht).trans hd
    have ht' : 2 ∣ 4^j := (by decide : 2 ∣ 4).trans (dvd_pow_self _ hj0.ne')
    have := Nat.one_le_pow j 4 (by decide)
    omega
  have hrun := ((prefix_exact b (by omega) hbu).2 (by omega)).1
  have hpt : prime p = true := prime_passes hp (by omega)
  have heq : 2*b+1 = p := by unfold b; omega
  have hmod : b%6 = 5 := by unfold b; omega
  simp [passes,hmod,heq,hpt,hodd,show ¬ b ≤ 250000 by omega] at hrun
  exact A211384Stride.sound hrun hj0 (by omega)
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hd).symm

theorem prime_lower {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11) (he : a p = 4^j) :
    1000151 ≤ p := by
  by_contra! hlt
  have hl : 1000000 < p := lt_of_not_ge (fun h => no_prime hp hr h he)
  have ht : ∀ i : Fin 12, Nat.gcd (1000007+12*i.val) (Nat.factorial 1001) ≠ 1 := by
    decide +kernel
  let i := (p-1000007)/12
  have hi : i < 12 := by unfold i; omega
  have h := ht ⟨i,hi⟩
  change Nat.gcd (1000007+12*i) (Nat.factorial 1001) ≠ 1 at h
  rw [show 1000007+12*i=p by unfold i; omega] at h
  exact h (hp.coprime_iff_not_dvd.mpr (fun hh => (hp.dvd_factorial.mp hh).not_gt
    (by omega))).gcd_eq_one

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

private def combined (u v w x y z : ℕ) : ℕ :=
  Nat.lcm u (Nat.lcm v (Nat.lcm w (Nat.lcm x (Nat.lcm y z))))

private theorem jump : 4^450 < a 990990 := by
  have h : 4^450 < combined (lookup 495495) (lookup 330330) (lookup 198198)
      (lookup 141570) (lookup 90090) (lookup 76230) := by decide +kernel
  rw [lookup_exact 495495 (by decide) (by decide),
      lookup_exact 330330 (by decide) (by decide),
      lookup_exact 198198 (by decide) (by decide),
      lookup_exact 141570 (by decide) (by decide),
      lookup_exact 90090 (by decide) (by decide),
      lookup_exact 76230 (by decide) (by decide)] at h
  refine h.trans_le (Nat.le_of_dvd (A211384Research.positive _ (by decide)) ?_)
  unfold combined
  exact Nat.lcm_dvd (term_dvd (by decide)) (Nat.lcm_dvd (term_dvd (by decide))
    (Nat.lcm_dvd (term_dvd (by decide)) (Nat.lcm_dvd (term_dvd (by decide))
      (Nat.lcm_dvd (term_dvd (by decide)) (term_dvd (by decide))))))

theorem floor {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11) (he : a p = 4^j) :
    451 ≤ j := by
  have h := prime_lower hp hr he
  have hl := jump.trans (A211384Prefix.increasing (show 990990 < p by omega))
  rw [he] at hl
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (4:ℕ))).mp hl

theorem even_lower {n : ℕ} (hn : 26 ≤ n) (hc : ¬ n.Prime)
    (hu : a n = a (n-1)+1) (h2 : 2 ∣ a n) (hp : IsPrimePow (a n)) : 3000906068403 ≤ n := by
  have ho : ¬ 2 ∣ n := fun h => by have := A211384Prefix.even_index h hp; omega
  by_cases h3 : 3 ∣ n
  · exact A211384Research.index_lower (B:=1000151)
      (fun _ hq hr hl _ he => hl.not_ge (prime_lower hq hr he)) hn h3 ho hu hp
  obtain ⟨r,k,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hp
  rw [← he] at h2
  have hr2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp (Nat.prime_two.dvd_of_dvd_pow h2)
  subst r
  exact (show 3000906068403 ≤ 500111^3 by decide).trans
    (A211384Even.cube (by omega) hc h3 hu he.symm)

end A211384Million
