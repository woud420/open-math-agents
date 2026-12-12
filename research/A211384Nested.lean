import A211384Descent

/-!
# Factoring the exponent of a prime-power unit step in A211384

When a smaller unit step occurs at d dividing n, and d−1 divides n−1,
its exponent divides the final exponent. For a proper even power of an
odd prime the descended square supplies a strict intermediate step.
-/

namespace A211384Nested
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix

theorem power {d n : ℕ} (hlt : d < n) (hdiv : d ∣ n)
    (hprev : d-1 ∣ n-1) (hu : a d = a (d-1)+1)
    (hn : IsPrimePow (a n)) (hv : a n = a (n-1)+1) :
    ∃ m : ℕ, 2 ≤ m ∧ a n = (a d)^m := by
  obtain ⟨r,s,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hn
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp (show a d ∣ r^s by
    rw [he]; exact term_dvd hdiv)
  have hm : r^t-1 ∣ r^s-1 := by
    rw [← ht,he,hu,hv,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact term_dvd hprev
  have hg := Nat.gcd_eq_left_iff_dvd.mpr hm
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  have h1 := Nat.one_le_pow t r hr.pos
  have h2 := Nat.one_le_pow (t.gcd s) r hr.pos
  have htd := Nat.gcd_eq_left_iff_dvd.mp
    ((Nat.pow_right_injective hr.two_le) (show r^(t.gcd s)=r^t by omega))
  have ha := increasing hlt
  rw [ht,← he] at ha
  have hts := (Nat.pow_lt_pow_iff_right hr.one_lt).mp ha
  obtain ⟨m,hm⟩ := htd
  refine ⟨m,?_,by rw [← he,ht,← pow_mul,hm]⟩
  by_contra! h
  have := Nat.mul_le_mul_left t (show m≤1 by omega)
  rw [mul_one] at this
  omega

theorem through_square {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hlt : p^2 < n) (hd : p^2 ∣ n) (hd' : p^2-1 ∣ n-1)
    (hn : IsPrimePow (a n)) (hu : a n = a (n-1)+1) :
    500 < p ∧ ∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧
      a (p^2) = (a p)^u ∧ a n = (a (p^2))^v ∧ a n = (a p)^(u*v) := by
  obtain ⟨hp',_,_,h₁,h₂⟩ := A211384Descent.earlier hp hp3 hd hd' hn hu
  obtain ⟨u,hu',he⟩ := A211384OddSquare.exact_power hp hp3 h₁ h₂
  obtain ⟨v,hv,hv'⟩ := power hlt hd hd' h₂ hn hu
  exact ⟨hp',u,v,hu',hv,he,hv',by rw [pow_mul,← he,← hv']⟩

theorem not_prime {p k s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 < k)
    (hn : IsPrimePow (a (p^(2*k)))) (hu : a (p^(2*k)) = a (p^(2*k)-1)+1)
    (he : a (p^(2*k)) = (a p)^s) : ¬ s.Prime := by
  obtain ⟨_,u,v,hu',hv,_,_,hm⟩ := through_square hp hp3
    (Nat.pow_lt_pow_right hp.one_lt (by omega : 2 < 2*k))
    (pow_dvd_pow p (by omega : 2 ≤ 2*k))
    (Nat.pow_sub_one_dvd_pow_sub_one p (dvd_mul_right 2 k)) hn hu
  have ha : 2 ≤ a p := hp.two_le.trans (increasing.id_le p)
  have hs := Nat.pow_right_injective ha (he.symm.trans hm)
  intro h
  have hdiv := (Nat.dvd_prime h).mp (show u ∣ s from ⟨v,hs⟩)
  have : u < u*v := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < v by omega) (show 0 < u by omega)
  omega

end A211384Nested
