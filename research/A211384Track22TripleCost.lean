import A211384Track22Amplify

/-!
# A modulus bound for a product of three primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem prime_two_factors (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hd : p∣q*r) : p=q ∨ p=r := by
  have hl := hp.large
  by_cases he : p∣q
  · exact .inl ((hq.factors p he).resolve_left (by omega))
  exact .inr ((hr.factors p ((hp.coprime_of_not_dvd he).dvd_of_dvd_mul_left hd)).resolve_left
    (by omega))

theorem no_three_pair (hp : IsPrime p) (hq : IsPrime q) : ¬ThreeDistinct (p*q) := by
  rintro ⟨r,s,t,hr,hs,ht,hi,hj,hk,hd,he,hf⟩
  have := prime_two_factors hr hp hq hd
  have := prime_two_factors hs hp hq he
  have := prime_two_factors ht hp hq hf
  omega

theorem AboveTwo.low_previous (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b → ¬ThreeDistinct x →
      Q 2 (x-1)≤b := by
  obtain ⟨t,ht⟩ := hg.distinct b
  refine ⟨t+3,?_⟩
  intro n x h hx hn hc hh
  apply Nat.le_of_not_lt
  intro he
  exact hh (ht n x h (by omega) hn hc (step_small (by omega) hc he))

theorem no_three_prime (hp : IsPrime p) : ¬ThreeDistinct p := by
  rintro ⟨r,s,t,hr,hs,_,hi,_,_,hd,he,_⟩
  have := (hp.factors r hd).resolve_left (by have := hr.large;omega)
  have := (hp.factors s he).resolve_left (by have := hs.large;omega)
  omega

theorem three_mod (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) :
    modulus (p*(q*r)) ∣ Q p q*Q p r*a (q*r) := by
  apply Classical.byContradiction
  intro he
  obtain ⟨s,t,hs,ht,hn⟩ := missing_modulus he
  have hl := hp.large
  have hh := hs.large
  by_cases ha : s=p
  · subst s
    have := Nat.mul_left_cancel (by omega : 0<p) ht
    exact hn (by rw [←this];exact Nat.dvd_mul_left ..)
  have hd := (hs.coprime_of_not_dvd fun hd => ha
    ((hp.factors s hd).resolve_left (by omega))).dvd_of_dvd_mul_left
      (show s∣p*(q*r) from ⟨t,ht⟩)
  rcases prime_two_factors hs hq hr hd with h₁|h₂
  · subst s
    rw [Nat.mul_left_comm p q] at ht
    have := Nat.mul_left_cancel (by omega : 0<q) ht
    apply hn
    rw [←this,←quot p r,Nat.mul_assoc]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ (divides (Nat.dvd_mul_left ..)))
      (Nat.dvd_mul_left ..)
  subst s
  rw [Nat.mul_comm q r,Nat.mul_left_comm p r] at ht
  have := Nat.mul_left_cancel (by omega : 0<r) ht
  apply hn
  rw [←this,←quot p q,Nat.mul_comm (Q p q) (Q p r),Nat.mul_assoc (Q p r)]
  exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ (divides (Nat.dvd_mul_right ..)))
    (Nat.dvd_mul_left ..)

theorem three_upper (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hm : a (p*(q*r))≤b*modulus (p*(q*r))) : Q p (q*r)≤b*(Q p q*Q p r) := by
  have hl := hp.large
  have hi := hq.large
  have hj := hr.large
  have hx := Nat.mul_pos (show 0<q by omega) (show 0<r by omega)
  apply Nat.le_of_mul_le_mul_right _ (positive hx)
  rw [quot,Nat.mul_assoc b]
  exact Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (q_pos (by omega) (by omega)) (q_pos (by omega) (by omega)))
      (positive hx)) (three_mod hp hq hr)))

end A211384Rounding
#print axioms A211384Rounding.prime_two_factors
#print axioms A211384Rounding.no_three_pair
#print axioms A211384Rounding.AboveTwo.low_previous
#print axioms A211384Rounding.no_three_prime
#print axioms A211384Rounding.three_mod
#print axioms A211384Rounding.three_upper
