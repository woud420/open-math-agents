import A211384Track22FourOddTwoCosts

/-!
# Bounding the least prime for arbitrary multiplicities on three prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

set_option exponentiation.threshold 3000

def FoSupported (p q r x : Nat) :=
  ∀ s, IsPrime s → s∣x → s=p ∨ s=q ∨ s=r

theorem fo_odd (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (ho : 3≤p) (hi : p<q) (hj : q<r) (he : FoSupported p q r x) :
    ¬2∣p*(q*(r*x)) := by
  intro hd
  have ha := (twoPrime.coprime_of_not_dvd (odd_prime_not_even hp ho)).dvd_of_dvd_mul_left hd
  have hb := (twoPrime.coprime_of_not_dvd (odd_prime_not_even hq (by omega))).dvd_of_dvd_mul_left ha
  have hc := (twoPrime.coprime_of_not_dvd (odd_prime_not_even hr (by omega))).dvd_of_dvd_mul_left hb
  have := he 2 twoPrime hc
  omega

theorem AboveTwo.fo_three_least (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p q r x, Prior n → IsPrime p → IsPrime q → IsPrime r →
      p<q → q<r → 0<x → FoSupported p q r x → 2*(p*(q*(r*x)))<n →
      Q 2 (p*(q*(r*x)))≤b → a (p*(q*(r*x)))≤c*modulus (p*(q*(r*x))) → p<w := by
  obtain ⟨u,hu⟩ := hg.triples.isolated (b+c)
  obtain ⟨v,hv⟩ := hg.triples.high ((b+c)^2500)
  refine ⟨max (u+v+10) (2^608028),?_⟩
  intro n p q r x h hp hq hr hi hj hx he hn hc hm
  apply Nat.lt_of_not_ge
  intro hh
  obtain ⟨ht,hl⟩ := Nat.max_le.mp hh
  have h₁ := Nat.le_mul_of_pos_right q hx
  have h₂ := Nat.le_mul_of_pos_right r hx
  have h₃ := Nat.le_mul_of_pos_left (r*x) (by omega : 0<p)
  have h₄ := Nat.le_mul_of_pos_left (r*x) (by omega : 0<q)
  have h₅ := Nat.le_mul_of_pos_left (q*(r*x)) (by omega : 0<p)
  have h₆ := Nat.mul_le_mul_right (r*x) (by omega : p+1≤q)
  rw [Nat.add_mul,Nat.one_mul] at h₆
  have h₇ := Nat.mul_le_mul_left p (Nat.mul_le_mul_right x (Nat.le_of_lt hj))
  have ho := fo_odd hp hq hr (by omega) hi hj he
  have ha := Nat.le_trans (h.odd_divisor (by omega : 1<p*(r*x)) ho
    (by rw [Nat.mul_left_comm p q];exact Nat.dvd_mul_left ..) hn) hc
  have hb := Nat.le_trans (h.odd_divisor (by omega : 1<q*(r*x)) ho
    (Nat.dvd_mul_left ..) hn) hc
  have hk : 2*(p*(r*x))≤q*(r*x) := Nat.le_of_not_lt fun he =>
    hu n _ _ h (by omega) (by omega) (Nat.le_of_lt he) (by omega) (by omega) (by omega)
  obtain ⟨d,hd⟩ := high_exists (by omega : 1<q*(r*x))
  have hm' := fo_two_upper hp hq hr hx he hm
  exact Nat.not_le_of_lt (hv _ _ (by omega) hd)
    (h.fo_two_max hd (by omega) (by omega) h₇ hk hl hn (by omega) (by omega)
      (Nat.le_trans hm' (Nat.mul_le_mul_right _ (by omega))))

end A211384Rounding
#print axioms A211384Rounding.fo_odd
#print axioms A211384Rounding.AboveTwo.fo_three_least
