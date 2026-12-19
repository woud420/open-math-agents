import A211384Track22FourOddFar

/-!
# A uniform bound for the largest repeated prime when the two other primes are bounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fo_far_bound (hg : AboveTwo) (b l : Nat) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r → 7≤p →
      p<q → q≤l → q<r → 2*(p*(q*(r*r)))<n →
      Q 2 (p*(q*(r*r)))≤b → a (p*(q*(r*r)))≤b*modulus (p*(q*(r*r))) → r<w := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  obtain ⟨v,hv⟩ := hg.triples.high (b^(2*l+8))
  obtain ⟨s,hs⟩ := hg.low_previous b
  refine ⟨u+s+v+8000000*(l*l)+8000000,?_⟩
  intro n p q r h hp hq hr hh hi hl hj hn hc hm
  apply Nat.lt_of_not_ge
  intro ht
  have he : FoSupported p q r r := by
    intro x hx hd
    have := hx.large
    exact .inr (.inr ((hr.factors _ hd).resolve_left (by omega)))
  obtain ⟨_,_,_,_,ha,hb,_,hd,hf⟩ := h.fo_low_grid hp hq hr (by omega) hi hj
    (by omega : 0<r) he hn hc
  have h₁ := Nat.le_mul_of_pos_right q (by omega : 0<r)
  have h₂ := Nat.le_mul_of_pos_right r (by omega : 0<r)
  have h₃ := Nat.le_mul_of_pos_left (r*r) (by omega : 0<p)
  have h₄ := Nat.le_mul_of_pos_left (r*r) (by omega : 0<q)
  have h₅ := Nat.le_mul_of_pos_left (q*(r*r)) (by omega : 0<p)
  have h₆ := Nat.mul_le_mul_right (r*r) (by omega : p+1≤q)
  rw [Nat.add_mul,Nat.one_mul] at h₆
  have hgap : 2*(p*(r*r))<q*(r*r) := Nat.lt_of_not_ge fun hl =>
    hu n _ _ h (by omega) (by omega) hl (by omega) hd hf
  have hq' : 2*p<q := Nat.lt_of_mul_lt_mul_right (by rwa [Nat.mul_assoc] :
    2*p*(r*r)<q*(r*r))
  have h₇ := Nat.mul_le_mul_right (r*r) (by omega : 2*p+1≤q)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h₇
  obtain ⟨k,m,hk⟩ := fo_plan hh (odd_prime_not_even hp (by omega))
  have h₈ := hk.small
  have h₉ := hk.count
  have hs' := Nat.mul_le_mul (by omega : 2^k≤l) hl
  have hl' := Nat.mul_le_mul_right r (by omega : 8000000*(2^k*q)≤r)
  rw [Nat.mul_assoc,Nat.mul_assoc] at hl'
  have hx' := fo_two_upper hp hq hr (by omega) he hm
  have hd' : 3∣r*r-1 := by
    have ho : ¬3∣r := by intro he;rcases hr.factors _ he with he|he <;> omega
    have hz : (r*r)%3=1 := by
      rw [Nat.mul_mod]
      rcases (by omega : r%3=1 ∨ r%3=2) with h|h <;> rw [h] <;> decide
    omega
  have hw' := h.low_div hd' (by decide) (by omega) (by omega)
    (hs n (r*r) h (by omega) (by omega) hb (no_three_pair hr hr))
  have hdist : q*(r*r)+10*(2^k*(q*r))≤3*(p*(r*r)) ∨
      3*(p*(r*r))+10*(2^k*(q*r))≤q*(r*r) := by
    have hu' : q≠3*p := by
      intro hu'
      have ha := hq.factors 3 (by rw [hu'];exact Nat.dvd_mul_right ..)
      omega
    by_cases hv' : q<3*p
    · have := Nat.mul_le_mul_right (r*r) (by omega : q+1≤3*p)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
      omega
    have := Nat.mul_le_mul_right (r*r) (by omega : 3*p+1≤q)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
    omega
  obtain ⟨i,hi'⟩ := high_exists (by omega : 1<r)
  have hh' := hi'.bound
  have hr' := Nat.mul_le_mul_right r (by omega : 8000000≤r)
  have hv' := h.fo_far hk hh (by omega) (by omega)
    (by rw [Nat.mul_left_comm _ 2];omega) hi'.large (by omega) (by omega) hw'
    hdist (by omega) hn ha hb hd hf hc hx'
  have h₀ := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<r*r)) hb
  exact Nat.not_le_of_lt (hv r i (by omega) hi')
    (Nat.le_trans hv' (Nat.pow_le_pow_right h₀ (by omega)))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fo_far_bound
