import A211384Track22FourOddMiddleGap

/-!
# A repeated largest prime with bounded cofactor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fo_far_square (hg : AboveTwo) (b l : Nat) :
    ∃ w, ∀ n p q r x, Prior n → IsPrime p → IsPrime q → IsPrime r → 7≤p →
      p<q → q≤l → q<r → 3≤x → x≤l → FoSupported p q r (r*x) →
      2*(p*(q*(r*(r*x))))<n →
      Q 2 (p*(q*(r*(r*x))))≤b → a (p*(q*(r*(r*x))))≤b*modulus (p*(q*(r*(r*x)))) → r<w := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  obtain ⟨v,hv⟩ := hg.triples.high (b^(2*l+8))
  refine ⟨u+v+8000000*(l*l)+8000000*(l*(l*l))+8000000,?_⟩
  intro n p q r x h hp hq hr hh hi hl hj hx hlx he hn hc hm
  apply Nat.lt_of_not_ge
  intro ht
  have h₀' := Nat.le_mul_of_pos_right r (by omega : 0<x)
  obtain ⟨_,_,_,_,ha,hb,_,hd,hf⟩ := h.fo_low_grid hp hq hr (by omega) hi hj
    (by omega : 0<r*x) he hn hc
  have h₁ := Nat.le_mul_of_pos_left (r*x) (by omega : 0<q)
  have h₂ := Nat.le_mul_of_pos_left (r*x) (by omega : 0<r)
  have h₃ := Nat.le_mul_of_pos_left (r*(r*x)) (by omega : 0<p)
  have h₄ := Nat.le_mul_of_pos_left (r*(r*x)) (by omega : 0<q)
  have h₅ := Nat.le_mul_of_pos_left (q*(r*(r*x))) (by omega : 0<p)
  have h₆ := Nat.mul_le_mul_right (r*(r*x)) (by omega : p+1≤q)
  rw [Nat.add_mul,Nat.one_mul] at h₆
  have hgap : 2*(p*(r*(r*x)))<q*(r*(r*x)) := Nat.lt_of_not_ge fun hl =>
    hu n _ _ h (by omega) (by omega) hl (by omega) hd hf
  have hq' : 2*p<q := Nat.lt_of_mul_lt_mul_right (by rwa [Nat.mul_assoc] :
    2*p*(r*(r*x))<q*(r*(r*x)))
  have h₇ := Nat.mul_le_mul_right (r*(r*x)) (by omega : 2*p+1≤q)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h₇
  obtain ⟨k,m,hk⟩ := fo_plan hh (odd_prime_not_even hp (by omega))
  have h₈ := hk.small
  have h₉ := hk.count
  have hs' := Nat.mul_le_mul (by omega : 2^k≤l) hl
  have hl' := Nat.mul_le_mul_right (r*x) (by omega : 8000000*(2^k*q)≤r)
  rw [Nat.mul_assoc,Nat.mul_assoc] at hl'
  have hx' := fo_two_upper hp hq hr (by omega) he hm
  have he₁ := Nat.mul_le_mul (by omega : 2^k≤l) (Nat.mul_le_mul hl hlx)
  have he₂ := Nat.mul_le_mul_right r (by omega : 8000000*(2^k*(q*x))≤r)
  rw [Nat.mul_assoc 8000000,Nat.mul_assoc (2^k),Nat.mul_assoc q,Nat.mul_comm x r] at he₂
  have hr' := Nat.mul_le_mul_right r (by omega : 8000000≤r)
  have how := fo_odd hp hq hr (by omega) hi hj he
  have hw' := Nat.le_trans (h.odd_divisor (by omega : 1<r*r) how ⟨p*(q*x),by ac_rfl⟩ hn) hc
  have hw := Nat.mul_le_mul_left (r*r) hx
  rw [Nat.mul_comm _ 3,Nat.mul_assoc] at hw
  have hdist : q*(r*(r*x))+10*(2^k*(q*(r*x)))≤3*(p*(r*(r*x))) ∨
      3*(p*(r*(r*x)))+10*(2^k*(q*(r*x)))≤q*(r*(r*x)) := by
    have hu' : q≠3*p := by
      intro hu'
      have ha := hq.factors 3 (by rw [hu'];exact Nat.dvd_mul_right ..)
      omega
    by_cases hv' : q<3*p
    · have := Nat.mul_le_mul_right (r*(r*x)) (by omega : q+1≤3*p)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
      omega
    have := Nat.mul_le_mul_right (r*(r*x)) (by omega : 3*p+1≤q)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
    omega
  obtain ⟨i,hi'⟩ := high_exists (by omega : 1<r)
  have hh' := hi'.bound
  have hv' := h.fo_far hk hh (by omega) (by omega)
    (by rw [Nat.mul_left_comm _ 2];omega) hi'.large (by omega) (by omega) hw'
    hdist (by omega) hn ha hb hd hf hc hx'
  have h₀ := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<r*r)) hw'
  exact Nat.not_le_of_lt (hv r i (by omega) hi')
    (Nat.le_trans hv' (Nat.pow_le_pow_right h₀ (by omega)))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fo_far_square
