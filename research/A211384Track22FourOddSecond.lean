import A211384Track22FourOddInherit

/-!
# Bounding the second prime when precisely three distinct odd primes divide the index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fo_three_second (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p q r x, Prior n → IsPrime p → IsPrime q → IsPrime r →
      3≤p → p<q → q<r → 0<x → FoSupported p q r x → 2*(p*(q*(r*x)))<n →
      Q 2 (p*(q*(r*x)))≤b → a (p*(q*(r*x)))≤c*modulus (p*(q*(r*x))) → q<w := by
  obtain ⟨l,hl⟩ := hg.fo_three_least b c
  obtain ⟨u,hu⟩ := hg.fo_double b
  obtain ⟨v,hv⟩ := hg.fo_separate (b+c) (2*l+5)
  obtain ⟨t,ht⟩ := hg.odd_small b c
  refine ⟨1000*(l*l)+u+v+t,?_⟩
  intro n p q r x h hp hq hr ho hi hj hx he hn hc hm
  apply Nat.lt_of_not_ge
  intro hh
  have hw := hl n p q r x h hp hq hr hi hj hx he hn hc hm
  have h₁ := Nat.le_mul_of_pos_right q hx
  have h₂ := Nat.le_mul_of_pos_right r hx
  have h₃ := Nat.le_mul_of_pos_left (r*x) (by omega : 0<q)
  have h₄ := Nat.mul_le_mul_left p h₃
  have h₅ := Nat.mul_le_mul_left p h₂
  have h₆ := Nat.le_mul_of_pos_left (q*(r*x)) (by omega : 0<p)
  have hs : 7≤p := by
    apply Nat.le_of_not_lt
    intro hs
    have hz := odd_prime_not_even hp ho
    have hd : 3∣p*(q*(r*x)) ∨ 5∣p*(q*(r*x)) := by
      rcases (by omega : p=3 ∨ p=5) with h₀|h₀ <;> subst p
      · exact .inl (Nat.dvd_mul_right ..)
      · exact .inr (Nat.dvd_mul_right ..)
    exact Nat.not_le_of_lt (ht n _ h (by omega) hn (fo_odd hp hq hr ho hi hj he) hd hc) hm
  obtain ⟨hq',hr',h₇,h₈,h₉,h₀,_,hd,_⟩ := h.fo_low_grid hp hq hr ho hi hj hx he hn hc
  obtain ⟨k,m,hf⟩ := fix_plan (by omega : 5≤p)
  have hy := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (Nat.le_of_lt hw) (Nat.le_of_lt hw))
  have hk := hf.index_le
  have hgap := hu n p q r h hr hs hi hj (by omega) (by omega) hq' hr' h₇ h₈
  have hgap' := Nat.mul_le_mul_right x hgap
  rw [Nat.add_mul,Nat.mul_assoc] at hgap'
  have hbal := h.fo_balance hp hq hr hf (by omega) ho hi hj hx he hn
    (by omega : Q 2 (p*(q*(r*x)))≤b+c) (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega)))
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<q)) hq'
  exact Nat.not_le_of_lt (hv n p (q*x) (r*x) h hp hs (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)) (Nat.le_trans hbal (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega : 0<b+c) (by omega))))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fo_three_second
