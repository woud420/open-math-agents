import A211384OddTripleTen

/-!
# Earlier odd prime decreases for every fixed pair of odd primes
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

theorem all_pairs (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : ¬2∣p) (ho : p<q) (hr' : ¬2∣r)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) :
    Below (2*(p*q*r)) r ∨ (Exceptional p q ∧ Repeated p q r) ∨ ShortLoss p q r := by
  by_cases hx : Exceptional p q
  · by_cases he : Below (2*(p*q*r)) r
    · exact .inl he
    by_cases hf : Repeated p q r
    · exact .inr (.inl ⟨hx,hf⟩)
    have op : ¬2∣q := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
      have := hp.two_le
      omega
    have ht : Row p q r := ⟨hp,hq,hr,hp',op,hr',hv,hw,he⟩
    exact .inr (.inr (ht.ten hf hx))
  rcases all_but_ten hp hq hr hp' ho hr' hv hw hx with he|⟨k,e,hk,hk',he,h⟩
  · exact .inl he
  obtain ⟨h₁,h₂,_,h₄⟩ := plain hp hq hr hk hk'
  have h₅ : (2*q+3)*(k*r)≤(q+1)*((2*k+1)*r) := by
    rw [←mul_assoc,←mul_assoc (q+1)]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  exact .inr (.inr ⟨_,_,e,h₁,h₂,h₅,h₄,by omega,by omega,h⟩)

theorem ShortLoss.excludes (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hl : ShortLoss p q r)
    (hg : ∀ x y, r≤x → (2*q+3)*x≤(q+1)*y → (4*pair p q)^4*a x < a y) :
    False := by
  obtain ⟨x,y,e,h₁,_,h₂,_,_,he',h⟩ := hl
  have hk : 0 < pair p q := Nat.pos_of_mul_pos_left (by
    rw [←pair_eq hp hq]
    exact pos _ (Nat.mul_pos hp.pos hq.pos) : 0 < M (p*q)*pair p q)
  have ht : 0 < shared p q r :=
    Nat.gcd_pos_of_pos_left _ (hp.pos.trans_le (mult_lower hr.pos p))
  have hp' := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4
    (Nat.le_of_dvd hk (part_dvd hp hq r))) e
  have hp'' := hp'.trans (Nat.pow_le_pow_right (by omega) he')
  exact (hg _ _ h₁ h₂).not_ge ((Nat.le_mul_of_pos_left _ (Nat.pow_pos ht)).trans
    (h.trans (Nat.mul_le_mul_right _ hp'')))

theorem odd_scales (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : ¬2∣p) (ho : p<q) (hr' : ¬2∣r)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hg : ∀ x y, r≤x → (2*q+3)*x≤(q+1)*y → (4*pair p q)^4*a x < a y) :
    Below (2*(p*q*r)) r ∨ (Exceptional p q ∧ Repeated p q r) := by
  rcases all_pairs hp hq hr hp' ho hr' hv hw with h|h|h
  · exact .inl h
  · exact .inr h
  exact (h.excludes hp hq hr hg).elim

end A211384OddTriple
#print axioms A211384OddTriple.all_pairs
#print axioms A211384OddTriple.odd_scales
