import A211384Track22FiniteSquareDilationCostEven

/-!
# A uniform three-prime condition close to a low doubling quotient
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z : ℕ}

theorem DilationSmall.odd_cost (hc : DilationSmall k H b) (h : Prior n)
    (hp : 3≤p) (hq : p<q) (hx : 0<x) (ho : ¬2∣p) (ho' : ¬2∣q)
    (hn : 2*(p*(q*x))<n) (hb : Q 2 (p*(q*x))≤b)
    (ha : a (2*(p*(q*x)))*a x≤b*b*(a (p*x)*a (q*x))) :
    q*x<dilationStart k H := by
  apply Nat.lt_of_not_ge
  intro hl
  have ht := hc.size
  have hv := hc.base
  have hd := h.dilation_odd_cost hp hq hx ho ho' (by omega) hn hv hb ha
  have h₁ := Nat.mul_le_mul_right (q*x) hp
  have h₂ := hc.paid h hl (by omega : 2*(q*x)+8≤2*(q*x)+8) (by omega)
  exact Nat.not_le_of_lt h₂ (Nat.le_trans hd (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega : 0<b) (by decide))))

theorem DilationSmall.distinct (hc : DilationSmall k H b) (h : Prior n)
    (hx : dilationStart k H^2≤x) (hn : 2*x<n) (hb : Q 2 x≤b)
    (hm : a x=modulus x) : ThreeDistinct x := by
  have ht := hc.size
  have hv := hc.base
  have hh : 6*dilationStart k H≤x := by
    rw [Nat.pow_two] at hx
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hx
  by_contra he
  rcases one_or_two (by omega : 1<x) with ⟨p,t,hp,ht',rfl,hs⟩|⟨p,q,t,hp,hq,hr,ht',rfl⟩
  · rw [←pitch hp.large ht',modulus_repeated hp ht' hs,Nat.one_mul] at hm
    have := lt_index hp.large ht'
    have := gap (by omega : t≤p*t)
    omega
  have hi := hp.large
  have hg := odd_prime_not_even hq (by omega)
  have hu := cost_square hb (by rw [←hm];exact Nat.le_mul_of_pos_left _ (by omega : 0<b))
    (pair_cost hp (by omega : 0<q) ht' (all_or_extra hp hq (by omega) he))
  by_cases hf : p=2
  · subst p
    rw [←Nat.mul_assoc 2 2,show 2*2=4 by decide] at hu hn
    have := hc.even_cost h ht' (by omega) hg hn hu
    omega
  have hz := hc.odd_cost h (by omega) hr ht' (odd_prime_not_even hp (by omega)) hg hn hb hu
  have hl := Nat.le_mul_of_pos_right q ht'
  rw [Nat.pow_two] at hx
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_le_of_lt (by omega : p≤dilationStart k H)
    hz (by omega)) hx

end A211384Rounding
#print axioms A211384Rounding.DilationSmall.odd_cost
#print axioms A211384Rounding.DilationSmall.distinct
