import A211384Track22EvenCost

/-!
# Bounded cost of a pair of prime deletions forces a bounded index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem AboveTwo.pair_bound (hg : AboveTwo) (hb : 3≤b) :
    ∃ w, ∀ n x p q, Prior n → 0<x → IsPrime p → IsPrime q → p<q →
      2*(p*(q*x))<n → Q 2 (p*(q*x))≤b →
      a (2*(p*(q*x)))*a x≤b*b*(a (p*x)*a (q*x)) → p*(q*x)<w := by
  obtain ⟨u,hu⟩ := hg.even_cost (b*b)
  obtain ⟨v,hv⟩ := hg.triples.odd_pair hb
  refine ⟨u+v,?_⟩
  intro n x p q h hx hp hq hl hy hc hd
  have hi := hp.large
  have ho := odd_prime_not_even hq (by omega)
  by_cases he : p=2
  · subst p
    rw [←Nat.mul_assoc 2 2,show 2*2=4 by decide] at hd hy
    have := hu n x q h hx (by omega) ho hy hd
    omega
  have := hv n x p q h hx (by omega) hl (odd_prime_not_even hp (by omega)) ho hy hc hd
  omega

theorem AboveTwo.one_prime (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ p x, IsPrime p → 0<x → Q 2 (p*x)≤b → a (p*x)≤b*modulus (p*x) →
      cover p p x → p*x<w := by
  obtain ⟨t,ht⟩ := hg.triples.index (b*b)
  refine ⟨b*a t+1,?_⟩
  intro p x hp hx hc hm he
  have hl := hp.large
  have hs := lt_index hl hx
  rw [←pitch hl hx,modulus_repeated hp hx he,Nat.one_mul] at hm
  have hi := Nat.mul_le_mul_right (a (p*x)) hc
  rw [quot] at hi
  have hv := Nat.le_trans hi (Nat.mul_le_mul_left b hm)
  rw [←Nat.mul_assoc b b] at hv
  have hw : 3*x≤2*(p*x) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hu : x<t := Nat.lt_of_not_ge fun hg' =>
    Nat.not_le_of_lt (ht _ hg') (Nat.le_trans (term_mono hw) hv)
  have := Nat.le_trans hm (Nat.mul_le_mul_left b (term_mono (Nat.le_of_lt hu)))
  have := above (by omega : 1<p*x)
  omega

def ThreeDistinct (y : Nat) : Prop :=
  ∃ p q r, IsPrime p ∧ IsPrime q ∧ IsPrime r ∧ p≠q ∧ p≠r ∧ q≠r ∧
    p∣y ∧ q∣y ∧ r∣y

theorem all_or_extra (hp : IsPrime p) (hq : IsPrime q) (hi : p≠q)
    (hy : ¬ThreeDistinct (p*(q*x))) : cover p q (q*x) := by
  intro d hd ht
  obtain ⟨r,hr,hr'⟩ := prime_factor hd
  by_cases he : p=r
  · exact .inl (he ▸ hr')
  by_cases he' : q=r
  · exact .inr (he' ▸ hr')
  exact False.elim (hy ⟨p,q,r,hp,hq,hr,hi,he,he',Nat.dvd_mul_right ..,
    Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..),
    Nat.dvd_trans (Nat.dvd_trans hr' ht) (Nat.dvd_mul_left ..)⟩)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.pair_bound
#print axioms A211384Rounding.AboveTwo.one_prime
#print axioms A211384Rounding.all_or_extra
