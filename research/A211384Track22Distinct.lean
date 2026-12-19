import A211384Track22BoundPair

/-!
# Three distinct prime divisors at a large jump near a low quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem one_or_two (hy : 1<y) :
    (∃ p x, IsPrime p ∧ 0<x ∧ y=p*x ∧ cover p p x) ∨
    (∃ p q x, IsPrime p ∧ IsPrime q ∧ p<q ∧ 0<x ∧ y=p*(q*x)) := by
  obtain ⟨p,hp,z,hz⟩ := prime_factor hy
  subst y
  have hi := Nat.pos_of_mul_pos_left (by omega : 0<p*z)
  by_cases he : ∃ q, IsPrime q ∧ q≠p ∧ q∣z
  · obtain ⟨q,hq,hn,x,hx⟩ := he
    subst z
    have hl := Nat.pos_of_mul_pos_left hi
    by_cases ht : p<q
    · exact .inr ⟨p,q,x,hp,hq,ht,hl,rfl⟩
    exact .inr ⟨q,p,x,hq,hp,by omega,hl,Nat.mul_left_comm ..⟩
  left
  refine ⟨p,z,hp,hi,rfl,?_⟩
  intro d hd ht
  obtain ⟨q,hq,hq'⟩ := prime_factor hd
  by_cases hu : q=p
  · exact .inl (hu ▸ hq')
  exact False.elim (he ⟨q,hq,hu,Nat.dvd_trans hq' ht⟩)

theorem AboveTwo.distinct (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n y, Prior n → t≤y → 2*y<n → Q 2 y≤b → a y≤b*modulus y →
      ThreeDistinct y := by
  obtain ⟨u,hu⟩ := hg.pair_bound (by omega : 3≤b+3)
  obtain ⟨v,hv⟩ := hg.one_prime b
  refine ⟨u+v+2,?_⟩
  intro n y h hy hl hc hm
  apply Classical.byContradiction
  intro hh
  rcases one_or_two (by omega : 1<y) with ⟨p,x,hp,hx,he,hs⟩|⟨p,q,x,hp,hq,hr,hx,he⟩
  · subst y
    have := hv p x hp hx hc hm hs
    omega
  subst y
  have hn := all_or_extra hp hq (by omega) hh
  have hi : a (p*(q*x))≤(b+3)*modulus (p*(q*x)) :=
    Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega))
  have hk := cost_square (by omega : Q 2 (p*(q*x))≤b+3) hi
    (pair_cost hp (by have := hq.large;omega) hx hn)
  have := hu n x p q h hx hp hq hr hl (by omega) hk
  omega

theorem AboveTwo.near_distinct (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x, Prior n → t≤x → 2*x<n → Q 2 x≤b →
      ∃ y, x-4<y ∧ y≤x ∧ Q 2 y≤b ∧ b<Q 2 (y-1) ∧ a y≤b*modulus y ∧
        ThreeDistinct y := by
  obtain ⟨u,hu⟩ := hg.distinct b
  obtain ⟨v,hv⟩ := hg.triples ((b*b)*(b*b))
  refine ⟨44+u+5*v,?_⟩
  intro n x h hx hl hc
  obtain ⟨y,hy,hy',ha,hb,_,hm⟩ := h.near (by omega) hl hc (hv _ (by omega))
  exact ⟨y,hy,hy',hb,ha,hm,hu n y h (by omega) (by omega) hb hm⟩

end A211384Rounding
#print axioms A211384Rounding.one_or_two
#print axioms A211384Rounding.AboveTwo.distinct
#print axioms A211384Rounding.AboveTwo.near_distinct
