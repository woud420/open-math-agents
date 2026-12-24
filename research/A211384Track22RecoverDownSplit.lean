import A211384Track22RecoverDownArbitrary

/-!
# Isolating semiprimes from pure powers and from indices with three or more factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def TwoPrimes (i : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ i=p*q

theorem single_power (hp : IsPrime p) (ht : 0 < t) (hs : cover p p t) :
    ∃ k : ℕ, t=p^k := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hu : 1 < t
    · have hd := (hs t hu (Nat.dvd_refl t)).elim id id
      obtain ⟨s,rfl⟩ := hd
      have ha := Nat.pos_of_mul_pos_left ht
      have hh : cover p p s := fun d hd hh => hs d hd (hh.trans (Nat.dvd_mul_left ..))
      obtain ⟨k,hk⟩ := ih s (lt_index hp.large ha) ha hh
      exact ⟨k+1,by rw [Nat.pow_succ',←hk]⟩
    exact ⟨0,by rw [pow_zero];omega⟩

theorem pair_or_triple (hi : 1 < i) (hh : ¬PurePower i) :
    TwoPrimes i ∨ ShiftTriple i := by
  rcases one_or_two hi with ⟨p,t,hp,ht,rfl,hs⟩|⟨p,q,t,hp,hq,hl,ht,he⟩
  · obtain ⟨k,hk⟩ := single_power hp ht hs
    exact False.elim (hh ⟨p,k,prime_iff.mp hp,by rw [hk]⟩)
  by_cases hx : t=1
  · rw [hx,Nat.mul_one] at he
    exact .inl ⟨p,q,prime_iff.mp hp,prime_iff.mp hq,hl,he⟩
  exact .inr ⟨p,q,t,hp,hq,hl,by omega,he⟩

noncomputable def pairedDown (p u v : ℕ) : Finset ℕ := by
  classical
  exact (otherFalls p u v).filter fun i => TwoPrimes i

noncomputable def tripleDown (p u v : ℕ) : Finset ℕ := by
  classical
  exact (otherFalls p u v).filter fun i => ShiftTriple i

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.single_power
#print axioms A211384Rounding.LastFall.pair_or_triple
