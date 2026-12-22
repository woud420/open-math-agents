import A211384Track22FiniteChoice
import A211384Track22ActualNext

/-!
# Simultaneous power losses before a prime-square exception
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem square_chains (hp : p.Prime) (hl : 2048 ≤ p)
    (hu : OMA.S_oeis_a211384.a (p^2)=OMA.S_oeis_a211384.a (p^2-1)+1) :
    let h := orbitBowScale p (p^2)
    0 < h ∧
    (h ≤ 100702177629666409238885694962316 → Before 2 11 (p^2)) ∧
    (h ≤ 196307048788 → Before 3 6 (p^2)) ∧
    (h ≤ 10182802539 → Before 5 4 (p^2)) ∧
    (h ≤ 37 → Before 7 3 (p^2)) := by
  rw [←a_eq,←a_eq] at hu
  refine ⟨(square_price hp (by omega) hu).1,?_,?_,?_,?_⟩
  · exact check_two.prime_square Nat.prime_two hp (by omega) (by omega) hl hu
  · exact check_three₆.prime_square Nat.prime_three hp (by omega) (by omega)
      (show 729 ≤ p by omega) hu
  · exact check_five.prime_square (by decide) hp (by omega) (by omega)
      (show 625 ≤ p by omega) hu
  exact check_seven.prime_square (by decide) hp (by omega) (by omega)
    (show 343 ≤ p by omega) hu

theorem square_all (hp : p.Prime) (hl : 2048 ≤ p)
    (hu : OMA.S_oeis_a211384.a (p^2)=OMA.S_oeis_a211384.a (p^2-1)+1)
    (hs : orbitBowScale p (p^2) ≤ 37) :
    Before 2 11 (p^2) ∧ Before 3 6 (p^2) ∧ Before 5 4 (p^2) ∧ Before 7 3 (p^2) := by
  obtain ⟨_,h₂,h₃,h₅,h₇⟩ := square_chains hp hl hu
  exact ⟨h₂ (by omega),h₃ (by omega),h₅ (by omega),h₇ hs⟩

theorem earlier_at_prime_square (hp : p.Prime) (hl : 729 ≤ p)
    (ht : orbitBowScale p (p^2) ≤ 196307048788)
    (h : ∀ j, 6 ≤ j → 3^(j+2) < p^2 →
      Q 3 (3*(3^j)) < Q 3 (3^j) → Earlier (3^(j+2)))
    (hu : a (p^2)=a (p^2-1)+1) : Earlier (p^2) := by
  obtain ⟨j,hj,hi,hh⟩ := check_three₆.prime_square Nat.prime_three hp (by omega) (by omega)
    hl hu ht
  rw [←a_eq,←a_eq,←a_eq] at hh
  have he : Q 3 (3*(3^j)) < Q 3 (3^j) := by
    rw [Q,Q,←Nat.pow_succ',←Nat.pow_succ']
    exact hh
  obtain ⟨i,hm,hr⟩ := h j hj hi he
  exact ⟨i,hm.trans hi,hr⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.square_chains
#print axioms A211384Rounding.LastFall.square_all
#print axioms A211384Rounding.LastFall.earlier_at_prime_square
