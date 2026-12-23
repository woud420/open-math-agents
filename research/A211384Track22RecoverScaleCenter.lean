import A211384Track22RecoverScaleMany

/-!
# The exceptional central equality fixes the next even term and a residue class
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.center_price (h : BestTie n z x (x+2)) (hp : x.Prime)
    (hq : (x+2).Prime) (he : a (x+1)=2*a (x-1)) :
    a (x+3)=2*a (x-1)+3 ∧ x%4=3 ∧ ¬2 ∣ a (x+3) := by
  have hz := h.after_two
  have hx := h.left
  obtain ⟨hh,hv,_⟩ := prime_odd_step hp (by omega)
  obtain ⟨hg,hb,hc,hi⟩ := prime_odd_step hq (by omega)
  rw [show x+2-1=x+1 by omega] at hg
  rw [show x+2+1=x+3 by omega] at hc hi
  have ha := (h.twin_middle hp hq).2
  have hn := above (show 1 < x-1 by omega)
  have hl : a (x+3)-a (x+2) ≤ 2 := by
    by_contra! hl
    have := Nat.mul_le_mul_right (a (x-1)) (show 3 ≤ a (x+3)-a (x+2) by omega)
    omega
  have ho := orbit_even_pred (prime_iff.mpr hp) (by omega)
  have hu : ¬4 ∣ x+3 := by
    intro h'
    have hm := divides h'
    rw [show a 4=6 by decide] at hm
    omega
  exact ⟨by omega,by omega,by omega⟩

theorem BestTie.twin_central_count (h : BestTie n z x (x+2)) (hp : x.Prime)
    (hq : (x+2).Prime) (hx : 299 ≤ x) (he : a (x+1) ≠ 2*a (x-1)) :
    3 ≤ (x+1).primeFactors.card := by
  have ht := h.floor
  have hh := (h.twin_reset hp hq).1
  have hv := prime_odd_step hp (by omega)
  have hi := (prime_odd_step hq (by omega)).2.1
  rw [show x+2-1=x+1 by omega] at hi
  exact h.three_primes (by omega) (by omega) (by rw [Nat.add_sub_cancel];omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.center_price
#print axioms A211384Rounding.LastFall.BestTie.twin_central_count
