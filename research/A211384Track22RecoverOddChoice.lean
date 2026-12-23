import A211384Track22RecoverOddGrowth

/-!
# Reducing a sparse jump to the primes three, five and seven
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem log_floor (hw : 2^17 ≤ w.log2) : (2^128)^4 ≤ w := by
  have hl : ∀ k, k ≤ 128 → (2^k)^4 ≤ w := by
    intro k hk
    rw [← Nat.pow_mul]
    exact (Nat.le_log2 (by have := large_log_base hw;omega : w ≠ 0)).mp (by omega)
  exact hl _ le_rfl

theorem EarlierSquares.alternative (hs : EarlierSquares w) (h : Prior n) (hn : w < n)
    (hw : 2^17 ≤ w.log2) (hi : a w*a w < a (2*w)) :
    (∃ p x, w < p*x ∧ p*x ≤ 2*w ∧ TieLeast p (p*x) ∧
      3 ≤ (x.primeFactors.erase p).card ∧
      a (2*w) < 2*w*(a (p*x)-a (p*x-1))) ∨
    (∃ t, 0 < t ∧ w < 105*t ∧ 105*t ≤ 2*w ∧ (35*t).primeFactors.erase 3 = {7,5} ∧
      a w*a w < 2*w*modulus (105*t)) := by
  have hb := least_ratio hi fun j hj hl => by rw [←Nat.pow_two];exact hs j hj hl
  obtain ⟨p,x,r,s,hu,hl,hp,hr,hs',hh,hg,hc,ht,hd⟩ := hb.exceptional h hw hn hi
  by_cases hk : 3 ≤ (x.primeFactors.erase p).card
  · exact .inl ⟨p,x,hu,hl,hp,hk,hd⟩
  have hf := hp.1.large
  have ho : 2 < p := by
    by_contra! he
    have he' : p = 2 := by omega
    subst p
    exact hk (ht rfl)
  have hx := Nat.pos_of_mul_pos_left (show 0 < p*x by omega)
  have he := step_le (by have := log_floor hw;omega : 3 ≤ p*x)
  have hm := (hi.trans hd).trans_le (Nat.mul_le_mul_left _ (by omega :
    a (p*x)-a (p*x-1) ≤ modulus (p*x)))
  obtain ⟨t,ht',rfl,ha⟩ := only_two hx hr hs' hh hg (by omega : (x.primeFactors.erase p).card ≤ 2)
  rcases fit_odd hp.1 hs'.1 hr.1 ho hh hg with hj|⟨rfl,rfl,rfl⟩
  · exact False.elim (hm.not_ge (hj.paid h hp.1 hs'.1 (by omega) hg hc hh ht' ha
      (by have := log_floor hw;omega) hu hl hn))
  rw [← Nat.mul_assoc 5,show 5*7=35 by decide] at hu hl hm ha
  rw [← Nat.mul_assoc 3 35,show 3*35=105 by decide] at hu hl hm
  exact .inr ⟨t,ht',hu,hl,ha,hm⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.log_floor
#print axioms A211384Rounding.LastFall.EarlierSquares.alternative
