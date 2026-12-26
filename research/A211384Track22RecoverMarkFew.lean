import A211384Track22RecoverMarkFilter

/-!
# Only a small number of primes can avoid paired recoveries when the doubling quotient is capped
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem SlowLoss.mark_exception (h : SlowLoss n z q)
    (hg : ∀ i, (2*z+2)/3 ≤ i → 2*i < n → d ≤ Q 2 i) (hd : 0 < d)
    {S : Finset ℕ} (hp : ∀ p ∈ S, markPrimes z p) :
    ∃ T ⊆ S, #S ≤ #T+3*markExp (3*z) (4*Q 2 z/d) ∧
      ∀ p ∈ T, MarkPair n z (markS p) (markT p) := by
  have hz := h.high
  have hn := h.first.binary.1
  have hu := h.wide
  have aux (p) (hi : p ∈ S) : 25 ≤ p ∧ p%9=7 ∧ 4*p ≤ 3*z ∧
      Q 2 p ≤ 4*Q 2 z/d ∧ Q 2 (2*p) ≤ 4*Q 2 z/d ∧ Q 2 (markT p) ≤ 4*Q 2 z/d := by
    obtain ⟨_,hc,hl,hr⟩ := hp p hi
    have ht : 3*markT p = 2*p+1 := by unfold markT;omega
    obtain ⟨ha,hb,hc'⟩ := h.mark_cap rfl hl hr ht (hg _ le_rfl (by omega))
      (hg _ hl.le (by omega)) (hg _ (by omega) (by omega))
    have hdiv {a : ℕ} (he : d*a < 4*Q 2 z) : a ≤ 4*Q 2 z/d :=
      (Nat.le_div_iff_mul_le hd).mpr ((Nat.mul_comm _ _).le.trans he.le)
    exact ⟨by omega,hc,by omega,hdiv ha,hdiv hb,hdiv hc'⟩
  obtain ⟨T,ht,hs,hc⟩ := mark_many aux
  refine ⟨T,ht,hs,?_⟩
  intro p hi
  obtain ⟨hm,hu,hl,hr⟩ := hp p (ht hi)
  exact h.pair hm hu hl hr (hc p hi)

theorem mark_exp_price (h : SlowLoss n z q) (hh : Q 2 z ≤ z^2) (hd : 0 < d)
    (hc : Q 2 z ≤ c*z)
    (he : 120*k*c*(Nat.log 2 z+1)^3 ≤ d) :
    k*(3*markExp (3*z) (4*Q 2 z/d))*(Nat.log 2 z+1) ≤ z := by
  let r := 4*Q 2 z/d
  have hl := h.height hh
  have hb : d*r ≤ 4*(c*z) := (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left 4 hc)
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    _ = k*3*(d*r)*(Nat.log 2 (a (3*z))+1)*(Nat.log 2 z+1) := by
      unfold markExp r
      ring
    _ ≤ k*3*(4*(c*z))*(10*(Nat.log 2 z+1)^2)*(Nat.log 2 z+1) := by gcongr
    _ = 120*k*c*(Nat.log 2 z+1)^3*z := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ he

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.SlowLoss.mark_exception
#print axioms A211384Rounding.LastFall.mark_exp_price
