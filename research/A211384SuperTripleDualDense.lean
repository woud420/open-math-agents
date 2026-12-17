import A211384SuperTripleDualZone
import A211384SuperTripleDualWide

/-!
# Large blocks of exact products

Under a first fall with common factor four all primes in [1.1p,1.4p]
eventually satisfy the exact product equality. Simultaneously every
doubling quotient in the block exceeds any prescribed constant.
-/

namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
open PairWindow
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {p q n t B K : ℕ}

theorem dense (B : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q, p.Prime → q.Prime → p<q → q≤2*p →
    Q 2 (p*q)≤3 → (∀ t, 8≤t → t<p*q → 4≤Q 2 t) → (a p).gcd (a q)=4 →
    ∀ t, 11*p≤10*t → 5*t≤7*p → B<Q 2 t ∧
      (t.Prime → a (t*(t-1))=a t*a (t-1) ∧ Q 2 t∣a (t-1)) := by
  filter_upwards [wide B 3 2,eventually_ge_atTop 5] with
    p h hl q hp hq ho hu hv hprev hg t hl' hu'
  have h₀ := Nat.mul_le_mul hl (show 5≤q by omega)
  have hw : Q 2 (p*q)<Q 2 (p*q-1) := by
    have := hprev (p*q-1) (by omega) (by omega)
    omega
  obtain ⟨h₁,h₂,_⟩ := h q hp hq ho hu hv hw t hl' hu'
  exact ⟨h₂,fun ht => zone hp hq hl ho hu hv hprev hg ht h₁.le
    ((Nat.mul_le_mul_left t (Nat.sub_le _ _)).trans
      (by rw [←sq];exact diagonal_index ho.le hu'))⟩

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.dense
