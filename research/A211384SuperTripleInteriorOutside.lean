import A211384SuperTripleInteriorAvoid

/-!
# Large jumps avoiding a prescribed exceptional set
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

open Finset Uniform.Grid

def Outside (P : ℕ → Prop) (n x y i K : ℕ) : Prop :=
  ∀ s : Finset ℕ, 0<s.card → (∀ p ∈ s, i*y ≤ 2000*p ∧ 2000*p ≤ (i+1)*y) →
    ∃ d, x<d ∧ d≤3*x ∧ d^2<a d-a (d-1) ∧ ¬ P d ∧
      K*a d < d*(a d-a (d-1)) ∧ a (d-1)/M d+1 < d/K+1 ∧
      ∃ e : Finset ℕ, e⊆s ∧ K*e.card<s.card ∧
        ∀ p ∈ s, p ∉ e → n<p*(d-1) ∧ p*d<2*n ∧
          Q p d < Q p (d-1) ∧ Q p d^2*a d < Q p (d-1)^2*a (d-1)

variable {P : ℕ → Prop} {g : ℕ → ℝ} {R : ℝ}

theorem outside_of (hpos : ∀ d, 1<d → 0≤g d)
    (hcap : ∀ d, 1<d → P d → f d - f (d-1) ≤ g d)
    (hg₀ : ∑ d ∈ Ioc b c, g d ≤ R) (hv : Q 2 n=2) (hn : 0<n) (hk : 0<K)
    (hx : 6*K<x) (hh : ∀ t, x≤t → t^3 < a t)
    (hl : x≤b) (hu : b≤c) (hw : c≤3*x)
    (hg : 2*(K:ℝ)*L 2 + 2*(↑(3*K):ℝ) + R < f c - f b)
    (h : ∀ p, i*y≤2000*p → 2000*p≤(i+1)*y → n<p*b ∧ p*c<2*n) :
    Outside P n x y i K := by
  intro s hs hp
  have h₀ : ∀ p ∈ s, n<p*b ∧ p*c<2*n :=
    fun p hp' => h p (hp p hp').1 (hp p hp').2
  obtain ⟨d,hd₁,hd₂,h₇,h₁,h₂⟩ := away hpos hcap hg₀ hv (by omega) hu (by omega : 2*(3*K)<c)
    hn hs h₀ hg
  have hd : 3≤d := by omega
  have h₃ := h₂.trans_le
    (Nat.mul_le_mul_right _ (show c≤3*d by omega))
  rw [mul_assoc,mul_assoc] at h₃
  have h₄ := Nat.lt_of_mul_lt_mul_left h₃
  have h₅ := (hh d (by omega)).trans_le (Nat.le_mul_of_pos_left (a d) hk)
  rw [pow_succ'] at h₅
  have h₆ := Nat.lt_of_mul_lt_mul_left (h₅.trans h₄)
  have h₈ : a (d-1)/M d+1 ≤ d/K := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    have hh' : K*((a (d-1)/M d+1)*M d) < d*M d :=
      (show a d=(a (d-1)/M d+1)*M d from recurrence d hd) ▸
        (h₄.trans_le (Nat.mul_le_mul_left _ (term_cap hd)))
    rw [mul_comm K, mul_right_comm] at hh'
    exact (Nat.lt_of_mul_lt_mul_right hh').le
  refine ⟨d,by omega,by omega,h₆,h₇,h₄,by omega,exceptions2 s d,filter_subset ..,h₁,?_⟩
  intro p hp' he
  obtain ⟨h₉,h₁₀⟩ := h₀ p hp'
  exact ⟨h₉.trans_le (Nat.mul_le_mul_left _ (by omega)),
    (Nat.mul_le_mul_left _ hd₂).trans_lt h₁₀,falls hp' he (by omega)⟩

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.outside_of
