import A211384SuperTripleInteriorMass

/-!
# A full interval of prescribed multipliers at a common greedy step
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

open Finset

/-- An arbitrary finite family inside one of two intervals works. -/
def Family (n x y i j K : ℕ) : Prop :=
  ∀ s : Finset ℕ, s.card ≤ K → (∀ p ∈ s, i*y ≤ 2000*p ∧ 2000*p ≤ (i+1)*y) →
    ∃ d, x<d ∧ d≤3*x ∧ (∀ p ∈ s, n<p*(d-1) ∧ p*d<2*n ∧ Q p d < Q p (d-1)) ∧
      d^2 < a d-a (d-1) ∧ ¬d.Prime ∧
      a d < 2^(K+1) * (d*M d) ∧ j*x < 10*d

theorem build (hv : Q 2 n=2) (hn : 0<n) (hx : 100≤x)
    (hh : ∀ t, x≤t → t^5 < a t) (hk : 2^(K+1) ≤ x)
    (hl : x≤b) (hu : b<c) (hw : c≤3*x) (hc : c≤2*b) (hj : j*x≤10*b)
    (hg : 2^(K+1)*a b<a c)
    (h : ∀ p, i*y≤2000*p → 2000*p≤(i+1)*y → n<p*b ∧ p*c<2*n) :
    Family n x y i j K := by
  intro s hs hp
  have hq := Nat.pow_le_pow_right (show 0<2 by decide) (Nat.succ_le_succ hs)
  obtain ⟨d,hd,h₁,h₂,h₃⟩ := large_step (s:=s) hv hu.le (by omega)
    (fun p hp' => h p (hp p hp').1 (hp p hp').2) hn
    ((Nat.mul_le_mul_right _ hq).trans_lt hg)
  obtain ⟨hd₁,hd₂⟩ := Finset.mem_Ioc.mp hd
  have h₄ := (increasing.monotone hd₂).trans_lt h₂
  have h₅ : d^2 < a d - a (d-1) := by
    by_contra! h₆
    have h₇ := Nat.mul_le_mul (hq.trans (hk.trans (show x≤d by omega)))
      (Nat.mul_le_mul (show c-b≤3*d by omega) h₆)
    have h₈ : d*(3*d*d^2) ≤ d^5 := by
      rw [show d*(3*d*d^2)=3*d^4 by ring,pow_succ' d 4]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (hh d (by omega)).not_ge (h₄.le.trans (h₇.trans h₈))
  have h₉ : ¬d.Prime := by
    intro h₁₀
    rw [OMA.A211384.prime_increment d (by omega) h₁₀,Nat.add_sub_cancel_left] at h₅
    have : 1≤d^2 := Nat.one_le_pow _ _ (by omega)
    omega
  have h₁₁ : c-b ≤ d := by omega
  refine ⟨d,by omega,by omega,?_,h₅,h₉,h₄.trans_le (Nat.mul_le_mul hq
    (Nat.mul_le_mul h₁₁ h₃)),by omega⟩
  intro p hp'
  obtain ⟨h₁₂,h₁₃⟩ := h p (hp p hp').1 (hp p hp').2
  exact ⟨h₁₂.trans_le (Nat.mul_le_mul_left _ (by omega)),
    (Nat.mul_le_mul_left _ hd₂).trans_lt h₁₃,h₁ p hp'⟩

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.build
