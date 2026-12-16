import A211384GrowthTripleHighFloors

/-!
# Losses at the fixed multipliers 5, 7 and 11

Doubling at n compresses every interval [2pt,3pt] inside [n,2n].
Three shorter intervals [2t,3t] cover a tripling. Since the interval
choices are independent, an entire interval of t gives the same loss.
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 1500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y k C t : ℕ}

def Squeeze (p t C : ℕ) : Prop := C * mult p (3*t) < mult p (2*t)

theorem squeeze (hv : mult 2 n=2) (h₁ : n ≤ p*(2*t))
    (h₂ : p*(3*t)<2*n) (ht : 2*C*a (2*t) ≤ a (3*t)) :
    Squeeze p t C := by
  have h₀ := increasing h₂
  rw [mult_eq 2 n,hv] at h₀
  have h₃ := h₀.trans_le (Nat.mul_le_mul_left 2 (increasing.monotone h₁))
  rw [mult_eq p (2*t), mult_eq p (3*t)] at h₃
  apply Nat.lt_of_mul_lt_mul_right (a:= 2*a (2*t))
  calc
    _ = mult p (3*t) * (2*C*a (2*t)) := by ring
    _ ≤ mult p (3*t) * a (3*t) := Nat.mul_le_mul_left _ ht
    _ < _ := h₃.trans_eq (by ring)

def Band (n p L H C : ℕ) : Prop :=
  ∀ t, L*n ≤ 1000*t → 1000*t ≤ H*n →
    n ≤ p*(2*t) ∧ p*(3*t)<2*n ∧ Squeeze p t C

theorem bands (hn : 2500000<n) (hv : mult 2 n=2)
    (hf : ∀ t, 58*n ≤ 1000*t → 1000*t ≤ 60*n → (2*C)^3 ≤ mult 3 (2*t)) :
    Band n 11 58 60 C ∨ Band n 7 82 84 C ∨ Band n 5 120 122 C := by
  by_contra! h
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨x,hx,hx',hh⟩ : ∃ x, 58*n≤1000*x ∧ 1000*x≤60*n ∧ a (3*x)<2*C*a (2*x) := by
    by_contra! hh
    exact h₁ fun x hx hx' => ⟨by omega,by omega,
      squeeze hv (by omega) (by omega) (hh x hx hx')⟩
  obtain ⟨y,hy,hy',hi⟩ : ∃ y, 82*n≤1000*y ∧ 1000*y≤84*n ∧ a (3*y)<2*C*a (2*y) := by
    by_contra! hi
    exact h₂ fun y hy hy' => ⟨by omega,by omega,
      squeeze hv (by omega) (by omega) (hi y hy hy')⟩
  obtain ⟨z,hz,hz',hj⟩ : ∃ z, 120*n≤1000*z ∧ 1000*z≤122*n ∧ a (3*z)<2*C*a (2*z) := by
    by_contra! hj
    exact h₃ fun z hz hz' => ⟨by omega,by omega,
      squeeze hv (by omega) (by omega) (hj z hz hz')⟩
  have h₄ := (increasing.monotone (show 2*y≤3*x by omega)).trans hh.le
  have h₅ := (increasing.monotone (show 2*z≤3*y by omega)).trans
    (hi.le.trans (Nat.mul_le_mul_left _ h₄))
  have h₆ := (increasing.monotone (show 3*(2*x)≤3*z by omega)).trans_lt
    (hj.trans_le (Nat.mul_le_mul_left _ h₅))
  have h₇ := Nat.mul_le_mul_right (a (2*x)) (hf x hx hx')
  rw [←mult_eq] at h₇
  exact h₆.not_ge ((show _ = (2*C)^3*a (2*x) by ring).trans_le h₇)

theorem fixed_bands (hn : 7≤n) (hv : mult 2 n=2) :
    Decrease (2*n) ∨ Band n 11 58 60 (2^41) ∨ Band n 7 82 84 (2^41) ∨
      Band n 5 120 122 (2^41) := by
  by_cases he : Decrease (2*n)
  · exact .inl he
  right
  have h := low_double hn hv
  apply bands h hv
  intro t ht ht'
  exact le_trans (by decide) (high_triple he (by omega) (by omega))

end A211384Jump17
#print axioms A211384Jump17.squeeze
#print axioms A211384Jump17.bands
#print axioms A211384Jump17.fixed_bands
