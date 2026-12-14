import A211384GreedySpaced

/-!
# Quotients above the predecessor term along a divisor chain
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


def extra (d x : ℕ) := mult d x - a (d-1)

theorem lifted {d x n : ℕ} (hd : 2≤d) (hx : 0<x)
    (hn : Bad n) (hb : d-1∣n-1) (h : x∣n) :
    0<extra d x ∧ a (d*x)=a x*(a (d-1)+extra d x) := by
  have h₀ : (a x).Coprime (a (d-1)) := by
    have h' : (a n).Coprime (a (n-1)) := by rw [hn.2.2.2.2];simp
    exact (h'.of_dvd_left (term_dvd h)).of_dvd_right (term_dvd hb)
  have h₁ := h₀.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left x (d-1)))
    (term_dvd (dvd_mul_right (d-1) x))
  have h₂ := (Nat.le_of_dvd (pos _ (Nat.mul_pos (by omega) hx)) h₁).trans_lt
    (increasing (Nat.mul_lt_mul_of_pos_right (show d-1<d by omega) hx))
  rw [mult_eq,mul_comm (mult d x)] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_left h₂
  exact ⟨Nat.sub_pos_of_lt h₃,by rw [extra,Nat.add_sub_of_le h₃.le,mult_eq,mul_comm]⟩

def offsets (d m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => offsets d m k * extra d (d^k*m)

theorem chain_terms {n d m k : ℕ} (hd : 2≤d) (hm : 0<m) (hn : Bad n)
    (hb : d-1∣n-1) (h : d^k*m∣n) :
    0<offsets d m k ∧ a (d^k*m) ≡ a m*offsets d m k [MOD a (d-1)] ∧
    a m*(a (d-1)+1)^k≤a (d^k*m) := by
  induction k with
  | zero => simp [offsets,Nat.ModEq]
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h ⊢
    have ht := (dvd_mul_left (d^k*m) d).trans h
    obtain ⟨h₀,h₁,h₂⟩ := ih ht
    obtain ⟨h₃,h₄⟩ := lifted hd (Nat.mul_pos (pow_pos (by omega) k) hm) hn hb ht
    rw [h₄,offsets,←mul_assoc (a m) (offsets d m k),pow_succ,←mul_assoc (a m)]
    exact ⟨Nat.mul_pos h₀ h₃,h₁.mul (by simp [Nat.ModEq]),
      Nat.mul_le_mul h₂ (by omega)⟩

#print axioms lifted
#print axioms chain_terms
end A211384Greedy
