import A211384Track22RecoverLedger

/-!
# Counting the two exponents and the power of two at a fixed larger prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem HighRatio.column {S : Finset ℕ} (h : HighRatio w) (ha : Prior n) (hn : w < n)
    (hk : 18 ≤ k) (hw : 2^(k-1) ≤ w.log2) (hu : w.log2 < 2^k)
    (hl : ∀ x ∈ S, x ≤ w ∧ Twin x s r) :
    8*r^3 * (∑ x ∈ S, modulus (2*x)) ≤ a (2*w) := by
  have hc := twin_digits hu hl
  have hd (x) (hx : x ∈ S) : (2^k)^3*(8*r^3 * modulus (2*x)) ≤ a (2*w) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm _ 8]
    exact h.twin_mod ha hn hk hw (hl x hx).1 (hl x hx).2
  have hh := Finset.sum_le_card_nsmul S _ _ hd
  rw [←Finset.mul_sum,←Finset.mul_sum,smul_eq_mul] at hh
  have he := hh.trans (Nat.mul_le_mul_right _ hc)
  exact Nat.le_of_mul_le_mul_left he (by positivity)

theorem HighRatio.row_sum {S : Finset ℕ} (h : HighRatio w) (ha : Prior n) (hn : w < n)
    (hk : 18 ≤ k) (hw : 2^(k-1) ≤ w.log2) (hu : w.log2 < 2^k)
    (hr : 2 ≤ r) (hl : ∀ x ∈ S, ∃ s, x ≤ w ∧ Twin x s r) :
    8*r^2 * (∑ x ∈ S, modulus (2*x)) ≤ a (2*w) := by
  classical
  choose! f hf using hl
  have hm (x) (hx : x ∈ S) : f x ∈ range r := mem_range.mpr (hf x hx).2.2.1
  have hb (s) (_ : s ∈ range r) :
      8*r^3*(∑ x ∈ S.filter (fun x => f x=s), modulus (2*x)) ≤ a (2*w) := by
    apply h.column (s:=s) ha hn hk hw hu
    intro x hx
    obtain ⟨hh,he⟩ := mem_filter.mp hx
    rw [←he]
    exact hf x hh
  have he := Finset.sum_le_card_nsmul (range r) _ _ hb
  rw [←Finset.mul_sum,sum_fiberwise_of_maps_to hm,card_range,smul_eq_mul,
    Nat.pow_succ r 2,Nat.mul_comm _ r,Nat.mul_left_comm 8 r,Nat.mul_assoc r] at he
  exact Nat.le_of_mul_le_mul_left he (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.HighRatio.column
#print axioms A211384Rounding.LastFall.HighRatio.row_sum
