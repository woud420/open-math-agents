import A211384Track22ActualReduce

/-!
# Uniform comparison at unequal factors on one power sequence
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def Band (b i k : ℕ) := ∀ j, i ≤ j → j+1 < k → R b j ≤ R b (j+1)

theorem Band.ordered (h : Band b i k) (hl : i ≤ l) (hr : l ≤ r) (hu : r < k) :
    R b l ≤ R b r := by
  induction r with
  | zero => rw [show l=0 by omega]
  | succ r ih =>
    by_cases he : l=r+1
    · rw [he]
    exact (ih (by omega) (by omega)).trans (h r (by omega) hu)

def Product (b c l r : ℕ) := c*a (b^(l+1))*a (b^(r+1)) < a (b^(l+r))

theorem Product.symm (h : Product b c l r) : Product b c r l := by
  unfold Product at *
  rwa [Nat.mul_right_comm,Nat.add_comm r l]

theorem Product.increase (h : Product b c l r) (hb : 0 < b)
    (hr : R b (r+1) ≤ R b (l+r)) : Product b c l (r+1) := by
  unfold Product at *
  have ht := (Nat.mul_lt_mul_of_pos_left h (R_pos hb (r+1))).trans_le
    (Nat.mul_le_mul_right _ hr)
  rw [Nat.mul_left_comm,R_eq,R_eq] at ht
  exact ht

theorem Band.product (h : Band b i (l+r)) (hb : 0 < b)
    (hi : 1 ≤ i) (hl : i ≤ l) (hr : i ≤ r)
    (hc : c*a (b^(i+1)) < R b i^(i-1)) :
    Product b c l r := by
  have initial : Product b c i i := by
    have hh := start hb hi (fun j hj hu =>
      h.ordered (Nat.le_refl _) hj.le (by omega)) hc
    unfold Good at hh
    rw [Nat.pow_two,Nat.two_mul,←Nat.mul_assoc] at hh
    exact hh
  have step (x y : ℕ) (hx : i ≤ x) (hy : i ≤ y) (hu : x+y ≤ l+r)
      (hs : Product b c x i) : Product b c x y := by
    induction y with
    | zero => omega
    | succ y ih =>
      by_cases hf : y+1=i
      · rwa [hf]
      exact (ih (by omega) (by omega)).increase hb
        (h.ordered (by omega) (by omega) (by omega))
  exact step l r hl hr (Nat.le_refl _)
    (step i l (Nat.le_refl _) hl (by omega) initial).symm

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Band.ordered
#print axioms A211384Rounding.LastFall.Product.symm
#print axioms A211384Rounding.LastFall.Product.increase
#print axioms A211384Rounding.LastFall.Band.product
