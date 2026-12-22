import A211384Track22ActualContact
import A211384Track22Spacing

/-!
# Square growth along the powers of one integer
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- Ratios of consecutive entries on the power sequence. -/
def R (b k : ℕ) := Q b (b^k)

theorem R_eq (b k : ℕ) : R b k * a (b^k) = a (b^(k+1)) := by
  rw [R,quot,←Nat.pow_succ']

theorem R_pos (hb : 0 < b) (k : ℕ) : 0 < R b k :=
  q_pos hb (Nat.pow_pos hb)

def Good (b c i : ℕ) : Prop :=
  c * a (b^(i+1)) ^ 2 < a (b^(2*i))

/-- At a transition only two later ratio values need to be compared. -/
theorem Good.succ (h : Good b c i) (hb : 0 < b)
    (hr : R b (i+1)^2 ≤ R b (2*i+1)*R b (2*i)) :
    Good b c (i+1) := by
  have h₀ := Nat.pow_pos (n:=2) (R_pos hb (i+1))
  unfold Good at h ⊢
  have ht := (Nat.mul_lt_mul_of_pos_left h h₀).trans_le
    (Nat.mul_le_mul_right _ hr)
  rw [Nat.mul_left_comm,←Nat.mul_pow,R_eq,Nat.mul_assoc (R b (2*i+1)),R_eq,R_eq] at ht
  rwa [show 2*(i+1)=2*i+1+1 by omega]

theorem Good.square (h : Good b c i) (hl : b^i ≤ x) (hu : x ≤ b^(i+1)) :
    c * a x^2 < a (x^2) := by
  have hv : b^(2*i) ≤ x^2 := by
    rw [Nat.mul_comm 2, Nat.pow_mul]
    exact Nat.pow_le_pow_left hl _
  exact ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left (term_mono hu) _)).trans_lt h).trans_le
    (term_mono hv)

theorem start (hb : 0 < b)
    (hi : 1 ≤ i) (hs : ∀ k, i < k → k < 2*i → R b i ≤ R b k)
    (hc : c*a (b^(i+1)) < R b i^(i-1)) :
    Good b c i := by
  have hx (j : ℕ) (hj : j ≤ i-1) :
      R b i^j*a (b^(i+1)) ≤ a (b^(i+1+j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ',Nat.mul_assoc]
      have ha := hs (i+1+j) (by omega) (by omega)
      exact (Nat.mul_le_mul ha (ih (by omega))).trans_eq (R_eq ..)
  have hh := (Nat.mul_lt_mul_of_pos_right hc (positive (Nat.pow_pos hb))).trans_le
    (hx _ (Nat.le_refl _))
  rw [Nat.mul_assoc,←Nat.pow_two,show i+1+(i-1)=2*i by omega] at hh
  exact hh

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.R_eq
#print axioms A211384Rounding.LastFall.Good.succ
#print axioms A211384Rounding.LastFall.Good.square
#print axioms A211384Rounding.LastFall.start
