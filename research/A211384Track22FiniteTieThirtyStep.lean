import A211384Track22FiniteTieThirty

/-!
# Simultaneous large multipliers at the smaller doubled terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_thirty_multipliers (hx : 0<x) (hc : ThreePrimesOnly 2 3 5 x)
    (hm : a (2*(30*x))=modulus (2*(30*x)))
    (hu : a (30*x-1)<2*Q 2 (30*x)) :
    a (6*x/5)<2*multiplier (12*x) ∧ a (6*x)<2*Q 2 (10*x) ∧
    (¬3∣x → a (6*x)<2*multiplier (20*x)) := by
  have h₁ (j y : Nat) (hj : IsPrime j) (h₂ : j≠2) (h₃ : j≠5)
      (he : 30*x=j*y) : Q 2 y∣Q 2 (10*x) := by
    have := hc _ hj (by rw [show 2*(3*(5*x))=30*x by omega];exact ⟨y,he⟩)
    have ha : j=3 := by omega
    rw [ha] at he
    rw [show y=10*x by omega]
  have h₄ := tie_missing_pair hm (by omega) fivePrime (by omega : 0<6*x) (by omega)
    (by omega : 0<10*x) h₁ (by omega) hu (by omega) (by decide)
  rw [show min (10*x) (6*x/5)=6*x/5 by omega,show 2*(6*x)=12*x by omega] at h₄
  have h₅ := small_thirty_cost hx hc hm
  have hi := Nat.lt_of_le_of_lt (term_mono (by omega : 12*x≤30*x-1)) hu
  have hh := Nat.mul_lt_mul_of_pos_right hi
    (Nat.mul_pos (positive (by omega : 0<6*x)) (positive (by omega : 0<10*x)))
  rw [Nat.mul_assoc,←Nat.mul_assoc (Q ..)] at hh
  have ha := Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left _ h₅)
  rw [Nat.mul_left_comm 2] at ha
  have hb := Nat.lt_of_mul_lt_mul_left ha
  rw [show 20*x=2*(10*x) by omega,←quot 2 (10*x),←Nat.mul_assoc] at hb
  refine ⟨h₄,Nat.lt_of_mul_lt_mul_right hb,?_⟩
  intro ho
  have ht := tie_multiplier_cost hm (by omega) threePrime (by omega : 0<10*x)
    (by rw [Nat.pow_one];omega : 30*x=3^1*(10*x)) (by omega) (by omega : 0<6*x)
    (by
      intro j y hj h₂ h₃ he
      have := hc _ hj (by rw [show 2*(3*(5*x))=30*x by omega];exact ⟨y,he⟩)
      have ha' : j=5 := by omega
      rw [ha'] at he
      rw [show y=6*x by omega]) (by omega) hu
  rwa [spanBucketCost,spanBucketCost,Nat.pow_zero,Nat.one_mul,Nat.mul_one,
    show 2*(10*x)=20*x by omega] at ht

end A211384Rounding
#print axioms A211384Rounding.tie_thirty_multipliers
