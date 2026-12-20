import A211384Track22FiniteSpanWindowCharge

/-!
# Price of a list of deletions bounded by a single sequence value
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem Prior.span_charge_list (h : Prior n) (hp : IsPrime p) (he : p=2 ∧ b=2 ∨ p≠2 ∧ b=1)
    (hl : ∀ i∈l, 1< i) (hk : 1<k) (hn : k<n)
    (hh : p*(b*spanCharge p l)≤k) :
    fee p l*a 2≤a k := by
  have hp' := hp.large
  have hr : 0<b := by omega
  induction l generalizing k with
  | nil =>
    rw [fee_nil,Nat.one_mul]
    exact term_mono hk
  | cons d l ih =>
    have hd := hl d (.head _)
    obtain ⟨u,hu,ho,h₁,h₂⟩ := span_raise_prime hd he (p*(b*spanCharge p l))
    have h₃ := Nat.lt_of_lt_of_le hd (Nat.le_mul_of_pos_left d hu)
    rw [spanCharge,Nat.mul_add,Nat.mul_left_comm b p,Nat.add_comm] at hh
    have h₄ := Nat.le_trans (Nat.mul_le_mul_left p h₂) hh
    have h₅ := Nat.le_mul_of_pos_left (u*d) (by omega : 0<p)
    have h₆ := ih (fun _ hi=>hl _ (.tail _ hi)) h₃ (by omega) h₁
    have h₇ := h.scale hp hd hu ho (by omega)
    rw [fee_cons,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul h₇ h₆) (by rw [quot];exact term_mono h₄)

theorem span_charge_mono (hp : 1<p) : spanCharge p l≤spanCharge p (d::l) := by
  rw [spanCharge]
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<p)) (Nat.le_add_left ..)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_charge_list
#print axioms A211384Rounding.span_charge_mono
