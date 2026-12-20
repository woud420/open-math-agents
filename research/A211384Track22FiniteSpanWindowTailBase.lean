import A211384Track22FiniteSpanWindowTail

/-!
# Shifting a product from a fixed or variable lower endpoint
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem Prior.span_charge_base (h : Prior n) (hp : IsPrime p) (hh : 2<p)
    (hl : ∀ i∈l, 1< i) (_hk : 1<k) (hn : k<n)
    (hh' : p*(1*spanCharge p l)≤k) (_hu : 1<u) (hu' : u≤k) (hv : ∀ i∈l, u≤ i) :
    fee p l*a u≤a k := by
  have he : p=2 ∧ 1=2 ∨ p≠2 ∧ 1=1 := by omega
  induction l generalizing k with
  | nil =>
    rw [fee_nil,Nat.one_mul]
    exact term_mono hu'
  | cons d l ih =>
    have hd := hl d (.head _)
    obtain ⟨u,hu,ho,h₁,h₂⟩ := span_raise_prime hd he (p*(1*spanCharge p l))
    have h₃ := Nat.lt_of_lt_of_le hd (Nat.le_mul_of_pos_left d hu)
    rw [spanCharge,Nat.mul_add,Nat.mul_left_comm 1 p,Nat.add_comm] at hh'
    have h₄ := Nat.le_trans (Nat.mul_le_mul_left p h₂) hh'
    have h₅ := Nat.le_mul_of_pos_left (u*d) (by omega : 0<p)
    have h₆ := ih (fun _ hi=>hl _ (.tail _ hi)) h₃ (by omega) h₁
      (by have := hv d (.head _);exact Nat.le_trans this (Nat.le_mul_of_pos_left d hu)) (fun _ hi=>hv _ (.tail _ hi))
    have h₇ := h.scale hp hd hu ho (by omega)
    rw [fee_cons,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul h₇ h₆) (by rw [quot];exact term_mono h₄)


theorem Prior.span_tail_apply (h : Prior n) (hl : ∀ i∈l, 1< i)
    (_hx : 1<x) (hn : k<n) (hh : 3^l.length*x+3*spanCharge 3 l≤k) :
    fee 3 l*a x≤a k := by
  induction l generalizing k with
  | nil =>
    rw [fee_nil,Nat.one_mul]
    simp only [List.length_nil,Nat.pow_zero,spanCharge] at hh
    exact term_mono (by omega)
  | cons d l ih =>
    have hd := hl d (.head _)
    let y := 3^l.length*x+3*spanCharge 3 l
    have h₀ := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0<3) (n:=l.length))
    obtain ⟨u,hu,ho,h₁,h₂,_⟩ := span_raise hd (by decide : 3≠2) y
    have h₃ : 3*(u*d)≤k := by
      rw [spanCharge,List.length_cons,Nat.pow_succ',Nat.mul_assoc] at hh
      unfold y at h₂
      omega
    have h₄ := h.scale threePrime hd hu ho (by omega)
    have h₅ := ih (fun _ hi=>hl _ (.tail _ hi)) (by omega) h₁
    rw [fee_cons,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul h₄ h₅) (by rw [quot];exact term_mono h₃)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_charge_base
#print axioms A211384Rounding.Prior.span_tail_apply
