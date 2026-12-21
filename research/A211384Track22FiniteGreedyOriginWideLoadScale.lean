import A211384Track22FiniteGreedyOriginWideLoad

/-!
# Scaling the common index to both prime quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K T : Finset Nat}

theorem origin_load_lower (hr : ∀ r∈K,2*p+1≤r*r) (hm : 2*m≤K.card) :
    (2*p+1)^m≤∏ r∈K,r := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←Nat.pow_mul,Nat.mul_comm m,←Finset.prod_pow]
  apply le_trans (Nat.pow_le_pow_right (by omega) hm)
  rw [←Finset.prod_const]
  exact Finset.prod_le_prod' fun r h=>by rw [sq];exact hr r h

theorem origin_load_scale (hr : ∀ r∈K,2*p+1≤r*r)
    (hm : 2*(m+1)≤K.card) (hd : (∏ r∈K,r)∣z) :
    (2*p+1)^m*(p*(z/(∏ r∈K,r)))≤z := by
  have h₁ := origin_load_lower hr hm
  rw [Nat.pow_succ] at h₁
  rw [←Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
    (show p≤2*p+1 by omega)) h₁)) (le_of_eq (Nat.mul_div_cancel' hd))

theorem Prior.origin_load_twin (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (_hz : 1<z) (hn : z≤n) (hm : (2*p+1)^m*(p*x)≤z)
    (hd : u∣p*p*x) (hu : 0<u) (hx' : x∣z) :
    residual (a u) (a z)^m≤a (z-1)^2 := by
  have hp' := hp.large
  have he := Nat.le_mul_of_pos_left x (by omega : 0<p)
  have h₁ := h.span_repeat_strict hp hx (le_trans (Nat.mul_le_mul_left _ he) hm) hn
  have h₂ := h.span_repeat_strict hp (by omega : 1<p*x) hm hn
  have h₃ : residual (a u) (a z)∣Q p (p*x)*Q p x := by
    rw [residual_spec (positive hu),Nat.mul_assoc]
    have h₄ := Nat.mul_dvd_mul_left (Q p (p*x)) (Nat.mul_dvd_mul_left (Q p x) (divides hx'))
    rw [quot,quot,←Nat.mul_assoc p] at h₄
    exact Nat.dvd_trans (divides hd) h₄
  have h₅ := Nat.le_of_dvd (Nat.mul_pos (q_pos (by omega) (by omega))
    (q_pos (by omega) (by omega))) h₃
  apply le_trans (Nat.pow_le_pow_left h₅ m)
  rw [Nat.mul_pow,sq]
  exact Nat.mul_le_mul h₂ h₁

end A211384Rounding
#print axioms A211384Rounding.origin_load_lower
#print axioms A211384Rounding.origin_load_scale
#print axioms A211384Rounding.Prior.origin_load_twin
