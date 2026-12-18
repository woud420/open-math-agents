import A211384Aligned21Costs

/-!
# A quadratic cost for any rise at a divisor of the upper cofactor
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem rise_cost (h : Aligned n p q l V) (hl : r*s=l+1)
    (hh : mult s (p-1)< mult s p) :
    let A := mult s (p-1)
    let B := mult s p
    let C := A211384Greedy.cost (s*(p-1)) s
    A*B≤(V+1)*(B-A) ∧ A*B*a (p-1)+(V+1)*B≤(V+1)*C := by
  intro A B C
  have hp := h.odd
  have hs := Nat.pos_of_mul_pos_left (by rw [hl];omega : 0<r*s)
  have prod (x : ℕ) (hx : 0<x) :
      mult (l+1) x=mult r (s*x)*mult s x := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hx)
    rw [←mult_eq,mul_assoc,←mult_eq,←mult_eq,←hl,mul_assoc]
  have h₀ : V+1=mult r (s*(p-1))*A := h.quotients.2.2.1.symm.trans (prod _ (by omega))
  have h₁ : V+1=mult r (s*p)*B := h.quotients.1.symm.trans (prod _ h.left.pos)
  have h₂ : A*B≤(V+1)*(B-A) := by
    have h₃ := Nat.mul_le_mul_right (A*B) ((h.reverse_factor hl).2.2.mpr hh)
    rw [Nat.succ_mul,←mul_assoc,←mul_assoc,mul_right_comm (mult r (s*p)),←h₀,←h₁] at h₃
    rw [Nat.mul_sub];omega
  refine ⟨h₂,?_⟩
  have h₃ := cost_bound (show 2≤ s*(p-1) from (show 2≤p-1 by omega).trans
    (Nat.le_mul_of_pos_left _ hs)) s
  rw [←Nat.mul_succ,show (p-1).succ=p by omega,mult_eq s p,mult_eq s (p-1),
    OMA.A211384.prime_increment _ hp h.left,mul_add,mul_one] at h₃
  have h₄ : (B-A)*a (p-1)+B≤C := by
    have := Nat.mul_le_mul_right (a (p-1)) hh.le
    rw [Nat.sub_mul];unfold A B C;omega
  have h₅ := Nat.mul_le_mul_left (V+1) h₄
  rw [mul_add,←mul_assoc] at h₅
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ h₂) _).trans h₅

theorem rise_test (h : Aligned n p q l V) (hl : r*s=l+1)
    (hc : (V+1)*A211384Greedy.cost (s*(p-1)) s ≤ mult s (p-1)^2*a (p-1)) :
    mult s p=mult s (p-1) ∧ a s∣ mult s p := by
  have h₀ := (h.reverse_factor hl).2.1
  have h₁ : mult s (p-1)=mult s p := by
    by_contra! hh
    have hh' := lt_of_le_of_ne h₀ hh
    have h₂ := (h.rise_cost hl hh').2
    have h₃ := Nat.mul_le_mul_right (a (p-1)) (Nat.mul_le_mul_left (mult s (p-1)) h₀)
    rw [←sq] at h₃
    have h₄ := Nat.mul_pos (by omega : 0<V+1) (by omega : 0< mult s p)
    omega
  exact ⟨h₁.symm,scale_constant_dvd h.odd h.left h₁⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.rise_cost
#print axioms A211384Reflect19.Aligned.rise_test
