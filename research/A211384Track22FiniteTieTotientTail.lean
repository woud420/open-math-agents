import A211384Track22FiniteTieTotientMertens

/-!
# Telescoping the higher powers in the reciprocal Euler product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open Finset

theorem tie_quadratic_tail (S : Finset ℕ) (h : ∀ p∈S,k<p) :
    k*(∏ p∈S, p^2) ≤ (k+1)*(∏ p∈S, (p-1)*(p+1)) := by
  induction S using Finset.induction_on_min generalizing k with
  | empty => simp
  | insert p S hp ih =>
    have hv := h _ (mem_insert_self ..)
    have hn : p∉S := fun ht => Nat.lt_irrefl p (hp p ht)
    have hd : k*p≤(k+1)*(p-1) := by
      have hq : p= (p-1)+1 := by omega
      calc
        _ = k*(p-1)+k := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,← hq]
        _ ≤ _ := by rw [Nat.succ_mul];omega
    rw [prod_insert hn,prod_insert hn]
    calc
      _ = k*p*(p*(∏ p∈S, p^2)) := by ring
      _ ≤ ((k+1)*(p-1))*((p+1)*(∏ p∈S, (p-1)*(p+1))) :=
        Nat.mul_le_mul hd (ih hp)
      _ = _ := by ring

theorem tie_euler_totient (x : ℕ) : (x : ℝ) ≤ 2*tieEuler x.primeFactors*x.totient := by
  let S := x.primeFactors
  have hs : ∀ p∈S, 1<p := fun p hp => (Nat.mem_primeFactors.mp hp).1.one_lt
  have hh := tie_quadratic_tail S hs
  rw [one_mul,prod_mul_distrib,prod_pow] at hh
  have hn : x*(∏ p∈S, p) ≤ 2*(∏ p∈S, (p+1))*x.totient := by
    apply Nat.le_of_mul_le_mul_right _ (prod_pos (s:=S) (f:=fun p=>p)
      (fun p hp=>by have := hs p hp;omega))
    calc
      _ = x*(∏ p∈S, p)^2 := by ring
      _ ≤ x*((1+1)*((∏ p∈S, (p-1))*(∏ p∈S, (p+1)))) := Nat.mul_le_mul_left x hh
      _ = 2*(∏ p∈S, (p+1))*(x*(∏ p∈S, (p-1))) := by ring
      _ = _ := by rw [←show x.totient*(∏ p∈S, p)=x*(∏ p∈S, (p-1)) from
                           Nat.totient_mul_prod_primeFactors x];ring
  have he : tieEuler S * (∏ p∈S, (p:ℝ)) = ∏ p∈S, ((p:ℝ)+1) := by
    unfold tieEuler
    rw [←prod_mul_distrib]
    refine prod_congr rfl ?_
    intro p hp
    have hp' : 0<(p:ℝ) := by exact_mod_cast (by have := hs p hp;omega : 0<p)
    rw [add_mul,one_mul,inv_mul_cancel₀ hp'.ne']
  apply le_of_mul_le_mul_right _ (prod_pos (s:=S) (f:=fun p:ℕ=>(p:ℝ))
    (fun p hp=> by exact_mod_cast (by have := hs p hp;omega : 0<p)))
  rw [show 2*tieEuler x.primeFactors*x.totient*(∏ p∈S, (p:ℝ))=
    2*(tieEuler S * (∏ p∈S, (p:ℝ)))*x.totient by dsimp [S];ring,he]
  rw [←Nat.cast_prod]
  exact_mod_cast hn

end A211384Rounding
#print axioms A211384Rounding.tie_quadratic_tail
#print axioms A211384Rounding.tie_euler_totient
