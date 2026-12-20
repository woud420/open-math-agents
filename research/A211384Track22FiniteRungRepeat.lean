import A211384Track22FiniteRungQuot
import A211384Track22FiniteTieLiftScale

/-!
# Packing repeated quotients under a single earlier value
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rung_delete_gt (_hz : 0<z) (hs : SmallFour z) (hr : r∈z.primeFactors) :
    1<z/r := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have he := Nat.mul_div_cancel' hd
  exact (small_four_not_prime (prime_iff.mpr hp) (tie_mass_div hr).1
    (by rwa [he])).1

theorem Prior.rung_repeat (h : Prior n) (hp : IsPrime p) (hz : 0<z) (hn : z≤n)
    (hs : SmallFour z) (hr : r∈z.primeFactors) (hw : 0<w)
    (ht : p^k*w<r) (ho : 2<p) :
    Q p (w*(z/r))^k*a (w*(z/r))≤a (z-1) := by
  have hi := rung_delete_gt hz hs hr
  have hx := Nat.lt_of_lt_of_le hi (Nat.le_mul_of_pos_left (z/r) hw)
  have hv := Nat.mul_lt_mul_of_pos_right ht (by omega : 0<z/r)
  rw [Nat.mul_assoc,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1] at hv
  have he := h.tie_lift_repeat (by omega : 0<p) (odd_prime_not_even hp ho) hx
    (by decide : 0<1) (t:=k) (by rw [Nat.one_mul];omega)
  rw [Nat.one_mul] at he
  exact Nat.le_trans he (term_mono (by omega))

theorem Prior.rung_product_upper (h : Prior n) (hp : IsPrime p) (hz : 0<z) (hn : z≤n)
    (hs : SmallFour z) (hw : 0<w) (ht : ∀ r∈z.primeFactors,p^k*w<r) (ho : 2<p) :
    (∏ r∈z.primeFactors,Q p (w*(z/r)))^k *
      (∏ r∈z.primeFactors,a (w*(z/r))) ≤ a (z-1)^z.primeFactors.card := by
  rw [←Finset.prod_pow,←Finset.prod_mul_distrib,←Finset.prod_const]
  exact Finset.prod_le_prod' (fun r hr=>h.rung_repeat hp hz hn hs hr hw (ht r hr) ho)

end A211384Rounding
#print axioms A211384Rounding.rung_delete_gt
#print axioms A211384Rounding.Prior.rung_repeat
#print axioms A211384Rounding.Prior.rung_product_upper
