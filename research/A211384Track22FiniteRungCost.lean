import A211384Track22FiniteRungBits

/-!
# Subtracting the shared lower term at every prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def rungCost (u w i : Nat) :=
  tieBits (u*(w*i)) - (a (w*i)).log2

theorem rung_cost_upper (hu : 0<u) (hw : 0<w) (hi : 0< i) :
    Q u (w*i)<2^rungCost u w i := by
  have hv := positive (Nat.mul_pos hw hi)
  have ht := Nat.log2_self_le hv.ne'
  have he : a (u*(w*i))<2^(tieBits (u*(w*i))) := Nat.lt_log2_self
  have hh := Nat.le_trans ht (term_mono (Nat.le_mul_of_pos_left _ hu))
  have hl := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt hh he)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (w*i))
  rw [quot]
  apply Nat.lt_of_lt_of_le he
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ ht)
  rw [←Nat.pow_add,rungCost,Nat.sub_add_cancel hl.le]

theorem rung_cost_cover (u w z : Nat) (hz : 0<z) :
    RungCover z (u*w) ((∏ s∈z.primeFactors, Q u (w*(z/s)))*a (w*z)) := by
  intro s i hs he
  have hu := hs.large
  have ht : s∈z.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp hs,⟨i,he⟩,by omega⟩
  have hh := Finset.dvd_prod_of_mem (fun s=>Q u (w*(z/s))) ht
  have hi : z/s=i := by rw [he,Nat.mul_div_cancel_left _ (by omega)]
  rw [hi] at hh
  rw [Nat.mul_assoc,←quot]
  exact Nat.mul_dvd_mul hh (divides (Nat.mul_dvd_mul_left _ (by
    rw [he];exact Nat.dvd_mul_left ..)))

theorem rung_cost_prod (hz : 0<z) (hu : 0<u) (hw : 0<w)
    (h : ∀ b, RungCover z (u*w) b → modulus (u*w*z)∣b) :
    modulus (u*w*z)≤2^(∑ s∈z.primeFactors, rungCost u w (z/s))*a (w*z) := by
  have ht := h _ (rung_cost_cover u w z hz)
  have hv := Nat.mul_pos (Finset.prod_pos (s:=z.primeFactors)
    (fun _ hs=>q_pos hu (Nat.mul_pos hw (tie_mass_div hs).1))) (positive (Nat.mul_pos hw hz))
  apply Nat.le_trans (Nat.le_of_dvd hv ht)
  rw [←Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul_right _ (Finset.prod_le_prod' (fun _ hs=>
    (rung_cost_upper hu hw (tie_mass_div hs).1).le))

end A211384Rounding
#print axioms A211384Rounding.rung_cost_upper
#print axioms A211384Rounding.rung_cost_cover
#print axioms A211384Rounding.rung_cost_prod
