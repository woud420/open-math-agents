import A211384Track22FiniteRungRepeat

/-!
# Retaining all lower endpoints in a count of prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem RungCover.full (hz : 0<z) (w : Nat) :
    RungCover z w (∏ s∈z.primeFactors,a (w*(z/s))) := by
  intro s i hs he
  have ht : s∈z.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp hs,⟨i,he⟩,by omega⟩
  have hi : z/s=i := by rw [he,Nat.mul_div_cancel_left _ (by have := hs.large;omega)]
  rw [←hi]
  exact Finset.dvd_prod_of_mem (fun s=>a (w*(z/s))) ht

theorem rung_lower_product (hz : 0<z) (hw : 0<w)
    (he : ∀ b, RungCover z w b → a (w*z)∣b) :
    a (w*z)≤∏ s∈z.primeFactors,a (w*(z/s)) :=
  Nat.le_of_dvd (Finset.prod_pos fun _ hs=>positive (Nat.mul_pos hw (tie_mass_div hs).1))
    (he _ (RungCover.full hz _))

theorem rung_lower_quot {b' : Nat} (hz : 0<z) (hp : 0<p) (hw : 0<w)
    (he : ∀ b, RungCover z (p*w) b → b'∣b) (hb : b'=u*a (w*z)) :
    u≤∏ s∈z.primeFactors,Q p (w*(z/s)) := by
  have hd := he _ (rung_cost_cover p w z hz)
  rw [hb] at hd
  have hl := Nat.dvd_of_mul_dvd_mul_right (positive (Nat.mul_pos hw hz)) hd
  exact Nat.le_of_dvd (Finset.prod_pos fun _ hs=>q_pos hp (Nat.mul_pos hw (tie_mass_div hs).1)) hl

theorem Prior.rung_scale_count (h : Prior n) (hp : IsPrime p) (hz : 0<z) (hn : z≤n)
    (hs : SmallFour z) (hw : 0<w) (ht : ∀ r∈z.primeFactors,p^k*w<r) (ho : 2<p)
    (he : ∀ b, RungCover z w b → a (w*z)∣b)
    (hf : ∀ b, RungCover z (p*w) b → u*a (w*z)∣b) :
    u^k*a (w*z)≤a (z-1)^z.primeFactors.card := by
  have hd := rung_lower_quot hz (by omega) hw hf (u:=u) rfl
  exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hd _) (rung_lower_product hz hw he))
    (h.rung_product_upper hp hz hn hs hw ht ho)

end A211384Rounding
#print axioms A211384Rounding.RungCover.full
#print axioms A211384Rounding.rung_lower_product
#print axioms A211384Rounding.rung_lower_quot
#print axioms A211384Rounding.Prior.rung_scale_count
