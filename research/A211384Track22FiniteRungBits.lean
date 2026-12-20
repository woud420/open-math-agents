import A211384Track22FiniteTieMassDescent
import A211384Track22FiniteRungDescent

/-!
# Local bit length of a scaled prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def rungBits (v z : Nat) := ∑ s∈z.primeFactors, tieBits (v*(z/s))

theorem rung_bits_prod (hz : 0<z) (hv : 0<v)
    (h : ∀ b, RungCover z v b → modulus (v*z)∣b) :
    modulus (v*z)≤2^rungBits v z := by
  let f := fun s=>a (v*(z/s))
  have he : RungCover z v (∏ s∈z.primeFactors, f s) := by
    intro s i hs hi
    have hu := hs.large
    have ht : s∈z.primeFactors := Nat.mem_primeFactors.mpr
      ⟨prime_iff.mp hs,⟨i,hi⟩,by omega⟩
    have hf : f s=a (v*i) := by unfold f;rw [hi,Nat.mul_div_cancel_left _ (by omega)]
    rw [←hf]
    exact Finset.dvd_prod_of_mem f ht
  apply Nat.le_trans (Nat.le_of_dvd
    (Finset.prod_pos fun _ hs=>positive (Nat.mul_pos hv (tie_mass_div hs).1)) (h _ he))
  rw [rungBits,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun _ _=>Nat.lt_log2_self.le)

theorem rung_bits_local (hz : 0<z) (hv : 0<v)
    (h : ∀ b, RungCover z v b → modulus (v*z)∣b)
    (hk : 0<k) (hh : 2^k≤modulus (v*z)) (ht : 2≤t) (hs : ∀ s∈z.primeFactors, t<s) :
    ∃ s∈z.primeFactors, k^2*(t-1)≤tieBits (v*(z/s))^2*s^3 := by
  have hm : k≤rungBits v z := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_trans hh (rung_bits_prod hz hv h))
  by_contra! he
  have hpos := Nat.mul_pos (Nat.pow_pos hk (n:=2)) (by omega : 0<t-1)
  have hb := tie_mass_tail (s:=z.primeFactors) (f:=fun s=>tieBits (v*(z/s)))
    (y:=k^2*(t-1)-1) (fun s hs=>by have := he s hs;omega)
    (fun _ hs=>(Nat.mem_primeFactors.mp hs).1) ht hs
  have hh' := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 2)) hb
  omega

end A211384Rounding
#print axioms A211384Rounding.rung_bits_prod
#print axioms A211384Rounding.rung_bits_local
