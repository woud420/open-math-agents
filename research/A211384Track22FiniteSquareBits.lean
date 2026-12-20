import A211384Track22FiniteSquareMesh

/-!
# Counting multiplicative losses by binary length

A drop from A to B satisfying (r+1)B ≤ rA separates the two numbers
even after rounding to r subdivisions per binary magnitude.
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def stationaryBits (r x : Nat) :=
  (Nat.log 2 x, r*x/(2^Nat.log 2 x))

theorem stationary_bits_ne (hy : 0<y)
    (hr : y≤r*(x-y)) : stationaryBits r x≠stationaryBits r y := by
  intro he
  have hh : Nat.log 2 x=Nat.log 2 y := congrArg Prod.fst he
  have hk : r*x/(2^Nat.log 2 x)=r*y/(2^Nat.log 2 y) := congrArg Prod.snd he
  rw [hh] at hk
  let j := 2^Nat.log 2 y
  have hj : j≤y := Nat.pow_log_le_self _ hy.ne'
  have hm := Nat.div_mul_le_self (r*y) j
  have hn := Nat.lt_mul_div_succ (r*x) (Nat.pow_pos (by decide : 0<2) (n:=Nat.log 2 y))
  rw [Nat.mul_succ,Nat.mul_comm _ (_ / _),hk] at hn
  rw [Nat.mul_sub] at hr
  unfold j at hm hj
  omega

theorem stationary_bits_lt (hr : 0<r) (ht : x≤t) :
    stationaryBits r x∈Finset.range (Nat.log 2 t+1) ×ˢ Finset.range (2*r) := by
  let j := 2^Nat.log 2 x
  have hh := Nat.lt_pow_succ_log_self (by decide : 1<2) x
  rw [Nat.pow_succ'] at hh
  refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) ht)),
    Finset.mem_range.mpr ?_⟩
  change r*x/j<2*r
  apply (Nat.div_lt_iff_lt_mul (by unfold j;exact Nat.pow_pos (by decide))).mpr
  rw [Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hh hr

end A211384Rounding
#print axioms A211384Rounding.stationary_bits_ne
#print axioms A211384Rounding.stationary_bits_lt
