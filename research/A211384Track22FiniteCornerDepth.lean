import A211384Track22FiniteCornerIdentity
import A211384Track22FiniteTieSliceOwner

/-!
# A full pair uses at least half the available divisor chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerBound (p q z u : Nat) :=
  ∀ d, CornerIndex z d → lossDiv p q d∣u

theorem corner_common (hp : 0<p) (hq : 0<q) (hz : 0<z) (hb : CornerBound p q z u)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (he : Nat.lcm i j≠z) :
    cornerRaw p q z i j∣u := by
  have hd := Nat.lcm_dvd hi.2.2 hj.2.2
  have ht := Nat.le_of_dvd hz hd
  have hh := Nat.lcm_pos hi.1 hj.1
  exact Nat.dvd_trans (corner_earlier hp hq hi.1 hj.1 hh (by omega) hd
    (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..)) (hb _ ⟨hh,by omega,hd⟩)

def CornerFull (p q z b : Nat) :=
  ∀ i j, CornerIndex z i → CornerIndex z j → Nat.lcm i j=z → cornerNew p q z i j∣b

theorem CornerPrior.depth (h : CornerPrior z i j u v) (hi : CornerIndex z i)
    (hj : CornerIndex z j) : u.log2+v.log2< i.log2+j.log2 := by
  obtain ⟨hu,hv,h₁,h₂,hl⟩ := h
  have he := Nat.le_of_dvd hi.1 h₁
  have hf := Nat.le_of_dvd hj.1 h₂
  by_cases hd : u< i
  · exact Nat.add_lt_add_of_lt_of_le (tie_log_drop hu.1 hd h₁) (five_log_mono hv.1 hf)
  exact Nat.add_lt_add_of_le_of_lt (five_log_mono hu.1 he) (tie_log_drop hv.1 (by omega) h₂)

theorem corner_lcm_depth (hi : CornerIndex z i) (hj : CornerIndex z j)
    (he : Nat.lcm i j=z) : z.log2≤ i.log2+j.log2+1 := by
  have ht := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_log2_self (n:=i)) (Nat.lt_log2_self (n:=j))
  rw [←Nat.pow_add] at ht
  have hz := Nat.lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos hi.1 hj.1)
    (Nat.lcm_dvd_mul i j)) ht
  rw [he] at hz
  have hv := Nat.lcm_pos hi.1 hj.1
  rw [he] at hv
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt (Nat.log2_self_le hv.ne') hz)
  omega

end A211384Rounding
#print axioms A211384Rounding.corner_common
#print axioms A211384Rounding.CornerPrior.depth
#print axioms A211384Rounding.corner_lcm_depth
