import A211384Track22FiniteGreedyOriginTower

/-!
# Descend by one complementary divisor at a time while retaining a prescribed exponent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originDepth (z i j : Nat) := (z/i).log2+(z/j).log2

def originHeightPair (p q s : Nat) := originSpan p s+originSpan q s

theorem origin_raw_exchange (p q z i j : Nat) :
    cornerRaw p q z i j=cornerRaw q p z j i := by
  rw [cornerRaw,cornerRaw,Nat.mul_comm p q,Nat.mul_comm (a (p*i))]

theorem Prior.origin_power_sides (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hz : 1<z) (hn : z≤n) (hc : ¬Nat.Prime z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hd : x∣cornerRaw p q z i j) (hx : a (z-1)<x^s) :
    z/i<originCeiling p s ∧ z/j<originCeiling q s := by
  refine ⟨h.origin_power_ceiling hp (Nat.zero_lt_of_lt hq.large) hz hn hc hi hj hd hx,?_⟩
  rw [origin_raw_exchange] at hd
  exact h.origin_power_ceiling hq (Nat.zero_lt_of_lt hp.large) hz hn hc hj hi hd hx

theorem Prior.origin_depth_small (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hz : 1<z) (hn : z≤n) (hc : ¬Nat.Prime z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hd : x∣cornerRaw p q z i j) (hx : a (z-1)<x^s) :
    originDepth z i j<originHeightPair p q s := by
  obtain ⟨h₁,h₂⟩ := h.origin_power_sides hp hq hz hn hc hi hj hd hx
  have aux {u p : Nat} (hu : 1<u) (he : u<originCeiling p s) :
      u.log2<originSpan p s :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      (lt_of_le_of_lt (Nat.log2_self_le (by omega))
        (lt_of_lt_of_le he (origin_ceiling_le p s)))
  exact Nat.add_lt_add (aux hi.complement.1 h₁) (aux hj.complement.1 h₂)

theorem origin_raw_factor (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i)
    (hj : CornerIndex z j) (ht : IsPrime t)
    (he : k<(cornerRaw p q z i j).factorization t) : t^(k+1)∣cornerRaw p q z i j := by
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hh := Nat.pos_of_dvd_of_pos (corner_raw_need hp hq hz hi hj) (requirement_pos hp hq hz)
  exact ((prime_iff.mp ht).pow_dvd_iff_le_factorization hh.ne').mpr he

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_power_sides
#print axioms A211384Rounding.Prior.origin_depth_small
#print axioms A211384Rounding.origin_raw_factor
