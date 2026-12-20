import A211384Track22FiniteCofaceSlowLimit

/-!
# A quadratic bound in the bit length of the base for the smaller prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def slowBound (z : Nat) := 16*(4*(z-1).log2+16)^2

theorem Peak.slow_side (h : Peak p q z) (hz : 27≤z)
    (hd : Q p z*a (z-1)<6*Q p (z-1)) :
    p<4*(4*(z-1).log2+16) ∨ q<slowBound z := by
  by_contra! hh
  obtain ⟨hp,hq⟩ := hh
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  unfold slowBound at hq
  rw [show w.succ-1=w by omega] at hp hq hd
  let i := 4*w.log2+16
  have hi : 16≤ i := by unfold i;omega
  have hc := Nat.pow_le_pow_left hi 2
  change 16*i^2≤q at hq
  change 4*i≤p at hp
  have hh := h.slow_limit (by omega) (by omega) (by omega) hd (by omega : 0< i)
    (by omega : 2*(i+i)≤p) (by omega) (by rw [show 4*((i+i)*(i+i))=16*i^2 by ring];exact hq)
  exact Nat.lt_irrefl i hh

theorem Peak.slow_bound (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hl : p≤q) : p<slowBound z := by
  have he : 4*(4*(z-1).log2+16)≤slowBound z := by
    have := Nat.le_self_pow (by decide : (2:Nat)≠0) (4*(z-1).log2+16)
    unfold slowBound
    omega
  rcases h.drop_high hz hs hf hh with hd|hd
  · rcases h.slow_side hz hd with hp|hq
    · exact lt_of_lt_of_le hp he
    exact lt_of_le_of_lt hl hq
  rcases h.symm.slow_side hz hd with hq|hp
  · exact lt_of_le_of_lt hl (lt_of_lt_of_le hq he)
  exact hp

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_side
#print axioms A211384Rounding.Peak.slow_bound
