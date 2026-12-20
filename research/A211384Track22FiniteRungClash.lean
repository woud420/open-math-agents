import A211384Track22FiniteRungFront

/-!
# A cluster on one side of every cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_clash (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 0<k) (hl : ∀ r∈rungFront p z k,p<r)
    (hm : 9*multiplier (p*q*z)^2≤a (Nat.sqrt z)) :
    ¬ScaleWidth p (rungFront p z k) 2 ∨ RungPack z p k k := by
  by_cases hw : ScaleWidth p (rungFront p z k) 2
  · right
    apply h.rung_rest_small hz hs hf hh hp hk (rung_front_paid p z k)
      (rung_paid_pos (by omega))
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hm) (rung_front_cost (by omega) hz hl hw)
  exact .inl hw

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_clash
