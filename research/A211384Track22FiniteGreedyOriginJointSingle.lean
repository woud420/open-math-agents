import A211384Track22FiniteGreedyOriginJointVolume

/-!
# Simultaneous high power loss on one earlier pair of multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originCount (p s : Nat) := originHeight p s*s

def originJointExponent (p q s t : Nat) := 4*(originCount p s*originCount q t)

theorem origin_surface_count (hz : 0<z) (ho : OriginThinSide p q z c s)
    (ho' : OriginThinSide q p z c t) :
    (originSurface p q z c (originCommonPair z) s t).card≤originCount p s*originCount q t := by
  rw [originSurface,Finset.card_product]
  exact Nat.mul_le_mul (OriginThin.near ho hz (origin_radius p s))
    (OriginThin.near ho' hz (origin_radius q t))

theorem origin_joint_capacity {l : Finset (Nat × Nat)} {f : Nat × Nat → Nat}
    (hc : l.card≤s) (hy : 0<y) (he : ∀ i∈l,f i^(4*s)≤y) : (∏ i∈l,f i)^4≤y := by
  rcases l.eq_empty_or_nonempty with h₁|h₁
  · simp [h₁];exact hy
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image l f h₁
  by_cases hh : 0<f i
  · have hv := Finset.prod_le_prod' hmax
    rw [Finset.prod_const] at hv
    apply le_trans (Nat.pow_le_pow_left (le_trans hv (Nat.pow_le_pow_right hh hc)) _)
    rw [←Nat.pow_mul,Nat.mul_comm]
    exact he i hi
  have hm := Finset.prod_le_prod' hmax
  have h₀ : f i=0 := by omega
  rw [Finset.prod_const,h₀,Nat.zero_pow (Finset.card_pos.mpr h₁)] at hm
  rw [Nat.eq_zero_of_le_zero hm]
  exact Nat.zero_le _

theorem Peak.origin_joint_single (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hn : ¬Nat.Prime z)
    (hu : 40≤jointBits z) (hc : 0<c) (he : (2*c)^8≤a (z-1))
    (ho : OriginThinSide p q z c s) (ho' : OriginThinSide q p z c t) :
    ∃ w∈originSurface p q z c (originCommonPair z) s t,
      a (z-1)<originCell p q z (originJointPool p q z c (originCommonPair z) s t)
        (originCommonPair z) w^originJointExponent p q s t := by
  by_contra! he'
  exact Nat.not_lt_of_ge (origin_joint_capacity
    (origin_surface_count (by omega) ho ho') (positive (by omega)) he')
    (h.origin_volume hz hs hf hh hn hu hc he ho ho')

theorem origin_cell_side (hp : 1<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hd : c∣d) (b : Nat) :
    originCell p q z d b (i,j)∣originExtra p z (originCancel p q z c) b i :=
  corner_restrict (origin_joint_pos (by omega) hq hi.1 hj.1)
    (origin_level_pos (by omega) hi.1 _ _) (origin_joint_side hp hq hz hi hj hd) (Nat.dvd_refl b)

theorem origin_cell_swap (p q z d b i j : Nat) :
    originCell p q z d b (i,j)=originCell q p z d b (j,i) := by
  unfold originCell
  exact congrArg (fun x=>residual x b) (origin_joint_swap p q z d i j)

end A211384Rounding
#print axioms A211384Rounding.origin_surface_count
#print axioms A211384Rounding.Peak.origin_joint_single
#print axioms A211384Rounding.origin_cell_side
