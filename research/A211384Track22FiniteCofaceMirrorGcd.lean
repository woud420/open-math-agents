import A211384Track22FiniteGreedyOriginQuadMeeting
import A211384Track22FiniteCofaceMirrorDue

/-!
# A common high valuation away from the intersection forces two distinct greedy steps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def MirrorClash (x y b t : Nat) :=
  ∃ u v n,0<u ∧ 0<v ∧ u∣x ∧ ¬u∣y ∧ v∣y ∧ ¬v∣x ∧
    ¬u∣v ∧ ¬v∣u ∧ 0<n ∧ b<t^n ∧ t^n∣multiplier u ∧ t^n∣multiplier v

def mirrorLevy (b t n : Nat) := (n.log2+1)*(Nat.lcmUpto b).factorization t

theorem mirror_level (hi : 0< i) (hn : i≤n)
    (hh : k+mirrorLevy b t n<(a i).factorization t) :
    ∃ u,OriginQuadSource b t k i u := by
  apply origin_quad_source hi
  have hu := joint_value_dvd
    (origin_scaled_pos (p:=1) (z:=1) (B:=Nat.lcmUpto b) (by decide) hi)
    (origin_damped_pos (by decide) hi) (Finset.dvd_lcm (f:=originScaled 1 1 (Nat.lcmUpto b))
      (Nat.mem_divisors.mpr ⟨Nat.dvd_refl i,hi.ne'⟩)) t
  apply lt_of_lt_of_le _ hu
  rw [originScaled,origin_leaf_free,joint_value_residual (positive hi)
    (Nat.pow_pos (Nat.lcmUpto_pos b)),joint_value_pow]
  have hm := Nat.mul_le_mul_right ((Nat.lcmUpto b).factorization t)
    (Nat.add_le_add_right (show i.log2≤n.log2 by
      rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two];exact Nat.log_mono_right hn) 1)
  unfold mirrorLevy at hh
  omega

theorem mirror_above_gcd (hx : 0<x)
    (hu : OriginQuadSource b t ((a (Nat.gcd x y)).factorization t) x u) :
    ¬u∣y := by
  intro hd
  have hg := Nat.gcd_pos_of_pos_left y hx
  have ha := hu.high hg (Nat.dvd_gcd hu.2.1 hd)
  have hh := origin_damped_dvd (z:=1) (B:=Nat.lcmUpto b) (by decide : 0<1) hg
  rw [origin_leaf_free] at hh
  exact Nat.not_le_of_gt ha (joint_value_dvd (origin_damped_pos (by decide) hg) (positive hg) hh t)

theorem mirror_gcd_bound (ht : IsPrime t) (hx : 0<x) (hy : 0<y)
    (hl : x≤n) (hr : y≤n) (hm : ¬MirrorClash x y b t) :
    min ((a x).factorization t) ((a y).factorization t) ≤
      (a (Nat.gcd x y)).factorization t+mirrorLevy b t n := by
  by_contra! hh
  obtain ⟨u,hu⟩ := mirror_level hx hl (lt_min_iff.mp hh).1
  obtain ⟨v,hv⟩ := mirror_level hy hr (lt_min_iff.mp hh).2
  have h₁ := mirror_above_gcd hx hu
  have h₂ := mirror_above_gcd hy (y:=x) (b:=b) (t:=t) (u:=v) (by rw [Nat.gcd_comm];exact hv)
  obtain ⟨k,hk,hb,h₃,h₄⟩ := origin_quad_shared hu hv ht
  exact hm ⟨u,v,k,hu.1,hv.1,hu.2.1,h₁,hv.2.1,h₂,
    fun h=>h₁ (Nat.dvd_trans h hv.2.1),fun h=>h₂ (Nat.dvd_trans h hu.2.1),hk,hb,h₃,h₄⟩

end A211384Rounding
#print axioms A211384Rounding.mirror_level
#print axioms A211384Rounding.mirror_above_gcd
#print axioms A211384Rounding.mirror_gcd_bound
