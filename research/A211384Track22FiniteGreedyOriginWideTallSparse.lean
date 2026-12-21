import A211384Track22FiniteGreedyOriginWideTallFamily

/-!
# A sparse residual forces a common large power at tall multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_height_sparse (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hp : 3375≤p) (ha : 24*(i*i)≤p) (hk : 5≤k) (hi : 0< i)
    (hc : 0<c) (hb : 0<b)
    (hv : (a (z-1)*b^((p*p).log2+1))^(residual (Q p (p*z)) c).primeFactors.card*c≤a (z-1)^i)
    (hl : 4*m*(residual (Q p (p*z)) c).primeFactors.card<k)
    (ho : (p/3)^k≤originBundlePart p z) :
    ∃ t∈(residual (Q p (p*z)) c).primeFactors,
      ∃ w,0<w ∧ b<t^w ∧ OriginHeightCommon (p*p*z) (p*z) z m (t^w) := by
  obtain ⟨K,o⟩ := origin_bundle_primes (by omega) ho
  exact o.priority h hz hs hf hh hp ha hk hi hc hb hv hl

theorem Peak.origin_height_sparse_power (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hp : 3375≤p) (ha : 24*(i*i)≤p) (hk : 5≤k) (hi : 0< i)
    (hv : (1+j*((p*p).log2+1))*(Q p (p*z)).primeFactors.card≤ i)
    (hl : 4*m*(Q p (p*z)).primeFactors.card<k)
    (ho : (p/3)^k≤originBundlePart p z) :
    ∃ t∈(Q p (p*z)).primeFactors,
      ∃ w,0<w ∧ a (z-1)^j<t^w ∧ OriginHeightCommon (p*p*z) (p*z) z m (t^w) := by
  have h₁ : residual (Q p (p*z)) 1=Q p (p*z) := by simp [residual]
  rw [←h₁] at hv hl ⊢
  apply h.origin_height_sparse hz hs hf hh hp ha hk hi Nat.one_pos
    (Nat.pow_pos (positive (by omega))) _ hl ho
  rw [Nat.mul_one,←Nat.pow_mul,←Nat.pow_succ',←Nat.pow_mul,Nat.add_comm 1] at *
  exact Nat.pow_le_pow_right (positive (by omega)) hv

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_height_sparse
#print axioms A211384Rounding.Peak.origin_height_sparse_power
