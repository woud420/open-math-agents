import A211384Track22FiniteGreedyOriginSelected

/-!
# An unconditional uniform descent criterion using the width of the supplying terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginIncomparable (p q z c r m : Nat) :=
  OriginAntichain p q z (originExpenses p q z c) (originPrivateLimit z r) (originRate z) m

theorem origin_private_uniform (r : Nat) (hr : 0<r) :
    ∃ w, ∀ p q z, 1<z → w≤z → 2*p+1≤2^r → 2*q+1≤2^r →
      JointScale p q z r (originPrivateLimit z r) := by
  obtain ⟨v,hv⟩ := joint_scale_uniform r 1 hr (by decide)
  let t := 3*(20000000000*r)
  refine ⟨v+2^(2^t)+1,?_⟩
  intro p q z hz he hp hq
  have hpos := Nat.two_pow_pos (2^t)
  obtain ⟨hg,_,_,_,hk,_⟩ := hv p q z (by omega) hp hq
  have h₁ := (Nat.le_log2 (by omega : z-1≠0)).mpr (by omega : 2^(2^t)≤z-1)
  have h₂ : 2^t≤jointLog z := h₁
  have h₃ : t≤jointBits z := by
    have := Nat.two_pow_pos t
    exact le_trans ((Nat.le_log2 (by omega : jointLog z≠0)).mpr h₂) (Nat.le_succ _)
  exact ⟨hg,hp,hq,hr,hk,(origin_chain_balance hz hg hr (Nat.le_refl _)).2,
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<20000000000) hr)).mpr
      (le_trans h₃ (Nat.le_self_pow (by decide) _))⟩

theorem origin_incomparable_uniform (r d : Nat) (hr : 0<r) :
    ∃ w, ∀ p q z c m, Peak p q z → w≤z → ¬Nat.Prime z →
      2*p+1≤2^r → 2*q+1≤2^r →
      (test p q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p q z+1) →
      0<c → 0<m → c*m≤z^d →
      ((test p q z).fits (a (z-1)+2) → OriginIncomparable p q z c r m) ∧
      (¬OriginIncomparable p q z c r m → FailedComposite p q z ∧ Earlier (p*q*z)) := by
  obtain ⟨w,hw⟩ := slot_root_power 1 (d*4)
  obtain ⟨v,hv⟩ := origin_private_uniform r hr
  refine ⟨v+w+27,?_⟩
  intro p q z c m h hz hn hp hq hs hh hc hm hcm
  have hb := hv p q z h.base (by omega) hp hq
  have hu := hw _ z h.before (by omega) (Nat.le_mul_of_pos_left z
    (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large)))
  have he : (2*(c*m))^4≤a (z-1) := by
    apply le_trans _ (le_trans hu
      (term_mono (show Nat.sqrt z≤z-1 by have := Nat.sqrt_lt_self h.base;omega)))
    rw [Nat.mul_pow,Nat.one_mul,Nat.pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hcm _)
  have h₀ := fun hf=>h.origin_selected (by omega) hs hf hh hn hb (Nat.le_refl _) hc hm he
  exact ⟨h₀,fun h'=>h.test_descent (by omega) hn (fun hf=>h' (h₀ hf))⟩

end A211384Rounding
#print axioms A211384Rounding.origin_private_uniform
#print axioms A211384Rounding.origin_incomparable_uniform
