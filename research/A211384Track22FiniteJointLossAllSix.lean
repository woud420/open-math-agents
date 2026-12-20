import A211384Track22FiniteJointLossTransferSix

/-!
# Earlier losses or simultaneous increases for every pair of divisibility chains
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {f g : Nat → Nat}

theorem Peak.joint_grid_six (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hr : JointGrid p q z t n f g) (he : ¬OriginRise p q z (t^(k+1)))
    (hu : u≤n) (hv : v≤n) (hn : n+2*k<u+v) :
    JointSixAll p q z (f u) (g v) t (u+v-n-2*k) := by
  obtain ⟨hd,_,_,h₁,h₂⟩ := hr.cell h.pair.left h.pair.right hu hv (by omega)
  have hi := (hr.2.2.2.1.1 u (by omega) hu).1
  have hj := (hr.2.2.2.2.1 v (by omega) hv).1
  have hl := h.joint_mixed_disjoint (Nat.zero_lt_of_lt h.base) (h.joint_mixed hz hs hf) hi hj
    (Nat.one_lt_pow (Nat.succ_ne_zero k) hr.1.large)
    (Nat.dvd_trans (Nat.pow_dvd_pow t (by omega : k+1≤u+v-n)) hd) he
  exact h.joint_transfer_six (h.high_slot (by omega) hs hf hh).2.1 hi hj hl h₁ h₂ hr.1 he
    (by rwa [Nat.sub_add_cancel (by omega)])

theorem Peak.joint_grid_six_top (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hr : JointGrid p q z t n f g) (he : ¬OriginRise p q z (t^((n-1)/3+1))) :
    JointSixAll p q z (f n) (g n) t ((n-1)/3+1) := by
  have hn := hr.2.2.1
  intro r hu s hv
  obtain ⟨w,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h.joint_grid_six hz hs hf hh hr he
    (Nat.le_refl n) (Nat.le_refl n) (by omega) r hu s hv
  exact ⟨w,h₀,h₁,h₂,h₃,h₄,h₅,h₆,Nat.dvd_trans (Nat.pow_dvd_pow t (by omega)) h₇⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_grid_six
#print axioms A211384Rounding.Peak.joint_grid_six_top
