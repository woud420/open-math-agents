import A211384Track22FiniteFourthPacket

/-!
# A small exceptional prime for any multiplier and any number of prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.root_packet_large (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 2≤k) (hm : z^(2*b)≤a (Nat.sqrt z))
    (he : ¬RootSource p z k b) : RungPack z p k k := by
  have ht : ∀ r∈rungFront p z k,spanRisePart p z r≤r^b := by
    intro r hr
    obtain ⟨hr,hv,hw⟩ := Finset.mem_filter.mp hr
    exact Nat.le_of_not_lt (fun h₁=>he ⟨r,hr,hw,hv,h₁⟩)
  obtain ⟨u,hu,hw,hd⟩ := root_front_power (by omega : 0<p) (by omega) ht
  have hb : u^2≤a (Nat.sqrt z) := by
    rw [Nat.mul_comm 2 b,Nat.pow_mul] at hm
    exact le_trans (Nat.pow_le_pow_left hd 2) hm
  have hh' : (1*u)^k≤a (Nat.sqrt z)^(1*k-1) := by
    rw [Nat.one_mul,Nat.one_mul]
    apply le_trans _ (Nat.pow_le_pow_left hb _)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right hu (by omega)
  have hv := h.root_packet hz hs hf hh hp (by omega : 0<k) hw hu
    (u:=1) (c:=1) (by rw [Nat.pow_one,Nat.one_mul];exact h.root_free hz hs hf hh hp)
    (by omega) hh'
  rwa [Nat.one_mul] at hv

theorem Peak.root_unbounded (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 2≤k) (hm : z^(2*b)≤a (Nat.sqrt z))
    (ht : z<(p^k+1)^(k+1)) : RootSource p z k b := by
  by_contra he
  have hl : RungPanel z (p^k) (p^k) k := h.root_packet_large hz hs hf hh hp hk hm he
  exact Nat.not_le_of_gt ht (hl.size (by omega))

theorem root_uniform_source (b : Nat) :
    ∃ w, ∀ p q z k, Peak p q z → w≤z → 3≤p → 2≤k → z<(p^k+1)^(k+1) →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → RootSource p z k b := by
  obtain ⟨w,hw⟩ := slot_root_power 1 (2*b)
  refine ⟨w+27,?_⟩
  intro p q z k h hz hp hk ht hs hf hh
  have hm := hw _ z h.before (by omega) (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by omega) (Nat.zero_lt_of_lt h.pair.right.large)))
  exact h.root_unbounded (by omega) hs hf hh hp hk (by omega) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.root_packet_large
#print axioms A211384Rounding.Peak.root_unbounded
#print axioms A211384Rounding.root_uniform_source
