import A211384Track22FiniteGreedyOriginOrbitClash

/-!
# Every prime-power component forces a persistent loss or a comparably large collision
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D f : Nat→Nat}

def OriginOrbitHistory (p i j t w : Nat) :=
  (∃ u,OriginOrbitRung p i j u t w ∧
    ∀ k,u∣k → k∣j → Q p k<Q p (p*k) ∧ Q p k≤lossDiv p p k*(Q p (p*k)-Q p k)) ∨
  ∃ u v,OriginOrbitClash p i j t w u v

theorem OriginOrbitLift.history (h : OriginOrbitLift p z i j t w) (hh : Peak p p z)
    (ht : IsPrime t) (hw : 0<w) (hi : i∈originCaps p z) (hj : j∈originCaps p z)
    (hn : j≠i) : OriginOrbitHistory p i j t w := by
  have hp := hh.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz := Nat.zero_lt_of_lt hh.base
  have hj' := ((origin_caps_iff hz).mp hj).1.1
  rcases h.clash hp hz ht hw hi hj hn with ⟨u,hv⟩|hc
  · refine Or.inl ⟨u,hv,?_⟩
    intro k hk hd
    have hk' := Nat.pos_of_dvd_of_pos hd hj'.1
    have hs := lt_of_le_of_lt (Nat.le_of_dvd hj'.1 hd) hj'.2.1
    have hn' : 1<k := by
      have hu : u≠1 := fun h=>hv.2.2.1 (h ▸ Nat.one_dvd _)
      have := hv.1
      have := Nat.le_of_dvd hk' hk
      omega
    have ht' : 1<t^w := by simpa only [pow_zero] using Nat.pow_lt_pow_right ht.large hw
    exact origin_rise_strict hp' hk' (hh.before _ _ _ hh.pair hn'
      (Nat.mul_lt_mul_of_pos_left hs (Nat.mul_pos hp' hp'))) ht' (hv.2.2.2.2.2 k hk hd)
  exact Or.inr hc

theorem OriginOrbitStep.power (h : OriginOrbitStep D f p z i j) (hh : Peak p p z)
    (hi : i∈originCaps p z) (hf : OriginOrbitMap p z f)
    (ht : IsPrime t) (hk : 0<k) (hd : t^k∣originOrbitTicket p z i j f) :
    ∃ w,0<w ∧ originRateCut z<t^w ∧ k≤4*((z.log2+3)*w) ∧ OriginOrbitHistory p i j t w := by
  have hp := Nat.zero_lt_of_lt hh.pair.left.large
  have hz := Nat.zero_lt_of_lt hh.base
  have hv := hf.lift hp hz hi ht hk hd
  exact ⟨_,Nat.succ_pos _,origin_orbit_large z _ _ ht,(origin_orbit_power z _ _ hk).2,
    hv.history hh ht (Nat.succ_pos _) hi h.1 h.2.1⟩

end A211384Rounding
#print axioms A211384Rounding.OriginOrbitLift.history
#print axioms A211384Rounding.OriginOrbitStep.power
