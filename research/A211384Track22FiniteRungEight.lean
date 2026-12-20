import A211384Track22FiniteRungTop

/-!
# Eight nearby prime divisors when both primes are odd
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def RungTop (v z k : Nat) :=
  ∀ r x, z=r*x → TieLeast r z → v<r → ScaleCluster r x r k

theorem Peak.rung_top_force (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hu : a (z-1)^(k+2)<c*modulus (p*q*z)) (hc : c≤a (Nat.sqrt z)^k) :
    RungTop (p*q) z (k+1) := by
  have ht := h.high_slot (by omega) hs hf hh
  obtain ⟨ha,hb,hc'⟩ := h.step_resets (by omega) (by omega) hs hf
  have hp := h.pair.left
  have hq := h.pair.right
  have hv := Nat.mul_pos (by have := hp.large;omega : 0<p) (by have := hq.large;omega : 0<q)
  intro r x he hr hl
  subst z
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  exact hr.rung_top ht.2.1 hx hv hl
    (fun l hl=>(RungCover.build hr.1 l hl).pair hp hq ha hb hc') hu hc

theorem Peak.rung_eight (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p) (hq : 3≤q)
    (hm : 81*multiplier (p*q*z)^5≤a (Nat.sqrt z)^6) : RungTop (p*q) z 7 := by
  have hu := h.rung_extend hz hs hf hh hq (h.rung_product hz hs hf hh hp).2.2
  refine h.rung_top_force (k:=6) hz hs hf hh hu ?_
  rw [show 5=3+2 by decide,Nat.pow_add,show 81=3*27 by decide] at hm
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hm

theorem Peak.rung_six (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hq : 3≤q)
    (hm : 96*multiplier (p*q*z)^3≤a (Nat.sqrt z)^4) : RungTop (p*q) z 5 := by
  have hu := h.rung_extend hz hs hf hh hq (h.scale_fourth hz hs hf hh)
  refine h.rung_top_force (k:=4) hz hs hf hh hu ?_
  rw [Nat.pow_succ (multiplier ..) 2,show 96=3*32 by decide] at hm
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hm

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_top_force
#print axioms A211384Rounding.Peak.rung_eight
#print axioms A211384Rounding.Peak.rung_six
