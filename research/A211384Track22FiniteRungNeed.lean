import A211384Track22FiniteRungCluster

/-!
# Three, five or six primes in a short interval above the least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def RungNeed (p z k : Nat) :=
  ∀ r x, z=r*x → TieLeast r z → p≤r → ScaleCluster r x (rungRatio p r) k

theorem Peak.rung_force (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hu : a (z-1)^(k+2)<c*a (p*z)) (hc : c≤a (Nat.sqrt z)^k) :
    RungNeed p z (k+1) := by
  have ht := h.high_slot (by omega) hs hf hh
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  intro r x he hr hl
  subst z
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  exact hr.rung_cluster h.pair.left hl ht.2.1 hx ha hb hu hc

theorem Peak.rung_base (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    RungNeed p z 2 := by
  have hv : 2≤Nat.sqrt z := Nat.le_sqrt.mpr (by omega)
  exact h.rung_force (k:=1) hz hs hf hh (h.rung_third hz hs hf hh)
    (by rw [Nat.pow_one];have := above (by omega : 1<Nat.sqrt z);omega)

theorem Peak.rung_equal (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) :
    RungNeed p z 4 := by
  have hp : 3≤p := by have := h.pair.left.large;have := h.pair.odd;omega
  have ht := (h.high_slot (by omega) hs hf hh).1
  have hv : 11≤Nat.sqrt z := Nat.le_sqrt.mpr (by omega)
  have hw : 11≤a (Nat.sqrt z) := by have := above (by omega : 1<Nat.sqrt z);omega
  exact h.rung_force (k:=3) hz hs hf hh (h.rung_fifth hz hs hf hh hp)
    (Nat.le_trans (by decide : 1296≤11^3) (Nat.pow_le_pow_left hw 3))

theorem Peak.rung_odd (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hm : 27*multiplier (p*q*z)^3≤a (Nat.sqrt z)^4) : RungNeed p z 5 :=
  h.rung_force (k:=4) hz hs hf hh (h.rung_product hz hs hf hh hp).2.2 hm

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_force
#print axioms A211384Rounding.Peak.rung_base
#print axioms A211384Rounding.Peak.rung_equal
#print axioms A211384Rounding.Peak.rung_odd
