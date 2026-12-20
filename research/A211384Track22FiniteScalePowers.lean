import A211384Track22FiniteScaleTwoCluster
import A211384Track22OriginCube

/-!
# Extra powers of the preceding term at a peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.scale_fourth (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    a (z-1)^4<32*multiplier (p*q*z)*a (p*z) := by
  have hv := slot_gcd h
  have hy := step_base_size (by omega : 26≤z)
  have hu : a (z-1)<2*Q p z := by omega
  have ht := h.slot_cube (by omega) hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ht
  rw [Nat.pow_succ]
  apply Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt ht hu)
  rw [←quot p z,show 32=16*2 by decide]
  ac_rfl

theorem Peak.scale_fifth (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : d<z) (hu : a z≤Q 2 z*a d) :
    a (z-1)^5<32*multiplier (2*q*z)^2*a (2*z) := by
  have he := (h.origin_limit hz hs hf hh hu).square hd hh
  have ht := h.slot_cube (by omega) hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ht
  rw [show 5=3+2 by decide,Nat.pow_add]
  apply Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt ht he)
  rw [←quot 2 z,show 32=16*2 by decide,Nat.pow_two (multiplier ..)]
  ac_rfl

def ScaleNeed (z k : Nat) :=
  ∀ r x, z=r*x → TieLeast r z → ScaleCluster r x (scaleRatio r) k

def ScaleTriple (z : Nat) :=
  ∀ r x, z=r*x → TieLeast r z → ScaleCluster r x r 2

theorem Peak.scale_three (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hm : 16*multiplier (p*q*z)≤a (Nat.sqrt z) ∨ p=q) : ScaleTriple z := by
  have ht := h.high_slot (by omega) hs hf hh
  intro r x he hr
  subst z
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  rcases hm with hm|rfl
  · exact hr.triple ht.2.1 hx (h.slot_cube (by omega) hs hf hh) hm
  have hv : 36≤Nat.sqrt (r*x) := Nat.le_sqrt.mpr (by have := ht.1;omega)
  exact hr.triple ht.2.1 hx (h.equal_cube hz hs hf hh)
    (by have := above (by omega : 1<Nat.sqrt (r*x));omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.scale_fourth
#print axioms A211384Rounding.Peak.scale_fifth
#print axioms A211384Rounding.Peak.scale_three
