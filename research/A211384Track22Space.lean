import A211384Track22Room

/-!
# Variable row distance in the original two-sided test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def spaceAt (p z g i w : Nat) :=
  a (p*z-1)<cutoff p z g (Q p (z-1)) (a (i-1)+w)

theorem Crossing.at_index (h : Crossing p q z) (hi : 1<i) (hl : i≤z)
    (h₁ : spaceAt p z (G p q z) i (2+(z-i)))
    (h₂ : spaceAt q z (G p q z) i (2+(z-i)))
    (h₃ : T p q z*a z≤G p q z*a (z-1)) (hd : 0<d) :
    ¬(test p q z).fits (proposal a i d z) ∧ a i=a (i-1)+1 := by
  have hm := Nat.mod_lt (a (i-1)+1) hd
  have hu : a (i-1)+(2+(z-i))≤proposal a i d z := by unfold proposal next;omega
  have hv : ¬(test p q z).fits (proposal a i d z) := fun hf =>
    h.before_exclude (by omega) h₁ h₂ h₃ (Test.down hf (by omega) hu)
  have he : ¬(test p q z).fits (proposal a i 1 z) := fun hf =>
    h.before_exclude (by omega) h₁ h₂ h₃ (Test.down hf (by omega)
      (by unfold proposal next;omega))
  exact ⟨hv,(h.witness hi hl (Nat.one_dvd _) he).2.1⟩

theorem Crossing.last_even (h : Crossing p q z) (hz : 5≤z)
    (hu : a z=a (z-1)+1)
    (h₁ : spaceAt p z (G p q z) (z-1) 3)
    (h₂ : spaceAt q z (G p q z) (z-1) 3)
    (h₃ : T p q z≤(G p q z-T p q z)*a (z-1)) :
    ¬(test p q z).fits (proposal a (z-1) 1 z) ∧ a (z-1)=a (z-1-1)+1 := by
  have hv : T p q z<G p q z := Nat.lt_of_le_of_lt
    (Nat.div_mul_le_self _ _) (by have := h.gpos;omega : G p q z-1<G p q z)
  rw [Nat.sub_mul] at h₃
  have := Nat.mul_le_mul_right (a (z-1)) (Nat.le_of_lt hv)
  apply h.at_index (by omega) (by omega) _ _ _ (by decide)
  · rwa [show 2+(z-(z-1))=3 by omega]
  · rwa [show 2+(z-(z-1))=3 by omega]
  rw [hu,Nat.mul_add,Nat.mul_one]
  omega

end A211384Rounding
#print axioms A211384Rounding.Crossing.at_index
#print axioms A211384Rounding.Crossing.last_even
