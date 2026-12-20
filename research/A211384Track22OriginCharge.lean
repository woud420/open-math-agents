import A211384Track22OriginInterior

/-!
# The second quotient also consumes part of the interval bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ChargedArea (p q z : Nat) :=
  slots p q z*(a (p*z-1)*(a (q*z-1)+Q q z*(a (z-1)+2)))<
    (slots p q z+1)*(Q p (z-1)*Q q (z-1)*((a (z-1)+1)*(a (z-1)+2)))

theorem Peak.area_left (h : Peak p q z) (hz : 27≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) : ChargedArea p q z := by
  have hc := h.crossing (by omega)
  have hb : 0<a (z-1)+2 := by omega
  have hp := pitch_pos hc.hp (by omega : 0<z)
  obtain ⟨hl,hr,_⟩ := hc.ridge_reset hb (.inl hs) hf
  have hg : G p q z∣K p z := by rw [←reset_quotient hl];exact Nat.gcd_dvd_left ..
  have hu : 2*K p z≤(test p q z).first (a (z-1)+2) := by
    apply Nat.le_of_not_lt
    intro ht
    have := (h.step_first (by omega) (.inl hs) hf ht).1
    omega
  have ha : T p q z*((test p q z).first (a (z-1)+2)*
      (a (q*z-1)+K q z*(a (z-1)+2)))<G p q z*previousRow p q z :=
    ridgeBound.height (g:=G p q z) (b:=a (z-1)+2) hs hu
  have hu' : a (p*z-1)<(test p q z).first (a (z-1)+2)*(a (z-1)+2) :=
    step_side_above hp hb hg
  unfold ChargedArea
  apply area_scale hc.gpos hc.available
  rw [reset_quotient hr,←Nat.mul_assoc _ (a (z-1)+1),←Nat.mul_assoc (G ..)]
  have hi := Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left _ (h.row_area hz (.inl hs) hf))
  refine Nat.lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hi hb)
  rw [Nat.mul_assoc (T ..),Nat.mul_right_comm (Test.first ..)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hu'))

theorem Peak.area_either (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) : ChargedArea p q z ∨ ChargedArea q p z := by
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  rcases hs with hs|hs
  · exact .inl (h.area_left hz hs hf hj)
  refine .inr (h.symm.area_left hz ?_ ((h.symm.crossing (by omega)).reset h₂ h₁ (by omega))
    (by rwa [slots_swap]))
  simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
  rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
    Nat.mul_comm (Q q (z-1))]
  exact hs

end A211384Rounding
#print axioms A211384Rounding.Peak.area_left
#print axioms A211384Rounding.Peak.area_either
