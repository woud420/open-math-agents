import A211384Track22HalvingBinary

/-!
# Strict drops force both rounded sides above their first multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Crossing.rounded_large (h : Crossing p q z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hu : 2*Q p z≤a (z-1)) (hl : Q p z<Q p (z-1)) :
    2*K p z≤(test p q z).first (a (z-1)+2) := by
  have hz := h.hz
  have he := reset_quotient (h.ridge_reset (by omega) hs hf).1
  have hg : G p q z∣K p z := by rw [←he];exact Nat.gcd_dvd_left ..
  apply ridge_large_side (pitch_pos h.hp (by omega)) (by omega) hg
  have hv := Nat.mul_le_mul_right (a (z-1)) (show Q p z+1≤Q p (z-1) by omega)
  rw [Nat.succ_mul,quot] at hv
  change K p z * (a (z-1)+2) ≤ a (p*z-1)
  rw [←he,Nat.mul_add,Nat.mul_comm _ 2]
  have := term_mono (prev_index h.hp (by omega : 1<z))
  omega

theorem Peak.strict_or_half (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b) :
    (Q 2 z<Q 2 (z-1) ∨
      Q 2 (z-1)=Q 2 z ∧ Q 2 z=2*Q 2 (q*z) ∧ Q 2 z*interior q z<a (2*q)) ∧
    Q q z<Q q (z-1) := by
  refine ⟨?_,(h.halving_binary hz hb hs hf).1⟩
  rcases Nat.lt_or_ge (Q 2 z) (Q 2 (z-1)) with he|he
  · exact .inl he
  obtain ⟨hu,_,_,_,hv,hw⟩ := (h.crossing (by omega)).exact_half hb hs hf (by omega) he
  exact .inr ⟨hu,hv,hw⟩

def BothLarge (p q z : Nat) :=
  2*K p z≤(test p q z).first (a (z-1)+2) ∧
  2*K q z≤(test p q z).second (a (z-1)+2)

theorem Peak.both_large (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) (hp : p≤q)
    (hy : 2*Q q z≤a (z-1)) (hl : Q p z<Q p (z-1)) (hr : Q q z<Q q (z-1)) :
    BothLarge p q z := by
  have ht := h.pair.left.large
  have hv := quotient_spacing (by omega : 0<z) (by omega : 0<p) hp
  have hc := h.crossing (by omega)
  obtain ⟨ha,hb⟩ := (hc.ridge_iff (by omega) hs).mp hf
  refine ⟨hc.rounded_large hs hf (by omega) hl,?_⟩
  have hh := h.symm.crossing (by omega)
  have hi := hh.rounded_large (oneSided_swap hs) (hh.reset hb ha (by omega)) hy hr
  simp only [Test.first,Test.second,test,G] at hi ⊢
  rwa [Nat.gcd_comm] at hi

end A211384Rounding
#print axioms A211384Rounding.Crossing.rounded_large
#print axioms A211384Rounding.Peak.strict_or_half
#print axioms A211384Rounding.Peak.both_large
