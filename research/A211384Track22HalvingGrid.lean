import A211384Track22HalvingLarge

/-!
# Using the gcd to bound both rounded multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Crossing.grid_drop (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (ha : p<z ∨ a (p*q)≤Q p z*(q-1)) (ht : G p q z<2*T p q z) :
    Q p z+deleted p q z≤Q p (z-1) := by
  have he : Q p z=G p q z*deleted p q z := by rw [Nat.mul_comm,G,deleted,residual_mul]
  have hl : 2*T p q z*deleted p q z≤Q p (z-1) := by
    rcases ha with hp|hp
    · exact h.previous_integral hb hs hf hp he
    exact Nat.le_of_lt (h.strict_row hb hs hf (Nat.le_trans hp
      (Nat.mul_le_mul_left _ (interior_minimum h.hq (by have := h.hz;omega)))) he)
  rw [he,←Nat.succ_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ ht) hl

theorem Crossing.grid_large (h : Crossing p q z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (ha : p<z ∨ a (p*q)≤Q p z*(q-1))
    (ht : G p q z<2*T p q z) (hu : 2*G p q z≤a (z-1)) :
    2*K p z≤(test p q z).first (a (z-1)+2) := by
  have hz := h.hz
  have he := reset_quotient (h.ridge_reset (by omega) hs hf).1
  have hg : G p q z∣K p z := by rw [←he];exact Nat.gcd_dvd_left ..
  apply ridge_large_side (pitch_pos h.hp (by omega)) (by omega) hg
  change K p z*(a (z-1)+2)≤a (p*z-1)
  rw [←he,Nat.mul_add]
  have hh := Nat.mul_le_mul_right (a (z-1)) (h.grid_drop (by omega) hs hf ha ht)
  rw [Nat.add_mul,quot] at hh
  have hv := Nat.mul_le_mul_left (deleted p q z) hu
  rw [Nat.mul_left_comm,show deleted p q z*G p q z=Q p z from residual_mul ..,
    Nat.mul_comm 2] at hv
  exact Nat.le_trans (Nat.add_le_add_left hv _) (Nat.le_trans hh
    (term_mono (prev_index h.hp (by omega : 1<z))))

theorem Peak.grid_binary (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (ht : G 2 q z<2*T 2 q z) (hy : 2*G 2 q z≤a (z-1)) :
    BothLarge 2 q z := by
  have hq := h.pair.right.large
  have ho := h.pair.odd
  have hn := lt_index (by decide : 1<2) (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at hn
  have hc := h.crossing (by omega)
  obtain ⟨ha,hb⟩ := (hc.ridge_iff (by omega) hs).mp hf
  refine ⟨hc.grid_large hs hf (.inl (by omega)) ht hy,?_⟩
  have hh := h.symm.crossing (by omega)
  have he : a (q*2)≤Q q z*(2-1) := by
    rw [Nat.mul_comm q 2,Nat.mul_one]
    exact h.before.halving_binary h.pair.right (by omega) hz hn
  have ht' : G q 2 z<2*T q 2 z := by
    unfold T C G L
    rw [Nat.gcd_comm,Nat.mul_comm q 2,Nat.lcm_comm]
    exact ht
  have hi := hh.grid_large (oneSided_swap hs) (hh.reset hb ha (by omega)) (.inr he) ht'
    (by unfold G;rw [Nat.gcd_comm];exact hy)
  simp only [Test.first,Test.second,test,G] at hi ⊢
  rwa [Nat.gcd_comm] at hi

end A211384Rounding
#print axioms A211384Rounding.Crossing.grid_drop
#print axioms A211384Rounding.Crossing.grid_large
#print axioms A211384Rounding.Peak.grid_binary
