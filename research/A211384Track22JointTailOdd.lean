import A211384Track22JointTailFive

/-!
# A computable upper bound for the large factor of a simultaneous binary reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.tail_odd (h : Peak 2 q z) (ho : ¬2∣z) (ht : 3∣z ∨ 5∣z)
    (hb : Q 2 z≤b) (hd : 1<d) (hh : 4*d≤q) (hs : 20≤q)
    (hk : z<3*5^(k+1)) (hk' : 1≤k) (hm : a (q*z)≤b*modulus (q*z)) :
    Q 2 d≤b*a z*(b^3)^k := by
  have hz := h.base
  have hb' := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hb
  have hl := Nat.le_self_pow (show k≠0 by omega) (b^3)
  have he := Nat.le_self_pow (by decide : 3≠0) b
  have hu := Nat.le_mul_of_pos_right b (positive (by omega : 0<z))
  have hv := Nat.mul_le_mul hu (Nat.le_trans he hl)
  by_cases hg : Q 2 d≤b*b
  · exact Nat.le_trans hg hv
  by_cases hp : 3∣z
  · obtain ⟨w,rfl⟩ := hp
    have ha := h.tail_three ho hb hd hh (by omega) (by omega : w<5^(k+1)) hm
    exact Nat.le_trans ha (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (bounded_transfer (by omega : 0<w) (Nat.le_refl _))))
  obtain ⟨w,rfl⟩ := ht.resolve_left hp
  have hi : 0<w := by omega
  have hc : ¬3∣q*w := by
    have h₁ : ¬3∣q := by
      intro h₁
      rcases h.pair.right.factors _ h₁ with h₁|h₁ <;> omega
    intro h₂
    exact hp (Nat.dvd_mul_left_of_dvd ((threePrime.coprime_of_not_dvd h₁).dvd_of_dvd_mul_left h₂) _)
  have hf := Nat.mul_le_mul_left b (bounded_transfer (p:=5) hi (Nat.le_refl _))
  apply Nat.le_of_not_lt
  intro h₀
  have h₁ := Nat.lt_of_le_of_lt (Nat.mul_le_mul hf hl) h₀
  have h₂ := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.mul_le_mul_left b (term_mono (by omega : w≤5*w)))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos hb')))) h₀
  have h₃ := h.tail_five ho hc hb hd hh hs (by omega) h₂ h₁ (by omega : w<5^(k+1)) hm
  exact Nat.not_le_of_lt h₀ (Nat.le_trans h₃ (Nat.mul_le_mul_right _ hf))

theorem Peak.tail_previous (h : Peak 2 q z) (ho : ¬2∣z) (ht : 3∣z ∨ 5∣z)
    (hb : Q 2 z≤b) (hd : 1<d) (hh : 4*d≤q) (hs : 20≤q)
    (hk : z<3*5^(k+1)) (hk' : 1≤k) (hg : b*a z*(b^3)^k<Q 2 d) :
    Q 2 (q*z-1)≤Q 2 (q*z) := by
  have hl := Nat.le_mul_of_pos_right q (by have := h.base;omega : 0<z)
  apply Nat.le_of_not_lt
  intro he
  have hm := step_small (by omega : 3≤q*z) (Nat.le_refl _) he
  exact Nat.not_le_of_lt hg (h.tail_odd ho ht hb hd hh hs hk hk'
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt h.loss) hb))))

theorem Peak.tail_reset (h : Peak 2 q z) (ho : ¬2∣z) (ht : 3∣z ∨ 5∣z)
    (hb : Q 2 z≤b) (hd : 1<d) (hq : 20≤q) (hk : z<3*5^(k+1)) (hk' : 1≤k)
    (hg : b*a z*(b^3)^k<Q 2 d) (hs : share 2 q z (a (z-1)+2))
    (hf : (test 2 q z).fits (proposal a z 1 z)) : q<4*d := by
  have hz := h.base
  have hb' := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hb
  have hm := ((h.crossing (by omega)).triple_reset hs hf).2.2.2
  apply Nat.lt_of_not_ge
  intro he
  exact Nat.not_le_of_lt hg (h.tail_odd ho ht hb hd he hq hk hk'
    (Nat.le_trans (Nat.le_of_eq hm) (Nat.le_mul_of_pos_left _ hb')))

end A211384Rounding
#print axioms A211384Rounding.Peak.tail_odd
#print axioms A211384Rounding.Peak.tail_previous
#print axioms A211384Rounding.Peak.tail_reset
