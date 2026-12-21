import A211384Track22FiniteGreedyOriginOctAdvance

/-!
# Combining the partial repeated-product estimates
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_oct_combine {A B C D M Y : Nat}
    (ha : M≤A) (hb : A^i≤B^d) (hc : C^k*B≤Y^i)
    (hd : D^(k+1)*A≤Y^d*C) :
    D^((k+1)*(k*d))*M^(k*d+i)≤Y^(d*(k*d)+i*d) := by
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
  rw [Nat.pow_add A,←Nat.mul_assoc,Nat.pow_mul D,←Nat.mul_pow]
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hd _) hb)
  rw [Nat.mul_pow,Nat.mul_assoc,Nat.pow_mul C,←Nat.mul_pow]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _))
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add]

theorem Peak.origin_oct_combine (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (ht : ∀ r∈z.primeFactors,p^k<r)
    (hd : z.primeFactors.card=d) (hi : (originOctBand z (p^(k+1))).card=i) :
    Q p z^((k+1)*(k*d))*(a z*a z.sqrt^(d-2))^(k*d+i)≤a (z-1)^(d*(k*d)+i*d) := by
  have ho : 2<p := by have := h.pair.odd;have := h.pair.left.large;omega
  have he := (h.high_slot (by omega) hs hf hh).2.1
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<p))
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hu : ∀ b, RungCover z 1 b → a z∣b := by
    intro b h'
    rw [ha]
    by_contra! hm
    obtain ⟨s,i,hs,hi,hv⟩ := missing_modulus hm
    exact hv (by simpa only [Nat.one_mul] using h' s i hs hi)
  have hw : ∀ b, RungCover z (p*1) b → Q p z*a (1*z)∣b := by
    intro b h'
    rw [Nat.mul_one] at h'
    rw [Nat.one_mul,quot]
    exact h'.one h.pair.left ha hb
  have h₁ := root_product h.base he (by decide : 0<1) hu
  have h₂ := rung_lower_quot (by omega : 0<z) (by omega : 0<p) (by decide : 0<1) hw (u:=Q p z) rfl
  simp only [Nat.one_mul] at h₁ h₂
  subst d i
  exact A211384Rounding.origin_oct_combine h₁ (origin_oct_band z _)
    (h.before.origin_oct_payment h.pair.left (by omega) hn he ho ht)
    (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₂ _))
      (h.before.origin_oct_advance h.pair.left (by omega) hn he ho ht))

end A211384Rounding
#print axioms A211384Rounding.origin_oct_combine
#print axioms A211384Rounding.Peak.origin_oct_combine
