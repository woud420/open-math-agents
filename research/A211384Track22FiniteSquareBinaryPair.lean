import A211384Track22FiniteSquareBinaryPeak

/-!
# Any pair of low doubling quotients at the first boundary controls their distance
-/
namespace A211384Rounding

variable {p q z b c x y r d n k X : ℕ}

theorem Prior.binary_distance (h : Prior n) (hx : 0<x) (hy : y≤2*x) (hn : 2*y≤n)
    (hb : Q 2 x≤b) (hc : Q 2 y≤c) : y<x+2*binaryGridBox (c*b) := by
  apply Nat.lt_of_not_ge
  intro he
  obtain ⟨d,hd,hh,hv⟩ := h.binary_grid_record (r:=c*b) (by omega)
  obtain ⟨i,hi,ho,hl,hu⟩ := odd_above (by omega : 0<d) hx
  have h₁ := h.row (by decide : 0<2) hi hd (.inr ho) (by omega)
  exact Nat.not_le_of_lt hv (Nat.le_trans h₁ (low_middle hx hy hl (by omega) hb hc))

theorem Peak.binary_inside (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hr : packCeiling z≤r) (hk : 1<k) (ho : ¬2∣k) (hu : k≤q) :
    Q 2 ((q*z-1)/k)≤r := by
  let y := (q*z-1)/k
  have he := Nat.mul_le_mul_left q hz
  have h₀ : k*y≤q*z-1 := Nat.mul_div_le _ _
  have h₁ : q*z-1<k*(y+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.mul_add,Nat.mul_one] at h₁
  have h₂ : q*(z-1)≤k*y := by rw [Nat.mul_sub,Nat.mul_one];omega
  have h₃ := h.pack_inside hz hb hs hf h₂ (by omega)
  have h₄ : 1<y := by
    apply Nat.lt_of_mul_lt_mul_left (a:=k)
    rw [Nat.mul_one]
    omega
  have h₅ := h.before.row (by decide : 0<2) (by omega : 0<k) h₄ (.inr ho)
    (by rw [Nat.mul_assoc];omega)
  have h₆ : Q 2 (k*y)≤packCeiling z := by
    have hp := positive (by omega : 0<z-1)
    apply (Nat.le_div_iff_mul_le (by omega : 0<2*a (z-1))).mpr
    rw [Nat.mul_left_comm,←Nat.mul_assoc]
    omega
  exact Nat.le_trans h₅ (Nat.le_trans h₆ hr)

theorem Peak.binary_volume (h : Peak 2 q z) (hz : 26≤z) (hq : 5≤q) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hr : packCeiling z≤r) : q*z≤15*binaryGridBox (r*r)+5 := by
  have h₁ := h.binary_inside hz hb hs hf hr (by decide : 1<3) (by decide) (by omega)
  have h₂ := h.binary_inside hz hb hs hf hr (by decide : 1<5) (by decide) hq
  have h₃ := Nat.mul_le_mul hq hz
  have h₄ := h.before.binary_distance (by omega) (by omega)
    (by rw [Nat.mul_assoc];omega) h₂ h₁
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.binary_distance
#print axioms A211384Rounding.Peak.binary_inside
#print axioms A211384Rounding.Peak.binary_volume
