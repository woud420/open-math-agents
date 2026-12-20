import A211384Track22FiniteFourthTally

/-!
# Three or four more prime factors at each additional power of the side prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.root_three_simple (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : ∀ r∈z.primeFactors,p^k<r) (hp : 3≤p)
    (h₁ : a (z-1)^4<c*a z) (h₂ : c≤a (Nat.sqrt z)) :
    3*k+4<z.primeFactors.card := by
  have hy := step_base_size (by omega : 26≤z)
  have hw := Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_left _
    (Nat.le_trans (h.interp_half (by omega) hp)
      (Nat.mul_le_mul h.loss.le (term_mono (show (z+1)/2≤z-1 by omega)))))
  rw [Nat.pow_succ,←Nat.mul_assoc] at hw
  have hd := Nat.lt_of_mul_lt_mul_right hw
  have hx := h.rung_scale_many hz hs hf hh hp ht
  have hb : c^1=c := Nat.pow_one c
  exact root_boost (by omega : 1<a (z-1)) (positive (Nat.sqrt_pos.mpr (by omega)))
    (h.root_side hz hs hf hh ht hp) (b:=1) (c:=1) (u:=3) (v:=4) (T:=c) (by rw [hb];exact hd.le)
    (by rwa [hb]) h₂ (by omega)

theorem Peak.root_three (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : ∀ r∈z.primeFactors,p^k<r) (hp : 3≤p)
    (hm : 3*multiplier (p*q*z)≤a (Nat.sqrt z)) :
    3*k+3<z.primeFactors.card := by
  have hy := step_base_size (by omega : 26≤z)
  have hx := h.rung_grow hz hs hf hh
  have hc := h.root_two hz hs hf hh ht hp hx hm
  have hd := (h.rung_product hz hs hf hh hp).2.1
  rw [show 9=3^2 by decide,←Nat.mul_pow] at hd
  exact root_boost (by omega : 1<a (z-1)) (positive (Nat.sqrt_pos.mpr (by omega)))
    (h.root_side hz hs hf hh ht hp) (b:=2) (c:=1) hd.le
    (by rw [Nat.pow_one];exact hx) hm (by omega)

theorem Peak.root_four (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : ∀ r∈z.primeFactors,p^k<r) (hp : 3≤p)
    (hl : Q p z*a (z-1)<b*Q p (z-1)) (hr : Q q z*a (z-1)<c*Q q (z-1))
    (hm : 3*multiplier (p*q*z)*(b*c)≤a (Nat.sqrt z)) :
    4*k+4<z.primeFactors.card := by
  have hy := step_base_size (by omega : 26≤z)
  have hx := h.fourth_two hz hh hl hr
  have hc := h.root_three_simple hz hs hf hh ht hp hx hm
  have hd := (h.fourth_slot hz hp hh hx).2.1
  have hb : 0<b*c := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hx))
  have he : a (z-1)^4≤(3*multiplier (p*q*z)*(b*c))^2*Q p z := by
    rw [Nat.mul_pow,Nat.mul_pow,show 3^2=9 by decide]
    exact le_trans hd.le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_pow
      (by decide : 0<2))))
  exact root_boost (by omega : 1<a (z-1)) (positive (Nat.sqrt_pos.mpr (by omega)))
    (h.root_side hz hs hf hh ht hp) (b:=2) (c:=1) he
    (by rw [Nat.pow_one];exact hx) hm (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.root_three_simple
#print axioms A211384Rounding.Peak.root_three
#print axioms A211384Rounding.Peak.root_four
