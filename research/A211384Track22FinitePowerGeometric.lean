import A211384Track22FinitePowerSplit

/-!
# Two neighbouring geometric sums

Write B = a(b), J = B - a(b-1) and a(pb) = QB at a unit step.
For (p-1)T = b-1 and H = pT+1, we have H | pb-1.
With w = a(pb-1)/a(H) and D the jump at H, the two factorizations
give wD+1 ≡ QJ modulo a(T).
-/

namespace A211384Rounding.PowerLoss

variable {p b T H w D J X B q y : ℕ}

theorem geometric_indices (hp : 1 < p) (hb : 1 < b)
    (ht : (p-1)*T = b-1) (hh : H = p*T+1) :
    T ∣ b-1 ∧ T ∣ H-1 ∧ H ∣ p*b-1 ∧ b < H := by
  have ht₀ : 0 < T := Nat.pos_of_mul_pos_left (by omega : 0 < (p-1)*T)
  have h₁ : b < H := by
    rw [Nat.sub_mul,Nat.one_mul] at ht
    omega
  have h₂ : (p-1)*H = p*b-1 := by
    rw [hh,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (p-1) p,ht,Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right p (by omega : 0 < b)
    omega
  exact ⟨⟨p-1,by rw [Nat.mul_comm,ht]⟩,⟨p,by rw [hh,Nat.add_sub_cancel,Nat.mul_comm]⟩,
    ⟨p-1,by rw [Nat.mul_comm H,h₂]⟩,h₁⟩

theorem geometric_relation (hp : 1 < p) (hb : 1 < b)
    (ht : (p-1)*T = b-1) (hh : H = p*T+1)
    (hs : a (p*b) = q * a b) (hu : a (p*b) = a (p*b-1)+1)
    (hj : a b = a (b-1) + J) (hd : a H = a (H-1) + D) :
    ∃ w : ℕ, 0 < w ∧ w < q ∧ a (p*b-1) = w*a H ∧
      w*D+1 ≡ q*J [MOD a T] := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := geometric_indices hp hb ht hh
  obtain ⟨w,hw⟩ := divides h₃
  rw [Nat.mul_comm (a H)] at hw
  have hpp := Nat.mul_lt_mul_of_pos_right hp (show 0 < b by omega)
  rw [Nat.one_mul] at hpp
  have hpos := positive (show 0 < p*b-1 by omega)
  have hw₀ : 0 < w := Nat.pos_of_mul_pos_right (by omega : 0 < w*a H)
  have hlt : w < q := Nat.lt_of_mul_lt_mul_right
    (lt_of_lt_of_le (show w*a H < q*a b by omega)
      (Nat.mul_le_mul_left _ (term_mono h₄.le)))
  refine ⟨w,hw₀,hlt,hw,?_⟩
  have heq : D ≡ a H [MOD a T] := (Nat.modEq_iff_dvd' (by omega)).mpr
    (by rw [hd,Nat.add_sub_cancel];exact divides h₂)
  have heq' : J ≡ a b [MOD a T] := (Nat.modEq_iff_dvd' (by omega)).mpr
    (by rw [hj,Nat.add_sub_cancel];exact divides h₁)
  have h₅ := (heq.mul_left w).add_right 1
  rw [← hw,← hu,hs] at h₅
  exact h₅.trans (heq'.mul_left q).symm

theorem jump_floor (hj : 1 < J) (hw : w < q)
    (hd : w*D+1 ≡ q*J [MOD y]) (hy : q*J ≤ y) :
    J < D := by
  by_contra! h
  have h₁ := Nat.mul_le_mul_right J (show w+1 ≤ q by omega)
  rw [Nat.add_mul,Nat.one_mul] at h₁
  have h₂ := Nat.mul_le_mul_left w h
  have h₃ : w*D+1 < q*J := by omega
  have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₃)
    ((Nat.modEq_iff_dvd' h₃.le).mp hd)
  omega

theorem geometric_jump (hp : 1 < p) (hb : 1 < b)
    (ht : (p-1)*T = b-1) (hh : H = p*T+1)
    (hs : a (p*b) = q * a b) (hu : a (p*b) = a (p*b-1)+1)
    (hj : a b = a (b-1) + J) (hj₁ : 1 < J) (hy : q * J ≤ a T) :
    J < a H - a (H-1) ∧ ¬ H.Prime ∧ J < modulus H := by
  have h₁ := (geometric_indices hp hb ht hh).2.2.2
  have h₂ := strict_index (by omega : H-1 < H)
  obtain ⟨w,hw,hw',_,hd⟩ := geometric_relation hp hb ht hh hs hu hj
    (show a H = a (H-1) + (a H - a (H-1)) by omega)
  have h₃ := jump_floor hj₁ hw' hd hy
  refine ⟨h₃,?_,by have := step_le (by omega : 3 ≤ H);omega⟩
  intro h
  have := prime_step (prime_iff.mpr h) (by omega)
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.geometric_relation
#print axioms A211384Rounding.PowerLoss.geometric_jump
