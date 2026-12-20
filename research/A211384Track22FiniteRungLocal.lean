import A211384Track22FiniteRungCost

/-!
# A large earlier quotient forced by the top modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rung_cost_local (hz : 0<z) (hu : 0<u) (hw : 0<w)
    (h : ∀ b, RungCover z (u*w) b → modulus (u*w*z)∣b)
    (hh : c*2^k*a (w*z)<modulus (u*w*z)*c) (ht : 2≤t) (hs : ∀ s∈z.primeFactors, t<s) :
    ∃ s∈z.primeFactors, k^2*(t-1)<rungCost u w (z/s)^2*s^3 := by
  have he := rung_cost_prod hz hu hw h
  rw [Nat.mul_assoc,Nat.mul_comm c] at hh
  have hl := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right hh) he)
  have hm := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hl
  by_contra! hf
  have hb := tie_mass_tail (s:=z.primeFactors) (f:=fun s=>rungCost u w (z/s))
    hf (fun _ hs=>(Nat.mem_primeFactors.mp hs).1) ht hs
  exact Nat.not_lt_of_ge hb (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left hm (by decide : 2≠0)) (by omega))

theorem Peak.rung_cost_top (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 3*multiplier (p*q*z)^2*2^k≤a (z-1)^2)
    (ht : 2≤t) (hl : ∀ s∈z.primeFactors, t<s) :
    ∃ s∈z.primeFactors, k^2*(t-1)<rungCost p q (z/s)^2*s^3 := by
  obtain ⟨ha,hb,hc⟩ := h.step_resets (by omega) (by omega) hs hf
  have hq := h.pair.right.large
  have hu := h.rung_grow hz hs hf hh
  have hv := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (Nat.le_trans
    (h.interp_half (by omega) hp) (Nat.mul_le_mul_left _ (term_mono
      (show (z+1)/2≤z-1 by omega)))))
  rw [Nat.pow_succ _ 2,←Nat.mul_assoc _ (Q ..)] at hv
  have hm := Nat.lt_of_le_of_lt hk (Nat.lt_of_mul_lt_mul_right hv)
  have hh' := Nat.mul_lt_mul_of_pos_right hm
    (positive (Nat.mul_pos (by omega : 0<q) (by omega : 0<z)))
  rw [Nat.mul_assoc _ (Q ..),quot,←Nat.mul_assoc p q,
    ←multiplier_eq (Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)) (by omega : 0<z))]
    at hh'
  refine rung_cost_local (by omega) (by omega) (by omega)
    (fun _ he=>he.pair h.pair.left h.pair.right ha hb hc)
    (c:=3*multiplier (p*q*z)^2) ?_ ht hl
  apply Nat.lt_of_lt_of_eq hh'
  rw [Nat.pow_two]
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.rung_cost_local
#print axioms A211384Rounding.Peak.rung_cost_top
