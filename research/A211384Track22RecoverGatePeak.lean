import A211384Track22RecoverGateDetect

/-!
# The combined bounds at a compulsory repayment
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem combined_at_peak (h : Peak p q z) (hx : 3 ≤ x) (hy : x+2*z ≤ q*z)
    (hl : Q p x ≤ b) (hb : b < Q p z) (he : ¬Earlier (p*q*z)) :
    ∃ w, 0 < w ∧ w < 2*z ∧ z ∣ x+w ∧ Q p z ≤ bothBounds (p*q*z) p x b w := by
  have hp := h.pair.left.large
  obtain ⟨w,hw,ht,hd,hg,_⟩ := repayment h (by omega) hy (hl.trans_lt hb) he
  exact ⟨w,hw,ht,hd,hg.trans ((bothBounds_upper hp hx hl he w).1)⟩

theorem combined_at_divisor (h : Peak p q z) (hw : Widest p q z) (ho : p ≠ 2 ∨ ¬2 ∣ d)
    (hd : z=x*d) (hx : 1 < d) (hq : 2*d ≤ q)
    (hr : ∀ w, 0 < w → w < 2*z → z ∣ q*x+w →
      bothBounds (p*q*z) p (q*x) (Q p z-1) w < Q p z) :
    Earlier (p*q*z) := by
  have hz := h.base
  have hv := Nat.mul_le_mul_right x hq
  rw [Nat.mul_assoc,Nat.mul_comm d x,←hd] at hv
  have hh := Nat.mul_le_mul_left (q*x) (by omega : 2 ≤ d)
  rw [Nat.mul_comm _ 2,Nat.mul_assoc,←hd] at hh
  have hl := short_delete h hw ho (by omega : d < q) hd
  by_contra he
  obtain ⟨w,hm,ht,hs,hg⟩ := combined_at_peak h (by omega : 3 ≤ q*x) (by omega)
    (by omega : Q p (q*x) ≤ Q p z-1) (by omega) he
  exact (hr w hm ht hs).not_ge hg

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.combined_at_peak
#print axioms A211384Rounding.LastFall.combined_at_divisor
