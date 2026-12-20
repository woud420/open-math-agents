import A211384Track22FiniteSpanGridThinChoose
import A211384Track22FiniteTieBoostPrimes

/-!
# A doubling chain stopping at twice the base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b c : Nat}

theorem span_pack_reach (hq : q≤z) (hm : 2≤m) (hy : m*y≤q*z)
    (he : 2*z<y) :
    ∃ i, 1< i ∧ q*(z-1)≤(2*m-1)*i ∧ (2*m-1)*i<q*z ∧ y≤2*i := by
  have hl : 2*m<q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=z)
    rw [Nat.mul_comm 2 m,Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left he (by omega)) hy
  have hp : 0<q*(z-1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨i,_,ha,hb⟩ := ceil_mul (by omega : 0<2*m-1) hp
  have hv : y≤2*i := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<m)
    have hd := Nat.mul_le_mul_right (2*m-1) hy
    have hf : (q*z)*(2*m-1)≤q*(z-1)*(2*m) := by
      rw [Nat.mul_assoc,Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
      omega
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*m-1)
    exact Nat.le_trans (Nat.le_trans hd hf)
      (Nat.le_trans (Nat.mul_le_mul_right _ ha) (Nat.le_of_eq (by ac_rfl)))
  rw [Nat.mul_sub q,Nat.mul_one] at hb
  have := Nat.le_mul_of_pos_right q (by omega : 0<z)
  exact ⟨i,by omega,by rwa [Nat.mul_comm _ i],by rw [Nat.mul_comm _ i];omega,hv⟩


theorem Peak.span_pack_chain (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : q≤z) (hm : 2≤m) (hy : m*y≤q*z)
    (ht : q≤2^t*(m-1)) :
    a y≤a (2*z)^(t+1) := by
  have hu {y t : Nat} (hl : y≤2*z) : a y≤a (2*z)^(t+1) :=
    Nat.le_trans (term_mono hl) (Nat.le_self_pow (by omega) _)
  induction t generalizing m y with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at ht
    have := Nat.le_of_mul_le_mul_left (Nat.le_trans hy (Nat.mul_le_mul_right _
      (by omega : q≤m))) (by omega)
    exact hu (by omega)
  | succ t ih =>
    by_cases h₀ : y≤2*z
    · exact hu h₀
    obtain ⟨i,hi,h₁,h₂,h₃⟩ := span_pack_reach hq hm hy (by omega)
    have h₄ := h.pack_fan hz hb hs hf hi (by omega : ¬2∣2*m-1) h₁ h₂
    have h₅ : Q 2 i≤a (2*z) := Nat.le_trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<2))
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<z-1))) h₄.le)
    have h₆ := ih (by omega : 2≤2*m-1) h₂.le (by
      rw [show 2*m-1-1=2*(m-1) by omega,←Nat.mul_assoc,←Nat.pow_succ]
      exact ht)
    rw [Nat.pow_succ']
    exact Nat.le_trans (term_mono h₃) (by rw [←quot];exact Nat.mul_le_mul h₅ h₆)

end A211384Rounding
#print axioms A211384Rounding.span_pack_reach
#print axioms A211384Rounding.Peak.span_pack_chain
