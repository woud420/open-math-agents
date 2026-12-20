import A211384Track22FiniteSpanRisePriced

/-!
# A cluster of logarithmic size even when the base has smaller prime factors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem Peak.span_rise_budget (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 7≤q)
    (hb : RungEarly q z 1 b) (hb' : 0<b)
    (hc : 14*12^(Nat.log 2 (q+1)-2)*b≤a (Nat.sqrt z)^(2*(Nat.log 2 (q+1)-2)))
    (ht : z≤2^(t^2)) :
    ∃ e, ScalePacket z q q e ∧ Nat.log 2 (q+1)≤e.card ∧ ∀ r∈e,r≤2^(4*t) := by
  let k := Nat.log 2 (q+1)-2
  have hk' : 3≤Nat.log 2 (q+1) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hk : 0<k := by unfold k;omega
  have h₀ : 4*2^k=2^(Nat.log 2 (q+1)) := by
    rw [show (4:Nat)=2^2 by decide,←Nat.pow_add,show 2+k=Nat.log 2 (q+1) by unfold k;omega]
  have h₁ : 4*2^k≤q+1 := by rw [h₀];exact Nat.pow_log_le_self _ (by omega)
  have h₂ : 2^(k+1)≤q := by rw [Nat.pow_succ];have := Nat.two_pow_pos k;omega
  have h₃ : q≤2^(2*(k+1)) := by
    have h₁ := Nat.lt_pow_succ_log_self (by decide : 1<2) (q+1)
    exact Nat.le_trans (by omega : q≤2^(Nat.log 2 (q+1)+1))
      (Nat.pow_le_pow_right (by decide) (by unfold k;omega))
  have hm : RungPack z q 1 (2*k+2) := by
    have hl := Nat.pow_le_pow_right (positive (Nat.sqrt_pos.mpr (by omega : 0<z)))
      (by omega : 2*k≤2*k+1)
    apply h.span_rise_strong (m:=2*k+1) hz hs hf hh hd h₁ (by decide) hb hb'
    rw [Nat.pow_one,Nat.mul_one,show 2*k+1+1=2*(k+1) by omega,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans hc hl)
  have h₄ := (A211384Rounding.span_grid_density (by omega) h.pair.right.large hm).1
  have h₅ := Nat.le_trans (Nat.pow_le_pow_left h₂ _) (Nat.le_trans h₄ ht)
  rw [←Nat.pow_mul] at h₅
  have h₆ := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h₅
  have h₇ : k+1≤t := by nlinarith
  let u := t/(k+1)+1
  have h₈ : t<(k+1)*u := Nat.lt_mul_div_succ _ (by omega)
  have h₉ : (k+1)*u≤2*t := by
    have h₉ := Nat.mul_div_le t (k+1)
    unfold u
    rw [Nat.mul_succ]
    omega
  have ht' : z<q^(u*((k+1)*u+1)) := by
    apply Nat.lt_of_le_of_lt ht
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_left h₂ _)
    rw [←Nat.pow_mul,←Nat.mul_assoc]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
  obtain ⟨e,he,hv,hw⟩ := h.span_rise_priced hz hs hf hh hd h₁ hb hb' (u:=u) (Nat.succ_pos _)
    (by omega : k+k=2*k) hc ht'
  refine ⟨e,he,by unfold k at hv;omega,fun r hr=>?_⟩
  apply Nat.le_trans (hw r hr)
  apply Nat.le_trans (Nat.pow_le_pow_left h₃ _)
  rw [←Nat.pow_mul,Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.span_rise_budget
