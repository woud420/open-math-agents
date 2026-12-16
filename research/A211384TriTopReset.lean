import A211384TriFiveBelow

/-!
# A prime reduced numerator moves a reset down a full factor
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Edge A211384Prong
set_option maxHeartbeats 3000000

open A211384Universal.Budget

variable {p q z : ℕ}

theorem prime_reset_below (h : TwoBases p q z) (hp : 5 ≤ p)
    (hs : 8 ≤ q*z) (hb : (top p q z).Prime)
    (hv : mult 2 (p*q*z)=2) (ha : a (p*q*z)=M (p*q*z)) :
    ∃ t, 8 ≤ t ∧ p*t ≤ p*q*z ∧ 2 < mult 2 (t-1) ∧
      (∀ i, t ≤ i → i ≤ q*z → mult 2 i=2 ∧ 3∣a i ∧ ¬i.Prime) ∧
      (2^129 ≤ q*z → 5*(q*z)<6*t) := by
  have hd := prime_top_dvd h hp (by decide : 1 ≤ 2) hb (by simpa) hv
  have h₁ := Nat.le_of_dvd (by decide : 0<2*1) hd
  have h₂ := mult_lower (show 0<q*z by omega) 2
  obtain ⟨t,ht,hu,hw,he⟩ := entry hs (by omega)
  refine ⟨t,ht,by rw [mul_assoc p q]; exact Nat.mul_le_mul_left _ hu,hw,he,?_⟩
  intro hh
  have hl : 2^128 ≤ 5*(q*z)/6 := by norm_num at hh ⊢;omega
  obtain ⟨f,hf⟩ := A211384SixthBand.many hl
  obtain ⟨hr,hr',hr''⟩ := hf 0
  by_contra! h₀
  exact (he _ (by omega : t ≤ f 0) (by omega)).2.2 hr

theorem prime_reset_first (h : TwoBases p q z) (hp : 5 ≤ p)
    (hs : 8 ≤ q*z) (hb : (top p q z).Prime)
    (hv : mult 2 (p*q*z)=2)
    (hf : ∀ t, 8 ≤ t → t < p*q*z → mult 2 t=2 → mult 2 (t-1)=2) :
    a (p*q*z)=2*M (p*q*z) ∧ mult 2 (p*q*z-1)=3 ∧ mult 2 (q*z)=4 := by
  have hl : q*z < p*q*z := by
    rw [mul_assoc p q]
    simpa using Nat.mul_lt_mul_of_pos_right h.1.one_lt (show 0<q*z by omega)
  have aux (x : ℕ) (hx : 8 ≤ x) (hx' : x<p*q*z) (he : mult 2 x=2) : False := by
    obtain ⟨t,ht,hu,hw,he'⟩ := entry hx he
    exact hw.ne (hf t ht (hu.trans_lt hx') (he' t le_rfl hu).1).symm
  have h₀ := low_double (by omega) hv
  have h₁ := mult_lower (show 0<p*q*z-1 by omega) 2
  have hw : 2 < mult 2 (p*q*z-1) :=
    lt_of_le_of_ne h₁ (fun e => aux _ (by omega) (by omega) e.symm)
  obtain ⟨hd,ha,hw'⟩ := (prime_top_drop h hp (by omega) hb hv hw).resolve_left (aux _ hs hl)
  exact ⟨ha,hw',hd⟩

end A211384Tri
#print axioms A211384Tri.prime_reset_below
#print axioms A211384Tri.prime_reset_first
