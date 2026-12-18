import A211384Aligned22Base

/-!
# Excluding entire exponent families on the aligned pair
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem no_smooth_lower (h : Aligned n p q l V) (hr : r.Prime) (i j : ℕ) :
    a (n-1)≠r^(2^i*3^j) := by
  intro hh
  obtain ⟨_,d,_,hd,hf,_,_,hk⟩ := h.lower_six hr hh
  obtain ⟨z,hz,hz'⟩ := Nat.exists_prime_and_dvd (show d≠1 by omega)
  have hh' := hz'.trans (show d∣2^i*3^j by rw [hk];exact dvd_mul_left ..)
  rcases hz.dvd_mul.mp hh' with h₂|h₃
  · have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h₂)
    subst z;omega
  have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_three).mp (hz.dvd_of_dvd_pow h₃)
  subst z;omega

theorem no_smooth_upper (h : Aligned n p q l V) (hr : r.Prime) (i j : ℕ) (hi : i ≤1) :
    a n≠r^(2^i*3^j) := by
  intro hh
  obtain ⟨_,d,hd,hf,h₀⟩ := h.upper_exponent hr hh
  have h₁ := (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣d by omega)).symm
  have h₂ := (h₁.pow_right j).dvd_of_dvd_mul_right hd
  have h₃ := Nat.le_of_dvd (show 0<2^i by positivity) h₂
  have h₄ := Nat.pow_le_pow_right (by decide : 0<2) hi
  omega

theorem lower_rough (h : Aligned n p q l V) (hr : r.Prime)
    (hs : a (n-1)=r^k) :
    ∃ s, Nat.Prime s ∧ 5≤ s ∧ s∣k := by
  obtain ⟨_,d,_,hd,hf,_,_,hk⟩ := h.lower_six hr hs
  obtain ⟨s,hs',hs₀⟩ := Nat.exists_prime_and_dvd (show d≠1 by omega)
  have hs₁ := hs'.two_le
  refine ⟨s,hs',?_,hs₀.trans (by rw [hk];exact dvd_mul_left ..)⟩
  by_contra! hh
  have ho := hs'.eq_two_or_odd
  rcases (show s=2 ∨ s=3 by omega) with rfl|rfl <;> omega

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.no_smooth_lower
#print axioms A211384Reflect19.Aligned.no_smooth_upper
#print axioms A211384Reflect19.Aligned.lower_rough
