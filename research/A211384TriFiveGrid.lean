import A211384TriPrevious

/-!
# The fivefold scale before an exceptional bad double
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {s q m : ℕ}

theorem five_ratio (hq : q.Prime) (hs : s=5*q) (ha : a (5*s)=M (5*s)) :
    a (5*s)=31*a s ∧ ¬31∣mult q 5 := by
  have h : TwoBases 5 q 5 := by
    refine ⟨by decide,hq,by decide,fun r hr hr' => .inl ?_⟩
    exact (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp hr'
  have h₀ : s=q*5 := by omega
  rw [h₀,←mul_assoc] at ha
  have h₁ := h.cross ha
  rw [show mult 5 5=31 by decide +kernel,←h₀] at h₁
  have h₂ := mult_lower (show 0<s by have := hq.pos;omega) 5
  have h₃ : mult 5 s∣31 := ⟨_,by rw [mul_comm];exact h₁.symm⟩
  have h₄ := ((Nat.dvd_prime (by decide : Nat.Prime 31)).mp h₃).resolve_left (by omega)
  refine ⟨by rw [mult_eq,h₄],fun hh => ?_⟩
  rw [Nat.gcd_eq_left hh,h₄] at h₁
  omega

theorem five_grid (hm : 13 ≤ m) (hu : Bad (2*(2*m))) (hv : mult 2 (2*m)=2)
    (he : a (2*m)=2*a (2*m-1)+1) (hq : q.Prime) (hs : s=5*q)
    (h : 2*(2*m)-1=5*s) :
    a (5*s)=31*a s ∧ 4*a (2*m-1)+1=31*a s ∧ a s%48=47 ∧
    (mult 2 s=3 ∨ mult 2 s=6) ∧ mult 3 s=16 ∧ mult 4 s=18 := by
  obtain ⟨_,_,hw,hy,hM,h₀,hc⟩ := exact_before (by omega) hu hv he
  rw [h] at hM h₀ hc
  have hh := (five_ratio hq hs hM).1
  have h₁ := hc.of_dvd_left (term_dvd (dvd_mul_left s 5))
  have h₂ := increasing (show 2*s<2*m-1 by omega)
  have h₃ := increasing (show 2*m<3*s by omega)
  have h₄ := increasing (show 3*s<4*s by omega)
  have h₅ := increasing (show 4*s<2*(2*m-1) by omega)
  rw [mult_eq 2 (2*m-1),hw] at h₅
  have h₆ : 3∣mult 2 s := by
    have ht := even_three (dvd_mul_right 2 s)
    rw [mult_eq 2 s] at ht
    exact (h₁.symm.of_dvd_left (by decide : 3∣6)).dvd_of_dvd_mul_right ht
  have h₇ : 4∣mult 3 s := by
    have ht := (by decide : 4∣a 3).trans (term_dvd (dvd_mul_right 3 s))
    rw [mult_eq 3 s] at ht
    exact ((h₁.symm.of_dvd_left (by decide : 2∣6)).pow_left 2).dvd_of_dvd_mul_right ht
  have h₈ : 6∣mult 4 s := by
    have ht := (by decide : 6∣a 4).trans (term_dvd (dvd_mul_right 4 s))
    rw [mult_eq 4 s] at ht
    exact h₁.symm.dvd_of_dvd_mul_right ht
  have ht := mult_lower (show 0<s by omega) 2
  have ht₂ := Nat.lt_of_mul_lt_mul_right (show mult 2 s*a s<8*a s by rw [←mult_eq];omega)
  have ht₃ := Nat.lt_of_mul_lt_mul_right (show 15*a s < mult 3 s*a s by rw [←mult_eq];omega)
  have ht₄ := Nat.lt_of_mul_lt_mul_right (show mult 4 s*a s<24*a s by rw [←mult_eq];omega)
  rw [mult_eq 3 s,mult_eq 4 s] at h₄
  have := Nat.lt_of_mul_lt_mul_right h₄
  exact ⟨hh,by omega,by omega,by omega,by omega,by omega⟩

end A211384Edge
#print axioms A211384Edge.five_ratio
#print axioms A211384Edge.five_grid
