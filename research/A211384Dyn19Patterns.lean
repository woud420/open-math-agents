import A211384Dyn19Joint

/-!
# The two possibilities at steady samples of a 128q drop
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18 Finset
set_option maxHeartbeats 4000000
variable {m t r x y k q : ℕ}

theorem triple_plateau (h : Plateau m)
    (hr : 3*m≤2*r) (_hu : r<2*m) (hl : mult 2 r=3) :
    (∀ s, r≤ s → s<2*m → mult 2 s=3) ∧
    (∀ s, r< s → s<2*m → s.Prime → s%24≠17) ∧ 5*r>8*m := by
  have hm := (by decide : 200≤2^128).trans h.large
  have h₀ := increasing.monotone hr
  rw [h.thrice,mult_eq 2 r,hl] at h₀
  have hh (s : ℕ) (hs : r≤ s) (hs' : s<2*m) : mult 2 s=3 := by
    have h₁ := increasing.monotone hs
    have h₂ := (increasing.monotone (show s≤2*m-1 by omega)).trans_lt h.before
    have h₃ := increasing.monotone (show 3*m≤2*s by omega)
    have h₄ := increasing (show 2*s<4*m by omega)
    rw [h.thrice,mult_eq 2 s] at h₃
    rw [h.four,mult_eq 2 s] at h₄
    have h₅ := Nat.lt_of_mul_lt_mul_right (show 2*a s< mult 2 s*a s by omega)
    have h₆ := Nat.lt_of_mul_lt_mul_right (show mult 2 s*a s<4*a s by omega)
    omega
  have hg (s : ℕ) (hs : r< s) (hs' : s<2*m) (hp : s.Prime) : s%24≠17 := by
    intro he
    have h₁ := hh _ hs.le hs'
    have h₂ := hh (s-1) (by omega) (by omega)
    have h₃ := (gap (show Good s from ⟨hp,by omega,by omega⟩) (by omega)
      (by rw [mult_eq,h₁];have := pos s (by omega);omega)).2
    rw [mult_eq,h₂] at h₃
    have := pos (s-1) (by omega)
    omega
  refine ⟨hh,hg,?_⟩
  by_contra! he
  have hh' := A211384AP19.six (by omega : 155≤r) (by omega : 12*r≤5*(4*m))
  rw [h.four] at hh'
  have := pos m (by omega)
  omega

theorem bivalued (h : Plateau m) (ht : t∈listed m) (hj : Joint t)
    (hr : 2*r=3*t-1) :
    mult 2 r=3 ∨ (mult 2 r=6 ∧ mult 3 t=28 ∧ a r=a (r-1)+4 ∧
      a (t-1)%540=462 ∧ a (3*t)=a (3*t-1)+4) := by
  obtain ⟨hi,hp,hu,hd⟩ := mem_filter.mp ht
  have hl := (mem_Ioc.mp hi).1
  have hm := (by decide : 200≤2^128).trans h.large
  have he : t∈steady m := mem_filter.mpr ⟨ht,hj.2.1⟩
  obtain ⟨_,hc,hc',_⟩ := steady_pattern h.four.le he
  obtain ⟨_,hs,h₁⟩ := hj
  rw [show side t=r by unfold side;omega] at h₁
  have h₂ := increasing.monotone (show 3*m≤2*r by omega)
  rw [h.thrice,mult_eq 2 r] at h₂
  have h₃ := (increasing.monotone (show r≤2*m-1 by omega)).trans_lt h.before
  have h₄ := Nat.lt_of_mul_lt_mul_right (show 2*a r< mult 2 r*a r by omega)
  have h₅ := (by decide +kernel : 72∣a 16).trans (term_dvd (show 16∣r by omega))
  have h₆ := (by decide : 4∣a 3).trans (term_dvd (show 3∣r-1 by omega))
  have h₇ := mult_eq 2 r
  have h₈ := mult_eq 2 (r-1)
  rw [hr] at h₇
  rw [show 2*(r-1)=3*(t-1) by omega,h₁] at h₈
  rcases eq_or_ne (mult 2 r) 3 with h₉|h₉
  · exact .inl h₉
  have h₁₀ : 5≤ mult 2 r := by
    by_contra! h₁₀
    rw [show mult 2 r=4 by omega] at h₇ h₈
    omega
  have hp' := A211384Low18.forced_pattern (by omega) h₁₀ hp (by omega) hr
    (by omega) hs h₁
  obtain ⟨hg,hv,_⟩ := hp'.2.2.2.2.2.2 (by omega)
  rw [hv] at h₇ h₈
  have hh := mult_eq 3 (t-1)
  rw [hs,hg] at hh
  have h₁₁ := (by decide +kernel : 360∣a 32).trans (term_dvd (show 32∣3*t-1 by omega))
  have h₁₂ := mult_eq 3 t
  rw [hg,OMA.A211384.prime_increment t (by omega) hp] at h₁₂
  exact .inr ⟨hv,hg,by omega,by omega,by omega⟩

end A211384Dyn19
#print axioms A211384Dyn19.triple_plateau
#print axioms A211384Dyn19.bivalued
