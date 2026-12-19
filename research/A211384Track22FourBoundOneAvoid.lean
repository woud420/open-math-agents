import A211384Track22FourBoundOneSquare
import A211384Track22MixedShape

/-!
# Uniform separation of the scaled prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem AboveTwo.single_avoid (hg : AboveTwo) (b c : Nat) :
    ∃ u, ∀ n p x, OddBand n b (p*x) → u≤p*x → a (p*x)≤c*modulus (p*x) →
      IsPrime p → 17≤p → (∀ r, Factor (p*x) r → p≤r) →
      ∀ q r z, IsPrime q → IsPrime r → q≠p → r≠p → q<r → x=r*(q*z) → 100≤z := by
  obtain ⟨i,hi⟩ := hg.mixed_spare b c
  obtain ⟨k,hk⟩ := hg.mixed_shape b c
  obtain ⟨j,hj⟩ := hk 100
  refine ⟨i+j,?_⟩
  intro n p x h hx hm hp hl hf q r z hq hr hq' _ hqr he
  apply Nat.le_of_not_lt
  intro hz
  obtain ⟨s,hs,hsp,hsq,hsr⟩ := hi n _ h (by omega) hm p q r
  have hs' : Factor x s := ⟨hs.prime,factor_of_other hs rfl hp hsp⟩
  have hs'' : Factor (q*z) s := ⟨hs.prime,factor_of_other hs' he hr hsr⟩
  have hd := factor_of_other hs'' rfl hq hsq
  have h₁ := hf s hs
  have h₂ := hf q ⟨hq,Nat.dvd_mul_left_of_dvd
    (by rw [he];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _) _⟩
  obtain ⟨v,hv⟩ := hd
  have hv' : v∣p*x := ⟨p*(r*(q*s)),by rw [he,hv];ac_rfl⟩
  have hv₃ : v=1 := by
    have ht := Nat.mul_le_mul_right v (by omega : 17≤s)
    have hp' := Nat.pos_of_dvd_of_pos hv' (Nat.lt_trans Nat.zero_lt_one h.low.1)
    apply Nat.le_antisymm _ (by omega)
    exact Nat.le_of_not_gt (fun he => by
      obtain ⟨d,hd,k,hk⟩ := prime_factor he
      have := hf d ⟨hd,Nat.dvd_trans ⟨k,hk⟩ hv'⟩
      have := Nat.le_of_dvd hp' (show d∣v from ⟨k,hk⟩)
      omega)
  rw [hv₃,Nat.mul_one] at hv
  have ha (a₁ a₂ a₃ : Nat) (ha₁ : IsPrime a₁) (ha₂ : IsPrime a₂) (ha₃ : IsPrime a₃)
      (h₁ : p<a₁) (h₂ : a₁<a₂) (h₃ : a₂<a₃) (h₄ : x=a₁*(a₂*(a₃*1))) : 100≤a₁ := by
    have hh : FourSupport p a₁ a₂ a₃ 1 := by
      intro d ht hd
      have := ht.large
      have := Nat.eq_one_of_dvd_one hd
      omega
    rw [h₄] at h hm hx
    exact (hj n _ _ _ _ _ h hp ha₁ ha₂ ha₃ h₁ h₂ h₃ hh hm (by decide) (by omega)).2.2.1
  by_cases h₃ : s<q
  · have := ha s q r hs.prime hq hr (by omega) h₃ hqr (by rw [he,hv,Nat.mul_one];ac_rfl)
    omega
  by_cases h₄ : s<r
  · have := ha q s r hq hs.prime hr (by omega) (by omega) h₄ (by rw [he,hv,Nat.mul_one];ac_rfl)
    omega
  have := ha q r s hq hr hs.prime (by omega) hqr (by omega) (by rw [he,hv,Nat.mul_one];ac_rfl)
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.single_avoid
