import A211384Track22FiniteTieFund

/-!
# Each new charge divides a greedy multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_fund_mod (hp : IsPrime p) (hi : 0< i) (hb : a i∣b)
    (he : ∀ j, 0<j → j< i → j∣i → a (p*j)∣b) :
    modulus (p*i)∣b := by
  by_contra! hm
  obtain ⟨r,y,hr,hy,hl⟩ := missing_modulus hm
  have hr' := hr.large
  have hp' := hp.large
  by_cases ht : r=p
  · subst r
    rw [←Nat.mul_left_cancel (by omega : 0<p) hy] at hl
    exact hl hb
  have hn : ¬r∣p := fun hv=>ht ((hp.factors r hv).resolve_left (by omega))
  obtain ⟨v,hv⟩ := (hr.coprime_of_not_dvd hn).dvd_of_dvd_mul_left (show r∣p*i from ⟨y,hy⟩)
  have h₁ : 0<v := Nat.pos_of_mul_pos_left (by omega : 0<r*v)
  have h₂ := lt_index hr' h₁
  rw [hv,Nat.mul_left_comm] at hy
  rw [←Nat.mul_left_cancel (by omega : 0<r) hy] at hl
  exact hl (he v h₁ (by omega) (by rw [hv];exact Nat.dvd_mul_left ..))

theorem tie_fund_charge (hp : IsPrime p) (hi : 0< i) (hb : a i∣b)
    (he : ∀ j, 0<j → j< i → j∣i → a (p*j)∣b) :
    residual (a (p*i)) b ∣ multiplier (p*i) := by
  have hv := Nat.mul_pos (show 0<p by have := hp.large;omega) hi
  apply (residual_spec (positive hv)).mpr
  exact Nat.dvd_trans (by rw [multiplier_eq hv] : a (p*i) ∣ multiplier (p*i)*modulus (p*i))
    (Nat.mul_dvd_mul_left _ (tie_fund_mod hp hi hb he))

theorem tie_fund_smooth (hp : IsPrime p) (hi : 0< i) (hb : a i∣b)
    (he : ∀ j, 0<j → j< i → j∣i → a (p*j)∣b)
    (hl : 3≤p*i) (ht : t<residual (a (p*i)) b) :
    t*a (p*i)≤(t+1)*a (p*i-1) :=
  shift_mult_le hl (Nat.lt_of_lt_of_le ht (Nat.le_of_dvd
    (mul_pos_of_step (by omega)) (tie_fund_charge hp hi hb he)))

end A211384Rounding
#print axioms A211384Rounding.tie_fund_mod
#print axioms A211384Rounding.tie_fund_charge
#print axioms A211384Rounding.tie_fund_smooth
