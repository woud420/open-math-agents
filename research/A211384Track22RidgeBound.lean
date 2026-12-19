import A211384Track22RidgePrice

/-!
# A one-sided bound for all larger rounding arguments
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def ridgeBound (x y k d U T L : Nat) :=
  x*d≤k*y ∧ (2*k≤U → T*ridgePrice x y k d U<L*(U-k)) ∧
    (U=k → T*(k*(2*y))<L)

theorem ridge_small {g : Nat} (h : side x k g t<2*k) :
    side x k g t=0 ∨ side x k g t=k := by
  have hh : Nat.lcm g k∣side x k g t := Nat.dvd_mul_left ..
  have hd := Nat.dvd_trans (Nat.dvd_lcm_right ..) hh
  by_cases he : k<side x k g t
  · have := Nat.le_of_dvd (by omega : 0<side x k g t-k) (Nat.dvd_sub hd (Nat.dvd_refl _))
    omega
  by_cases he' : side x k g t=0
  · exact .inl he'
  have := Nat.le_of_dvd (by omega : 0<side x k g t) hd
  omega

theorem ridgeBound.twice {U T L : Nat} (h : ridgeBound x y k d U T L)
    (hu : 2*k≤U) : T*(k*(2*y))<L := by
  apply Nat.lt_of_mul_lt_mul_right (a:=U-k)
  refine Nat.lt_of_le_of_lt ?_ (h.2.1 hu)
  rw [Nat.mul_assoc T, show k*(2*y)*(U-k)=2*k*((U-k)*y) by ac_rfl]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hu (Nat.le_add_right _ _))

theorem ridgeBound.small {U T L g : Nat} (h : ridgeBound x y k d U T L)
    (hk : 0<k) (hl : 0<L) (hb : 0<b) (ht : b≤t)
    (hu : U=side x k g b)
    (hh : L≤T*(side x k g t*side y d g t*t)) :
    side x k g t=k ∧ side y d g t≤d := by
  have ha : side x k g t≤U := hu ▸ side_anti hb ht
  have hp := scaled_upper t x k g
  have hq := scaled_upper t y d g
  rcases Nat.lt_or_ge (side x k g t) (2*k) with hi|hi
  · rcases ridge_small hi with he|he
    · rw [he,Nat.zero_mul,Nat.zero_mul,Nat.mul_zero] at hh
      omega
    have hc : T*(k*(2*y))<L := by
      rcases Nat.lt_or_ge U (2*k) with h₁|h₁
      · apply h.2.2
        rw [hu] at h₁
        rcases ridge_small h₁ with h₂|h₂ <;> omega
      exact h.twice h₁
    refine ⟨he,?_⟩
    rw [he,Nat.mul_assoc k] at hh
    exact (side_cases y d g t).resolve_left fun hw=>Nat.not_le_of_lt hc
      (Nat.le_trans hh (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)))
  have h₁ := h.2.1 (Nat.le_trans hi ha)
  have h₂ := ridge_price_bound h.1 hk hi ha
    (show (side x k g t-k)*t≤x by rw [Nat.sub_mul];omega) hq
  have h₃ := Nat.mul_le_mul_right (U-k) hh
  rw [Nat.mul_assoc T] at h₃
  exact False.elim (Nat.not_le_of_lt h₁ (Nat.le_trans h₃ (Nat.mul_le_mul_left _ h₂)))

end A211384Rounding
#print axioms A211384Rounding.ridgeBound.twice
#print axioms A211384Rounding.ridgeBound.small
