import A211384Track22OffsetKBound

/-!
# The first offset itself supplies a smaller prime for the period argument
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_small_factor (hu : 1<u) (hv : 1<v) (hw : 1<w)
    (he : t=u*(v*w)) : ∃ r, IsPrime r ∧ r∣t ∧ r^3≤t := by
  have hs : ∃ s, 1<s ∧ s∣t ∧ s≤u ∧ s≤v ∧ s≤w := by
    subst t
    by_cases h₁ : u≤v ∧ u≤w
    · exact ⟨u,hu,Nat.dvd_mul_right ..,by omega⟩
    by_cases h₂ : v≤w
    · exact ⟨v,hv,Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..),by omega⟩
    exact ⟨w,hw,Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..),by omega⟩
  obtain ⟨s,hs,hd,h₁,h₂,h₃⟩ := hs
  obtain ⟨r,hr,hr'⟩ := prime_factor hs
  have hh := Nat.le_of_dvd (by omega : 0<s) hr'
  refine ⟨r,hr,Nat.dvd_trans hr' hd,?_⟩
  rw [he,show 3=2+1 by decide,Nat.pow_succ',Nat.pow_two]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))

theorem FirstWeak.offset_cube (h : FirstWeak p q z) (hz : 3≤z) (hl : p≤q)
    (ht : t=2*z+1) (hp : 4*(t-1)*t≤p) :
    ∃ r, IsPrime r ∧ r∣t ∧ r^3≤t ∧ p<4*(r^z-1)*r^z := by
  have hh := h.offset_many_sharp hz (by decide : 0<1) (t:=t) (by omega)
    (by have := Nat.mul_le_mul_right t (by omega : 6*(2*1)≤4*(t-1));omega)
    (by rw [←Nat.mul_assoc, Nat.mul_assoc 4 (2*1) z,show 2*1*z=t-1 by omega]
        exact Nat.le_trans hp hl)
  obtain ⟨u,v,w,hu,hv,hw,he⟩ := hh
  obtain ⟨r,hr,hd,h₁⟩ := offset_small_factor hu hv hw he
  refine ⟨r,hr,hd,h₁,h.offset_period_cap hz hl hr ?_⟩
  intro hc
  have := Nat.le_of_dvd (by omega : 0<t-2*z) (Nat.dvd_sub hd hc)
  have := hr.large
  omega

theorem FirstWeak.offset_bound (h : FirstWeak p q z) (hz : 3≤z) (hl : p≤q) :
    p^3<64*(2*z+1)^(2*z) := by
  let t := 2*z+1
  have ht : t=2*z+1 := rfl
  have hi : ∃ x, p<4*x*x ∧ x^3≤t^z := by
    by_cases hp : 4*(t-1)*t≤p
    · obtain ⟨r,_,_,hr,hc⟩ := h.offset_cube hz hl ht hp
      refine ⟨r^z,Nat.lt_of_lt_of_le hc
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))),?_⟩
      rw [←Nat.pow_mul,Nat.mul_comm z,Nat.pow_mul]
      exact Nat.pow_le_pow_left hr z
    have hb := Nat.mul_le_mul_right t (Nat.mul_le_mul_left 4 (Nat.sub_le t 1))
    exact ⟨t,by omega,Nat.pow_le_pow_right (by omega) hz⟩
  obtain ⟨x,h₁,h₂⟩ := hi
  have hu := Nat.pow_lt_pow_left h₁ (by decide : 3≠0)
  rw [Nat.mul_pow,Nat.mul_pow, Nat.mul_assoc] at hu
  have he := Nat.mul_le_mul_left (4^3) (Nat.mul_le_mul h₂ h₂)
  rw [←Nat.pow_two (t^z),←Nat.pow_mul,Nat.mul_comm z] at he
  exact Nat.lt_of_lt_of_le hu he

end A211384Rounding
#print axioms A211384Rounding.offset_small_factor
#print axioms A211384Rounding.FirstWeak.offset_cube
#print axioms A211384Rounding.FirstWeak.offset_bound
