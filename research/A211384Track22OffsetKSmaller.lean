import A211384Track22OffsetKAlternative

/-!
# Two distinct prime divisors force a smaller base and a smaller common divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FirstWeak.offset_gcd_descent (h : FirstWeak p q z) (hz : 3≤z)
    (hm : 0<m) (ht : t=2*m*z+1) (hp : 6*(2*m)*t≤p) (hq : 4*(2*m)*(z*t)≤q)
    (he : ¬ThreeDistinct t) :
    ∃ r s x, IsPrime r ∧ IsPrime s ∧ r<s ∧ 1<x ∧ t=r*(s*x) ∧ x<m*z ∧
      ∀ u, 1<u → u∣t → G r s x<G (2*m) u z := by
  have hk := Nat.lt_of_lt_of_le (by decide : 1<2) (Nat.le_mul_of_pos_right _ hm)
  have hb := Nat.lt_trans h.base (lt_index hk (by omega))
  have ht' := ht
  rw [Nat.mul_assoc 2 m] at ht'
  have ho : ¬2∣t := by omega
  rcases one_or_two (by omega : 1<t) with ⟨r,x,hr,hx,hy,hc⟩|⟨r,s,x,hr,hs,hl,hx,hy⟩
  · have hh := h.offset_four hz hm ht hp hq
    rw [hy,←pitch hr.large hx,modulus_repeated hr hx hc,Nat.one_mul] at hh
    have h₁ := Nat.mul_le_mul_right x hr.large
    have := term_mono (by omega : x≤m*z)
    omega
  have hh : 1<x := by
    by_cases hv : x=1
    · subst x
      rw [Nat.mul_one] at hy
      exact False.elim (h.offset_nonpair hz hm ht hp hq r s hr hs hy)
    omega
  have hr' := hr.large
  have h₁ : 3≤r := by
    by_cases hv : r=2
    · exact False.elim (ho (by rw [hy,hv];exact Nat.dvd_mul_right ..))
    omega
  have h₂ := Nat.mul_le_mul_right x (Nat.mul_le_mul h₁ (by omega : 4≤s))
  rw [Nat.mul_assoc r s] at h₂
  refine ⟨r,s,x,hr,hs,hl,hh,hy,by omega,?_⟩
  intro u hu hd
  exact h.before.offset_smaller hr hs hl hh hy (h.offset_before hz hk ht hp) (by omega)
    he (h.offset_all hz hk ht hp hq hu hd).2

end A211384Rounding
#print axioms A211384Rounding.FirstWeak.offset_gcd_descent
