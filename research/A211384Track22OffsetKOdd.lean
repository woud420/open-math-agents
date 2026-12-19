import A211384Track22OffsetKCap

/-!
# Even multipliers force two distinct primes in the offset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- An offset by one from an even multiple cannot be a prime power. -/
theorem FirstWeak.offset_odd (h : FirstWeak p q z) (hz : 3≤z)
    (hm : 0<m) (ht : t=2*m*z+1) (hp : 6*(2*m)*t≤p) (hq : 4*(2*m)*(z*t)≤q)
    (hr : IsPrime r) : t≠r*r^i := by
  intro he
  have hh := h.offset_four hz hm ht hp hq
  rw [he,power_modulus hr] at hh
  have hy := hr.large
  have h₁ : m*z<r^i := by
    apply Nat.lt_of_not_ge
    intro hv
    have := term_mono hv
    omega
  have h₂ : 3≤r := by
    by_cases hr : r=2
    · rw [hr] at he
      rw [Nat.mul_assoc 2 m] at ht
      omega
    omega
  have := Nat.mul_le_mul h₂ (show m*z+1≤r^i by omega)
  rw [Nat.mul_assoc 2 m] at ht
  omega

theorem FirstWeak.offset_distinct (h : FirstWeak p q z) (hz : 3≤z)
    (hm : 0<m) (ht : t=2*m*z+1) (hp : 6*(2*m)*t≤p) (hq : 4*(2*m)*(z*t)≤q) :
    ∃ r s, IsPrime r ∧ IsPrime s ∧ r≠s ∧ r∣t ∧ s∣t := by
  have hh := h.offset_four hz hm ht hp hq
  have hk := Nat.lt_of_lt_of_le (by decide : 1<2) (Nat.le_mul_of_pos_right _ hm)
  have hv := Nat.lt_trans (by omega : 2<z) (lt_index hk (by omega))
  obtain ⟨r,hr,x,hx⟩ := prime_factor (by omega : 1<t)
  have ha (u : Nat) (hu : 0<u) (hn : ¬∃ i, u=r^i) :
      ∃ s, IsPrime s ∧ r≠s ∧ s∣u := by
    induction u using Nat.strongRecOn with
    | ind u ih =>
      have hy : 1<u := by
        by_cases he : u=1
        · exact False.elim (hn ⟨0,he⟩)
        omega
      obtain ⟨s,hs,y,he⟩ := prime_factor hy
      by_cases hv : r=s
      · subst s u
        have h₁ := Nat.pos_of_mul_pos_left hu
        obtain ⟨w,hw,hh',hd⟩ := ih y (lt_index hr.large h₁) h₁
          (by rintro ⟨i,hi⟩;exact hn ⟨i+1,by rw [hi,Nat.pow_succ']⟩)
        exact ⟨w,hw,hh',Nat.dvd_trans hd (Nat.dvd_mul_left ..)⟩
      exact ⟨s,hs,hv,⟨y,he⟩⟩
  obtain ⟨s,hs,hu,hd⟩ := ha x (Nat.pos_of_mul_pos_left (by omega : 0<r*x))
    (by rintro ⟨i,hi⟩;exact h.offset_odd hz hm ht hp hq hr (i:=i) (by rw [hx,hi]))
  exact ⟨r,s,hr,hs,hu,⟨x,hx⟩,Nat.dvd_trans hd (by rw [hx];exact Nat.dvd_mul_left ..)⟩

end A211384Rounding
#print axioms A211384Rounding.FirstWeak.offset_odd
#print axioms A211384Rounding.FirstWeak.offset_distinct
