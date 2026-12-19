import A211384Track22TriFourth

/-!
# One of three pair products has a predecessor divisible by three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem tri_residue (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hi : 3<p) (hj : p<q) (hk : q<r) : 3∣p*q-1 ∨ 3∣p*r-1 ∨ 3∣q*r-1 := by
  have h₁ : ¬3∣p := by intro hh;rcases hp.factors 3 hh with hh|hh <;> omega
  have h₂ : ¬3∣q := by intro hh;rcases hq.factors 3 hh with hh|hh <;> omega
  have h₃ : ¬3∣r := by intro hh;rcases hr.factors 3 hh with hh|hh <;> omega
  have he (u v : Nat) (hu : ¬3∣u) (hh : u%3=v%3) : 3∣u*v-1 := by
    have hw : u*v%3=1 := by
      rw [Nat.mul_mod,←hh]
      have : u%3=1 ∨ u%3=2 := by omega
      rcases this with ht|ht <;> rw [ht]
    omega
  by_cases hs : p%3=q%3
  · exact .inl (he _ _ h₁ hs)
  by_cases hs' : p%3=r%3
  · exact .inr (.inl (he _ _ h₁ hs'))
  exact .inr (.inr (he _ _ h₂ (by omega)))

theorem tri_large_gap (hp : 40≤p) (hq : 2*p<q)  :
    40*(q*r)≤(q*r-2*(p*r))*(p*q) := by
  have ht := Nat.mul_le_mul_right (q*r) hp
  have hi := Nat.mul_le_mul_right r (by omega : 2*p+1≤q)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hi
  apply Nat.le_trans ht
  apply Nat.le_trans _ (Nat.mul_le_mul_right (p*q) (by omega : r≤q*r-2*(p*r)))
  exact Nat.le_of_eq (by ac_rfl)

theorem tri_away (hr : 20≤r) (hq : IsPrime q) (hp : 1<p)
    (he : q*r=3*w+1) : w+4≤p*r ∨ p*r+4≤w := by
  have hn : q≠3*p := by
    intro hh
    have ht := (hq.factors p (by rw [hh];exact Nat.dvd_mul_left ..)).resolve_left (by omega)
    omega
  by_cases hl : q≤3*p
  · have hi := Nat.mul_le_mul_right r (by omega : q+1≤3*p)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hi
    omega
  have hi := Nat.mul_le_mul_right r (by omega : 3*p+1≤q)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hi
  omega

end A211384Rounding
#print axioms A211384Rounding.tri_residue
#print axioms A211384Rounding.tri_large_gap
#print axioms A211384Rounding.tri_away
