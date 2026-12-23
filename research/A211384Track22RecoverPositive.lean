import A211384Track22RecoverSquare

/-!
# The only vanishing numerator and the resulting quadratic lower bound
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem square_or_large (hu : v < u) (hd : 0 < d) (hc : c = b*v+d)
    (hh : c ∣ (t+1)*(b*u)*(b*u+1)+3*(b*u)+4) :
    (d=1 ∧ u=2*v ∧ t=0) ∨ c ≤ (t+1)*(d*u)^2 := by
  let j := d*u
  have hj : v < j := hu.trans_le (Nat.le_mul_of_pos_left u hd)
  have he := square_residue hu hd hc hh
  let e := max j (2*v)-min j (2*v)
  have ht : e ≤ j := by unfold e;omega
  by_cases hz : e^2+t*j*(j-v)=0
  · have hg : e=0 := by
      by_contra! hs
      have := Nat.pow_pos (n:=2) (Nat.pos_of_ne_zero hs)
      omega
    have hf : d*u=2*v := by change j = 2*v;unfold e at hg;omega
    have hu' : d=1 := by
      by_contra! h₂
      have := Nat.mul_le_mul_right u (by omega : 2 ≤ d)
      omega
    have hv : t = 0 := by
      by_contra! ht'
      have := Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero ht') (by omega : 0 < j))
        (by omega : 0 < j-v)
      omega
    rw [hu',Nat.one_mul] at hf
    exact .inl ⟨hu',hf,hv⟩
  right
  have hs := Nat.le_of_dvd (show 0 < e^2+t*j*(j-v) by omega) he
  have h₁ := Nat.pow_le_pow_left ht 2
  have h₂ := Nat.mul_le_mul_left (t*j) (Nat.sub_le j v)
  exact hs.trans ((Nat.add_le_add h₁ h₂).trans (by unfold j;exact le_of_eq (by ring)))

theorem square_small (hu : v < u) (hd : 0 < d) (hc : c = b*v+d)
    (hh : c ∣ (t+1)*(b*u)*(b*u+1)+3*(b*u)+4) (hs : (t+1)*(d*u)^2 < c) :
    d=1 ∧ u=2*v ∧ t=0 ∧ (t+1)*(b*u)*(b*u+1)+3*(b*u)+4=4*c^2 := by
  obtain ⟨h₀,h₁,h₂⟩ := (square_or_large hu hd hc hh).resolve_right hs.not_ge
  refine ⟨h₀,h₁,h₂,?_⟩
  rw [hc,h₀,h₁,h₂]
  ring

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.square_or_large
#print axioms A211384Rounding.LastFall.square_small
