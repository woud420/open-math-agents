import A211384Track22FiniteOrbitForkRound

/-!
# A two-source upper bound at every eligible earlier index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_fork_compare (h : Peak p q z) (hz : 27≤z)
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q)
    (hx : y=r*x) (hj : y=s*w) (hr : 1<r) (hs : r<s)
    (ha : z<q*w) (hb : 2*(q*y/(z-1))<r*s) :
    a z^i*(a (q*x)*a (q*w))≤a (z-1)^(i+1)*a (q*y) := by
  have hh := Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right 300 hi)
  have hy := Nat.pos_of_mul_pos_left (show 0<d*y by omega)
  obtain ⟨h₀,_,h₂⟩ := orbit_fork_room hz hd he (le_trans hh hg)
  have h₃ := orbit_fork_inside hz hj ha
  have h₄ : 3≤r := by
    by_contra! ht
    rw [show r=2 by omega] at hb
    omega
  obtain ⟨u,v,hu,hv,ho,h₅,h₆,h₇⟩ := orbit_fork_round h₀ h₄ hs h₃ hb.le
  have h₈ : 5*(u*(v*(z-1)))≤4*(q*y) := by
    rw [←Nat.mul_assoc u v,←Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ h₇)
      (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ h₂)
  have h₉ : u*(v*(z-1))<p*q*z := by
    rw [Nat.mul_assoc p q]
    refine lt_of_le_of_lt (show u*(v*(z-1))≤q*y by omega) ?_
    have h₁₀ := Nat.le_mul_of_pos_left y hd
    exact lt_of_le_of_lt (Nat.mul_le_mul_left q (by omega : y≤z))
      (lt_index h.pair.left.large (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.right.large) (by omega)))
  have h₁₀ := h.before.origin_short_product hu hv (by omega : 1<z-1) (.inl ho) h₉
    (orbit_fork_roof hz hy hx h₅) (orbit_fork_roof hz hy hj h₆) le_rfl le_rfl
  apply le_trans (Nat.mul_le_mul_left _ h₁₀)
  rw [←Nat.mul_assoc,Nat.pow_succ,Nat.mul_right_comm (a (z-1)^i)]
  exact Nat.mul_le_mul_right _ (h.orbit_fork_run hi hp hq hw hd hg he h₈)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_fork_compare
