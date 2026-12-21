import A211384Track22FiniteOrbitRoundPower

/-!
# A large doubling quotient and a cap in terms of the triple predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_round_fit_three (hp : 128≤p) (hq : 128≤q) (hw : 24≤w) :
    ∃ u v, 0<u ∧ 0<v ∧ ¬2∣u ∧
      p*(w+1)≤u*(3*w) ∧ q*(w+1)≤v*(3*w) ∧ 12*(u*(v*(3*w)))≤5*(p*q*(w+1)) := by
  have hx : 0<3*w := by omega
  obtain ⟨u,hu,ho,ha,hb⟩ := offset_odd_ceil (Nat.mul_pos
    (show 0<p by omega) (show 0<w+1 by omega)) hx
  obtain ⟨v,hv,hc,hd⟩ := ceil_mul hx (Nat.mul_pos (show 0<q by omega)
    (show 0<w+1 by omega))
  refine ⟨u,v,hu,hv,ho,ha,hc,?_⟩
  have he := Nat.mul_le_mul_right w hp
  have hf := Nat.mul_le_mul_right w hq
  have h₃ := Nat.mul_le_mul_left p hw
  have h₄ := Nat.mul_le_mul_left q hw
  rw [Nat.mul_succ] at hb hd
  have hi : 10*(u*(3*w))≤11*(p*w) := by omega
  have hj : 10*(v*(3*w))≤11*(q*w) := by omega
  have hu' : 30*u≤11*p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<w)
    rw [show 30=10*3 by decide,show 10*3*u*w=10*(u*(3*w)) by ac_rfl,Nat.mul_assoc 11]
    exact hi
  have ht := Nat.mul_le_mul hu' hj
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 11,←Nat.mul_assoc p] at ht
  have := Nat.mul_le_mul_left (p*q) (show w≤w+1 by omega)
  omega

theorem Peak.orbit_round_top (h : Peak p q (w+1)) (hi : 2≤ i)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hw : 8*i≤w) (hw' : 24≤w) :
    a (w+1)^(i+1)<a w^i*a (3*w) := by
  have h₀ := Nat.le_self_pow (by decide : (2:Nat)≠0) i
  have h₁ := Nat.mul_le_mul_left q (show w≤w+1 by omega)
  have h₂ : 24*(i*w)≤p*q*(w+1) := by
    rw [←Nat.mul_assoc, Nat.mul_assoc p q]
    exact Nat.mul_le_mul (by omega) (le_trans (Nat.le_mul_of_pos_left _ (by omega)) h₁)
  obtain ⟨u,v,hu,hv,ho,ha,hb,hl⟩ := orbit_round_fit_three (by have := Nat.pow_le_pow_left hi 2;omega : 128≤p) (by have := Nat.pow_le_pow_left hi 2;omega : 128≤q) hw'
  have h₃ := Nat.le_mul_of_pos_left w (by omega : 0< i)
  have h₄ := h.orbit_step (by omega : 1<3*w) hu hv (.inl ho)
    ha hb (by decide : 0<2)
    (by omega : 1< i*w) (by omega)
  rw [Nat.pow_succ]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (h.orbit_round_double (by omega) hp hq hw)) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left h₄ (Nat.pow_pos (positive (by omega)))

end A211384Rounding
#print axioms A211384Rounding.orbit_round_fit_three
#print axioms A211384Rounding.Peak.orbit_round_top
