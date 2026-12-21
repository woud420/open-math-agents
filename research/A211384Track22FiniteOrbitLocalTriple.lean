import A211384Track22FiniteOrbitLocalTop

/-!
# Controlling block growth entirely from the triple of the earlier endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_local_fit_three (hp : 128≤p) (hq : 128≤q) (hz : w<z) (hw : 24*(z-w)≤w) :
    ∃ u v, 0<u ∧ 0<v ∧ ¬2∣u ∧
      p*z≤u*(3*w) ∧ q*z≤v*(3*w) ∧ 12*(u*(v*(3*w)))≤5*(p*q*z) := by
  have hw₀ := Nat.le_mul_of_pos_right 24 (show 0<z-w by omega)
  have hx : 0<3*w := by omega
  obtain ⟨u,hu,ho,ha,hb⟩ := offset_odd_ceil (Nat.mul_pos
    (show 0<p by omega) (show 0<z by omega)) hx
  obtain ⟨v,hv,hc,hd⟩ := ceil_mul hx (Nat.mul_pos (show 0<q by omega)
    (show 0<z by omega))
  refine ⟨u,v,hu,hv,ho,ha,hc,?_⟩
  have he := Nat.mul_le_mul_right w hp
  have hf := Nat.mul_le_mul_right w hq
  have h₃ := Nat.mul_le_mul_left p hw
  have h₄ := Nat.mul_le_mul_left q hw
  have h₅ : 24*(p*z)≤25*(p*w) := by
    have h := congrArg (fun t => p*t) (show w+(z-w)=z by omega)
    nlinarith only [h₃,h]
  have h₆ : 24*(q*z)≤25*(q*w) := by
    have h := congrArg (fun t => q*t) (show w+(z-w)=z by omega)
    nlinarith only [h₄,h]
  have hi : 10*(u*(3*w))≤11*(p*w) := by omega
  have hj : 10*(v*(3*w))≤11*(q*w) := by omega
  have hu' : 30*u≤11*p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<w)
    rw [show 30=10*3 by decide,show 10*3*u*w=10*(u*(3*w)) by ac_rfl,Nat.mul_assoc 11]
    exact hi
  have ht := Nat.mul_le_mul hu' hj
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 11,←Nat.mul_assoc p] at ht
  have := Nat.mul_le_mul_left (p*q) (show w≤z by omega)
  omega

theorem Peak.orbit_local_triple (h : Peak p q z) (hz : w<z) (hi : 3≤ i)
    (hp : 32*i^2≤p) (hq : 32*i^2≤q) (hw : 8*i*(z-w)≤w) :
    a z^(i+1)<a w^i*a (3*w) := by
  have h₀ := Nat.le_self_pow (by decide : (2:Nat)≠0) i
  have h₁ := Nat.mul_le_mul_left q hz.le
  have h₂ : 24*(i*w)≤p*q*z := by
    rw [←Nat.mul_assoc,Nat.mul_assoc p q]
    exact Nat.mul_le_mul (by omega) (le_trans (Nat.le_mul_of_pos_left _ (by omega)) h₁)
  have hv := Nat.pow_le_pow_left hi 2
  have hw' := Nat.le_mul_of_pos_right (8*i) (by omega : 0<z-w)
  obtain ⟨u,v,hu,hv,ho,ha,hb,hl⟩ := orbit_local_fit_three (by omega : 128≤p)
    (by omega : 128≤q) hz (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 24≤8*i)) hw)
  have h₃ := Nat.le_mul_of_pos_left w (by omega : 0< i)
  have h₄ := h.orbit_step (by omega : 1<3*w) hu hv (.inl ho)
    ha hb (by decide : 0<2) (by omega : 1< i*w) (by omega)
  rw [Nat.pow_succ]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (h.orbit_local_double (by omega) hp hq hz hw)) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left h₄ (Nat.pow_pos (positive (by omega)))

end A211384Rounding
#print axioms A211384Rounding.orbit_local_fit_three
#print axioms A211384Rounding.Peak.orbit_local_triple
