import A211384Track22FiniteGreedyOriginWideBundleSheet

/-!
# Minimum size of the multiplier product from each deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem OriginBundles.pressure (o : OriginBundles p z k K)
    (h : Peak p p z) (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (ha : 3375≤p) (hk : 5≤k) (hi : (k-1).choose 4+1≤ i) (hb : 24*(i*i)≤p)
    (hr : r∈K) (hd : 0<d)
    (hc : a (p*p*z/r)∣originBundleCost K (p*p*z) r*a (Nat.gcd (p*p*z/r) (p*z))*d) :
    a (p*z)*a (z-1)^(3*(i-(k-1).choose 4)-1)≤d^3 := by
  obtain ⟨hv,hl,he,he'⟩ := o.admissible _ hr
  have hz' := o.fraction ha (by omega : 0<z) hk
  have hu := h.origin_bundle_small ha hz' he hl he'
  have hg : a z^i*a (p*z)≤a (z-1)^i*a (p*p*z/r) := by
    rw [Nat.mul_div_assoc _ he]
    have h₁ := Nat.mul_div_cancel' he
    have h₂ : Peak p p (r*(z/r)) := by rwa [h₁]
    simpa only [h₁] using h₂.origin_bridge_even (by rwa [h₁]) hv (by omega : 0< i) hb hl
  have hp := h.pair.left.large
  have hx := positive (by omega : 0<z)
  have hp' := positive (by positivity : 0<p*z)
  have hy := positive (by omega : 0<z-1)
  have h₁ := o.cost ha (by omega : 0<z) hr
  have h₂ := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₂
  have h₃ : a (z-1)^2≤a z := by
    apply Nat.le_of_mul_le_mul_right _ hy
    rw [←Nat.pow_succ]
    have hv : 36≤a (z-1) := by have := step_base_size (by omega : 26≤z);omega
    exact le_trans h₂.le (le_trans (Nat.mul_le_mul_right _ hv) (le_of_eq (Nat.mul_comm ..)))
  have h₄ : a (z-1)^i*a (p*z)≤a (p*p*z/r) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=i) hy)
    rw [←Nat.mul_assoc,←Nat.mul_pow,←Nat.pow_two]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₃ _)) hg
  have h₅ := positive (Nat.gcd_pos_of_pos_right (p*p*z/r) (by positivity : 0<p*z))
  have h₆ := Nat.pow_le_pow_left (le_trans h₄ (Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos h₁.1 h₅) hd) hc)) 3
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at h₆
  have h₇ := le_trans h₆ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.pow_le_pow_left h₁.2 _) hu))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (n:=(k-1).choose 4) hy) (n:=3)) (Nat.mul_pos (Nat.pow_pos (n:=2) hp') hy))
  apply le_trans _ h₇
  rw [←Nat.pow_mul,←Nat.pow_mul]
  have h₈ : a (z-1)^((k-1).choose 4*3)*a (z-1)*a (z-1)^(3*(i-(k-1).choose 4)-1)=
      a (z-1)^(i*3) := by rw [←Nat.pow_succ,←Nat.pow_add];congr 1;omega
  rw [←h₈]
  exact le_of_eq (by ring)

end A211384Rounding
#print axioms A211384Rounding.OriginBundles.pressure
