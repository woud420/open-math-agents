import A211384Track22FiniteGreedyOriginWideTallAt

/-!
# A prime surviving on at least a sixth of the grouped rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat} {C : Nat→Nat}

theorem OriginBundles.sixth (o : OriginBundles p z k K)
    (h : Peak p p z) (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hc : ∀ r∈K,0<C r ∧ C r^3≤a (z-1)^(3*i)*a (p*z)^2)
    (hv : 3375≤p) (hi : 0< i) (ha : 24*(i*i)≤p) (hk : 0<m) (hl : 6*m≤k) :
    ∃ t,Nat.Prime t ∧ m<(originHeightAt (p*p*z) K C t).card := by
  by_contra! hn
  have hp := h.pair.left.large
  have hx := positive (by omega : 0<z)
  have hp' := positive (by positivity : 0<p*z)
  have hy := positive (by omega : 0<z-1)
  have h₁ := origin_height_at_divides (fun _ hr=>o.tall_row (by omega) (by omega) hr) (fun r hr=>(hc _ hr).1) hn
  have h₂ := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (modulus_pos _))
    (Finset.prod_pos (fun r hr=>(hc r hr).1))) h₁) 3
  rw [Nat.mul_pow,←Finset.prod_pow _ _ C,←Nat.pow_mul,Nat.mul_comm m] at h₂
  have h₃ := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₃
  have h₄ : a (z-1)^2≤a z := by
    apply Nat.le_of_mul_le_mul_right _ hy
    rw [←Nat.pow_succ]
    have hv : 36≤a (z-1) := by have := step_base_size (by omega : 26≤z);omega
    exact le_trans h₃.le (le_trans (Nat.mul_le_mul_right _ hv) (le_of_eq (Nat.mul_comm ..)))
  have h₅ : ∀ r∈K,a (p*z)*C r^3≤a (p*p*z/r)^3 := by
    intro r hr
    have hz' := o.fraction hv (by omega : 0<z) (by omega)
    obtain ⟨hv',hl',he,he'⟩ := o.admissible _ hr
    have hg : a z^i*a (p*z)≤a (z-1)^i*a (p*p*z/r) := by
      rw [Nat.mul_div_assoc _ he]
      have h₁ := Nat.mul_div_cancel' he
      have h₂ : Peak p p (r*(z/r)) := by rwa [h₁]
      simpa only [h₁] using h₂.origin_bridge_even (by rwa [h₁]) hv' hi ha hl'
    have h₆ : a (z-1)^i*a (p*z)≤a (p*p*z/r) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=i) hy)
      rw [←Nat.mul_assoc,←Nat.mul_pow,←Nat.pow_two]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₄ _)) hg
    exact le_trans (Nat.mul_le_mul_left _ (hc _ hr).2) (le_trans (le_of_eq (by
      rw [Nat.mul_comm 3 i,Nat.pow_mul];ring)) (Nat.pow_le_pow_left h₆ 3))
  have h₆ := Finset.prod_le_prod' h₅
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow _ _ (fun r=>a (p*p*z/r)),o.size] at h₆
  have h₇ := Nat.le_of_mul_le_mul_right (le_trans h₆ h₂)
    (Finset.prod_pos (fun r hr=>Nat.pow_pos (hc _ hr).1))
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_left (lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ hx) h.origin_short_loss) (by omega : 3*m≠0))
    (le_trans (le_of_eq (Nat.pow_mul _ _ _).symm) (le_trans
      (Nat.pow_le_pow_right hp' (by omega)) (le_trans h₇ (Nat.pow_le_pow_left (Nat.le_of_dvd
        (positive (by positivity)) (modulus_dvd (by
          have := Nat.le_mul_of_pos_left z (show 0<p*p by positivity);omega))) _))))

end A211384Rounding
#print axioms A211384Rounding.OriginBundles.sixth
