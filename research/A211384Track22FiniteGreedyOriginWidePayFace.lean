import A211384Track22FiniteGreedyOriginWidePayDepth

/-!
# A whole family of quotient increases at a common lower index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem Peak.origin_pay_gain
    (h : Peak p p z) (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hz' : p<z) (ha : 24*(i*i)≤p) (hi : 0< i)
    (hv : 1<r) (hl : 3*r≤p) (he : r∣z) :
    a (z-1)^i*a (p*z)<a (p*p*z/r) := by
  have hg : a z^i*a (p*z)≤a (z-1)^i*a (p*p*z/r) := by
    rw [Nat.mul_div_assoc _ he]
    have h₁ := Nat.mul_div_cancel' he
    have h₂ : Peak p p (r*(z/r)) := by rwa [h₁]
    simpa only [h₁] using h₂.origin_bridge_even (by rwa [h₁]) hv hi ha hl
  have hp := h.pair.left.large
  have hy := positive (by omega : 0<z-1)
  have h₁ := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₁
  have h₂ : a (z-1)^2<a z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
    rw [←Nat.pow_succ]
    have hv : 36≤a (z-1) := by have := step_base_size (by omega : 26≤z);omega
    exact lt_of_lt_of_le h₁ (le_trans (Nat.mul_le_mul_right _ hv) (le_of_eq (Nat.mul_comm ..)))
  apply Nat.lt_of_mul_lt_mul_left (a:=a (z-1)^i)
  rw [←Nat.mul_assoc,←Nat.mul_pow,←Nat.pow_two]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h₂ hi.ne')
    (positive (by positivity))) hg


structure OriginFace (n x c : Nat) (K : Finset Nat) : Prop where
  large : 1<x
  prime : ∀ r∈K,1<r
  coprime : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s
  total : (∏ r∈K,r)*x∣n
  gain : ∀ r∈K,c<Q r x

theorem Peak.origin_pay_face (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hz' : p<z) (ha : 24*(i*i)≤p) (hi : 0< i)
    (hr : ∀ r∈K,1<r ∧ 3*d≤p*r ∧ r<d)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hd : (∏ r∈K,r)∣d) (hl : p≤d) (hv : d∣z) :
    OriginFace (p*p*z) (p*p*(z/d)) (a (z-1)^i) K := by
  have hp := h.pair.left.large
  have hx := Nat.div_pos (Nat.le_of_dvd (show 0<z by omega) hv) (show 0<d by omega)
  have h₁ : 1<p*p*(z/d) := lt_of_lt_of_le hp (le_trans (Nat.le_mul_of_pos_left _ (by omega))
    (Nat.le_mul_of_pos_right _ hx))
  refine ⟨h₁,fun _ h=>(hr _ h).1,he,?_,?_⟩
  · rw [Nat.mul_left_comm]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (Nat.mul_dvd_mul_right hd _) (dvd_of_eq (Nat.mul_div_cancel' hv)))
  intro r h'
  obtain ⟨hr',h₂,h₃⟩ := hr _ h'
  have h₄ := Nat.dvd_trans (Finset.dvd_prod_of_mem (fun r=>r) h') hd
  have h₅ : 1<d/r := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    rw [Nat.mul_one,Nat.mul_div_cancel' h₄]
    exact h₃
  have h₆ : 3*(d/r)≤p := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<r by omega)
    rw [Nat.mul_assoc,Nat.div_mul_cancel h₄]
    exact h₂
  have h₇ : d/r∣z := Nat.dvd_trans (Nat.div_dvd_of_dvd h₄) hv
  have h₈ := h.origin_pay_gain hz hs hf hh hz' ha hi h₅ h₆ h₇
  have h₉ : z/(d/r)=r*(z/d) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<d/r by omega)
    rw [Nat.mul_div_cancel' h₇,←Nat.mul_assoc,Nat.div_mul_cancel h₄,Nat.mul_div_cancel' hv]
  rw [Nat.mul_div_assoc _ h₇,h₉,Nat.mul_left_comm (p*p) r] at h₈
  apply Nat.lt_of_mul_lt_mul_right (a:=a (p*p*(z/d)))
  rw [quot]
  apply lt_of_le_of_lt _ h₈
  apply Nat.mul_le_mul_left
  apply term_mono
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_right _ hl) (Nat.mul_div_cancel' hv).le)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_pay_gain
#print axioms A211384Rounding.Peak.origin_pay_face
