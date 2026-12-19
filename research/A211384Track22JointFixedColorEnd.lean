import A211384Track22FourBoundOneInterFinal

/-!
# An unconditional sixfold gap at the terminal deletion in the second residue class
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s A : Nat}

theorem SingleBaseTwo.junction_inner (f : SingleBaseTwo n b p A t)
    (hd : A=u*d) (hu : IsPrime u) (hl : p<u) (hh : u≤6*p)
    (ht : 100*p*t*t≤d) (hj : Factor (p*A) j) (hs : Factor (p*A) s)
    (h₀ : p<j) (h₁ : j<s) (h₂ : j≠u) (h₃ : j%3=2) : False := by
  have hp := f.lo
  have hv := f.large
  have high := Nat.le_mul_of_pos_right (100*p*t) (by omega : 0<t)
  have hd' := Nat.le_mul_of_pos_left t (by omega : 0<100*p)
  have hj' : Factor A j := ⟨hj.prime,factor_of_other hj rfl f.prime (by omega)⟩
  obtain ⟨k,hk⟩ := factor_of_other hj' hd hu h₂
  have hk' : t≤k := by
    apply Nat.le_of_not_gt
    intro he
    by_cases h : s=u
    · have hx := Nat.mul_le_mul (by omega : j≤6*p) (by omega : k≤t)
      rw [Nat.mul_assoc] at hx
      rw [Nat.mul_assoc 100 p t] at high ht
      have := Nat.mul_pos (by omega : 0<p) (by omega : 0<t)
      omega
    have hs' : Factor A s := ⟨hs.prime,factor_of_other hs rfl f.prime (by omega)⟩
    have hs'' : Factor d s := ⟨hs.prime,factor_of_other hs' hd hu h⟩
    have := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<j*k))
      (factor_of_other hs'' hk hj.prime (by omega))
    have hx := Nat.mul_lt_mul_of_lt_of_lt (by omega : j<t) (by omega : k<t)
    have hy := Nat.le_mul_of_pos_left (t*t) (by omega : 0<100*p)
    rw [←Nat.mul_assoc] at hy
    omega
  have h₄ (z) (hz : z∣d) (hz' : t≤z) : (u*z)%3=2 := by
    have hz₁ := Nat.dvd_trans hz (by rw [hd];exact Nat.dvd_mul_left .. : d∣A)
    have hz₂ := Nat.mul_dvd_mul_left u hz
    rw [←hd] at hz₂
    have hz₃ := Nat.le_of_dvd f.pos hz₂
    have hz₄ := lt_index f.prime.large f.pos
    have hz₅ := Nat.le_mul_of_pos_left z (by omega : 0<p)
    rw [Nat.mul_comm]
    exact f.trial.multiple (k:=z) (p:=p) (q:=u)
      (by rw [Nat.mul_comm];exact Nat.mul_dvd_mul_left p hz₁)
      (by rw [Nat.mul_comm];exact Nat.dvd_mul_left_of_dvd hz₂ p)
      (by rw [Nat.mul_comm z u];omega) (by rw [Nat.mul_comm z p];omega) (by omega) hl hh
  have h₅ := h₄ d (Nat.dvd_refl _) (by omega)
  have h₆ := h₄ k (by rw [hk];exact Nat.dvd_mul_left ..) hk'
  rw [hk,Nat.mul_left_comm,Nat.mul_mod,h₃,h₆] at h₅
  omega

theorem SingleBaseTwo.junction_end (f : SingleBaseTwo n b p A t) (hc : InterColor (p*A))
    (hd : Removed p A d) (ht : 100*p*t*t≤d) : 6*(p*d)<A := by
  apply Nat.lt_of_not_ge
  intro hh
  have hv := Nat.pos_of_dvd_of_pos hd.dvd f.pos
  obtain ⟨u,hu,hn,he⟩ := hd
  have hl := f.first u ⟨hu,Nat.dvd_mul_left_of_dvd ⟨d,he⟩ p⟩
  have hu' := Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc];omega : u*d≤6*p*d) hv
  obtain ⟨i,j,r,s,hi,hj,hr,hs,hij,hjr,hrs,he₁,he₂⟩ := hc
  have := f.first i hi
  by_cases hj' : j=u
  · exact f.junction_inner he hu (by omega) hu' ht hr hs (by omega) hrs (by omega) he₂
  exact f.junction_inner he hu (by omega) hu' ht hj hs (by omega) (by omega) hj' he₁

end A211384Rounding
#print axioms A211384Rounding.SingleBaseTwo.junction_end
