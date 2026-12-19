import A211384Track22JointFixedAdjacent

/-!
# A short pair leaves a sixfold gap after its upper endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FixedTrial.follow (f : FixedTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (ht : FixedEntry p x w t ∨ t=x)
    (he : d<y) (hf : y<z) (hg : z<t) :
    2*(p*y)+100≤z ∨ 6*(p*z)≤t := by
  obtain ⟨_,hw|⟨_,h₁⟩⟩ := f.class_two hy hz hf
  · exact .inl hw
  refine .inr (Nat.le_of_not_gt ?_)
  intro h₃
  have h₂ : p*z<t := by
    rcases ht with h|rfl
    · have hh := (f.adjacent hd hy hz h he hf hg).resolve_left (by omega)
      omega
    have := f.top hz
    omega
  have ht' : t∣x := by
    rcases ht with h|rfl
    · exact h.1.dvd
    exact Nat.dvd_refl _
  have ha₄ := f.lo
  have hh := Nat.le_of_dvd f.pos ht'
  have hh' := lt_index f.prime.large f.pos
  have h₅ := Nat.le_mul_of_pos_left z (by omega : 0<p)
  have hh₁ : t%3=2 := by
    obtain ⟨r,hr,_,ha⟩ := hd.1
    obtain ⟨s,hs,_,hb⟩ := hy.1
    obtain ⟨u,hu,_,hc⟩ := hz.1
    have := fixed_cmp f.pos ha hb he
    have := fixed_cmp f.pos hb hc hf
    have h₇ := f.first r ⟨hr,Nat.dvd_mul_left_of_dvd (by rw [ha];exact Nat.dvd_mul_right .. : r∣x) p⟩
    have h₈ : r∣t := by
      rcases ht with ⟨⟨v,hv,_,hd'⟩,_⟩|rfl
      · have := fixed_cmp f.pos hc hd' hg
        exact factor_of_other ⟨hr,_,ha⟩ hd' hv (by omega)
      exact ⟨d,ha⟩
    have := (hz.room f.large).2
    exact f.block_pair (Nat.mul_dvd_mul_left p hz.1.dvd) (Nat.dvd_mul_left_of_dvd ht' p)
      (by omega) (by omega) (by omega) (Nat.dvd_mul_left_of_dvd
        (factor_of_other ⟨hr,_,ha⟩ hc hu (by omega)) _) h₈ h₂ (by omega)
  obtain ⟨r,hr,_,ha⟩ := hd.1
  obtain ⟨s,hs,_,hb⟩ := hy.1
  obtain ⟨u,hu,_,hc⟩ := hz.1
  have h₄ := fixed_cmp f.pos ha hb he
  have h₅ := fixed_cmp f.pos hb hc hf
  have hr' : Factor x r := ⟨hr,_,ha⟩
  have hs' : Factor x s := ⟨hs,_,hb⟩
  have h₇ := f.first r ⟨hr,Nat.dvd_mul_left_of_dvd hr'.dvd p⟩
  have h₀ : 0<s := by have := hs.large;omega
  have ha' : s%3=2 := by
    have := f.one
    rw [hb,Nat.mul_left_comm,Nat.mul_mod,h₁] at this
    omega
  obtain ⟨m,hm⟩ := factor_of_other hs' hc hu (by omega)
  have ht₁ : s∣t ∧ r∣t := by
    rcases ht with ⟨⟨v,hv,_,hd'⟩,_⟩|rfl
    · have := fixed_cmp f.pos hc hd' hg
      exact ⟨factor_of_other hs' hd' hv (by omega),factor_of_other hr' hd' hv (by omega)⟩
    exact ⟨hs'.dvd,hr'.dvd⟩
  obtain ⟨k,hk⟩ := ht₁.1
  have hi : r∣m := (hr'.coprime hs' (by omega)).dvd_of_dvd_mul_left
    (by rw [←hm];exact factor_of_other hr' hc hu (by omega))
  have hj : r∣k := (hr'.coprime hs' (by omega)).dvd_of_dvd_mul_left
    (by rw [←hk];exact ht₁.2)
  have h₁₁ : k∣p*x := Nat.dvd_mul_left_of_dvd
    (Nat.dvd_trans (by rw [hk];exact Nat.dvd_mul_left .. : k∣t) ht') p
  have h₁₂ : p*m∣p*x := Nat.mul_dvd_mul_left p
    (Nat.dvd_trans (by rw [hm];exact Nat.dvd_mul_left .. : m∣z) hz.1.dvd)
  have h₁₄ : p*m<k := Nat.lt_of_mul_lt_mul_left (by
    rw [Nat.mul_left_comm s,←hm,←hk];omega : s*(p*m)<s*k)
  have h₁₅ : k≤6*(p*m) := Nat.le_of_mul_le_mul_left (by
    rw [Nat.mul_left_comm s,Nat.mul_left_comm s,←hm,←hk]
    omega : s*k≤s*(6*(p*m))) h₀
  have h₁₇ : 2*w≤m := by
    have ht'' := hz.2
    have := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<s*m)) hi
    apply Nat.le_of_not_gt
    intro h₁₀
    have := Nat.mul_lt_mul_of_lt_of_lt (by omega : s<2*w) h₁₀
    have := Nat.mul_le_mul_right w (by omega : 2*w*2≤100*w)
    rw [Nat.mul_assoc (2*w)] at this
    omega
  have := Nat.le_mul_of_pos_left m (by omega : 0<p)
  have := Nat.le_mul_of_pos_left k h₀
  have h₁₆ := f.block_pair h₁₂ h₁₁ (by omega) (by omega) (by omega)
    (Nat.dvd_mul_left_of_dvd hi _) hj h₁₄ h₁₅
  rw [hk,Nat.mul_mod,ha',h₁₆] at hh₁
  omega

end A211384Rounding
#print axioms A211384Rounding.FixedTrial.follow
