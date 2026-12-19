import A211384Track22JointFixedRange

/-!
# Spacing needed for the two short gaps before a wide one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem RangeTrial.adjacent (f : RangeTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (ht : FixedEntry p x w t)
    (he : d<y) (hf : y<z) (hg : z<t)
    (h₁ : (p*y)%3=2) (h₂ : 2*t≤p*z) (h₂' : p*z≤6*t) : False := by
  have h₃ := f.mixed hz ht hg h₂ h₂'
  obtain ⟨r,hr,_,ha⟩ := hd.1
  obtain ⟨s,hs,_,hb⟩ := hy.1
  obtain ⟨u,hu,_,hc⟩ := hz.1
  obtain ⟨v,hv,_,hd'⟩ := ht.1
  have h₄ := fixed_cmp f.pos ha hb he
  have h₅ := fixed_cmp f.pos hb hc hf
  have h₆ := fixed_cmp f.pos hc hd' hg
  have hr' : Factor x r := ⟨hr,_,ha⟩
  have hs' : Factor x s := ⟨hs,_,hb⟩
  have h₇ := f.first r ⟨hr,Nat.dvd_mul_left_of_dvd hr'.dvd p⟩
  have h₈ := f.lo
  have h₉ := f.hi
  have h₀ : 0<s := by have := hs.large;omega
  have ha' : s%3=2 := by
    have := f.one
    rw [hb,Nat.mul_left_comm,Nat.mul_mod,h₁] at this
    omega
  obtain ⟨m,hm⟩ := factor_of_other hs' hc hu (by omega)
  obtain ⟨k,hk⟩ := factor_of_other hs' hd' hv (by omega)
  have hi : r∣m := (hr'.coprime hs' (by omega)).dvd_of_dvd_mul_left
    (by rw [←hm];exact factor_of_other hr' hc hu (by omega))
  have hj : r∣k := (hr'.coprime hs' (by omega)).dvd_of_dvd_mul_left
    (by rw [←hk];exact factor_of_other hr' hd' hv (by omega))
  have ht' := (ht.room f.large).1
  have hm' : 2*w≤k := by
    have ht'' := ht.2
    have := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0<s*k)) hj
    apply Nat.le_of_not_gt
    intro h₁₀
    have := Nat.mul_lt_mul_of_lt_of_lt (by omega : s<2*w) h₁₀
    have := Nat.mul_le_mul_right w (by omega : 2*w*2≤100*w)
    rw [Nat.mul_assoc (2*w)] at this
    omega
  have h₁₁ : k∣p*x := Nat.dvd_mul_left_of_dvd
    (Nat.dvd_trans (by rw [hk];exact Nat.dvd_mul_left .. : k∣t) ht.1.dvd) p
  have h₁₂ : p*m∣p*x := Nat.mul_dvd_mul_left p
    (Nat.dvd_trans (by rw [hm];exact Nat.dvd_mul_left .. : m∣z) hz.1.dvd)
  have h₁₃ : p*m<p*x := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt
    (by rw [hm];exact Nat.le_mul_of_pos_left _ h₀ : m≤z) (hz.1.lt f.pos)) (by omega)
  have h₁₄ : k<p*m := Nat.lt_of_mul_lt_mul_left (by
    rw [Nat.mul_left_comm s,←hm,←hk];omega : s*k<s*(p*m))
  have h₁₅ : p*m≤6*k := Nat.le_of_mul_le_mul_left (by
    rw [Nat.mul_left_comm s,Nat.mul_left_comm s,←hm,←hk]
    have := Nat.mul_le_mul_right z h₉
    omega : s*(p*m)≤s*(6*k)) h₀
  have h₁₆ := f.block_pair h₁₁ h₁₂ h₁₃ hm' (by omega)
    hj (Nat.dvd_mul_left_of_dvd hi _) h₁₄ h₁₅
  rw [hm,Nat.mul_left_comm,Nat.mul_mod,ha',h₁₆] at h₃
  omega

theorem RangeTrial.farther (f : RangeTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (ht : FixedEntry p x w t)
    (he : d<y) (hf : y<z) (hg : z<t)
    (h₁ : 2*z≤p*y) (h₂ : 2*t≤p*z) (h₂' : p*z≤6*t) : 6*z<p*y := by
  exact Nat.lt_of_not_ge (fun h=>f.adjacent hd hy hz ht he hf hg (f.mixed hy hz hf h₁ h) h₂ h₂')

theorem RangeTrial.bridge (f : RangeTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (ht : FixedEntry p x w t ∨ t=x)
    (he : d<y) (hf : z<y) (hg : y<t) (hi : d<z)
    (h₁ : (p*y)%3=2) (h₂ : p*z<t) (h₃ : t≤6*(p*z)) : False := by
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
    have := fixed_cmp f.pos hc hb hf
    have := fixed_cmp f.pos ha hc hi
    have h₇ := f.first r ⟨hr,Nat.dvd_mul_left_of_dvd (by rw [ha];exact Nat.dvd_mul_right .. : r∣x) p⟩
    have h₈ : r∣t := by
      rcases ht with ⟨⟨v,hv,_,hd'⟩,_⟩|rfl
      · have := fixed_cmp f.pos hb hd' hg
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
  have h₅ := fixed_cmp f.pos hc hb hf
  have := fixed_cmp f.pos ha hc hi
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
    · have := fixed_cmp f.pos hb hd' hg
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
theorem RangeTrial.inner (f : RangeTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (ht : FixedEntry p x w t)
    (he : d<y) (hf : y<z) (hg : z<t)
    (h₁ : 2*z≤p*y) (h₂ : 2*t≤p*z) : 6*t<p*z := by
  apply Nat.lt_of_not_ge
  intro h₃
  have h₄ := f.farther hd hy hz ht he hf hg h₁ h₂ h₃
  have h₅ := (f.class_two hy hz hf).1
  have h₆ := (f.class_two hz ht hg).1
  have h₇ := Nat.mul_le_mul_right y f.hi
  have h₈ := Nat.mul_le_mul_right z f.hi
  have h₉ := f.class_two hy ht (by omega)
  exact f.bridge hd hz hy (.inl ht) (by omega) hf (by omega) he
    (f.mixed hz ht hg h₂ h₃) (by omega) (by omega)


theorem RangeTrial.outer (f : RangeTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y)
    (hz : FixedEntry p x w z) (ht : FixedEntry p x w t)
    (hu : FixedEntry p x w u) (he : d<y) (hf : y<z) (hg : z<t)
    (hr : t<u) (h₁ : 2*z≤p*y) (h₂ : 2*t≤p*z) : 2*(p*t)+100≤u := by
  have h₃ := f.inner hd hy hz ht he hf hg h₁ h₂
  have h₄ := (f.class_two hz ht hg).1
  have h₅ := (f.class_two ht hu hr).1
  have h₆ := Nat.mul_le_mul_right z f.hi
  have h₇ := Nat.mul_le_mul_right t f.hi
  have h₈ := f.class_two hz hu (by omega)
  have h₉ := Nat.mul_le_mul_right z f.lo
  rcases (f.class_two ht hu hr).2 with h|h
  · exact h
  have := f.inner hy hz ht hu hf hg hr h₂ h
  omega

end A211384Rounding
#print axioms A211384Rounding.RangeTrial.inner
#print axioms A211384Rounding.RangeTrial.outer
