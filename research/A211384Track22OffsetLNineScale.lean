import A211384Track22OffsetLNineGap

/-!
# Any smaller removed prime gives residue one after scaling a short pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem NineTrial.scale (f : NineTrial n b p x w)
    (hs : IsPrime s) (hr : IsPrime r) (hle : s < r)
    (hy : FixedEntry p x w y) (hz : FixedEntry p x w z)
    (hs₁ : s∣y) (hs₂ : s∣z) (hr₁ : r∣y) (hr₂ : r∣z)
    (hl : y<z) (hu : z≤6*y ∨ (2*z+100≤p*y ∧ p*y≤6*z)) : s%3=1 := by
  have hs' : Factor x s := ⟨hs,Nat.dvd_trans hs₁ hy.1.dvd⟩
  have hr' : Factor x r := ⟨hr,Nat.dvd_trans hr₁ hy.1.dvd⟩
  have hr₀ := f.first r ⟨hr,Nat.dvd_mul_left_of_dvd hr'.dvd p⟩
  have hw := f.large
  have hp := f.lo
  have hq := f.hi
  have hs₀ := hs.large
  have h₀ := hy.2
  obtain ⟨m,hm⟩ := hs₁
  obtain ⟨k,hk⟩ := hs₂
  have hi : r∣m := (hr'.coprime hs' (by omega)).dvd_of_dvd_mul_left
    (by rw [←hm];exact hr₁)
  have hj : r∣k := (hr'.coprime hs' (by omega)).dvd_of_dvd_mul_left
    (by rw [←hk];exact hr₂)
  have hh : m<k := Nat.lt_of_mul_lt_mul_left (by omega : s*m < s*k)
  have hw' : 2*w≤m := by
    have := (hy.room f.large).1
    have := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0 < s*m)) hi
    apply Nat.le_of_not_gt
    intro h₁₀
    have := Nat.mul_lt_mul_of_lt_of_lt (by omega : s < 2*w) h₁₀
    have := Nat.mul_le_mul_right w (by omega : 2*w*2≤100*w)
    rw [Nat.mul_assoc (2*w)] at this
    omega
  have h₁ : m∣x := Nat.dvd_trans (by rw [hm];exact Nat.dvd_mul_left .. : m∣y) hy.1.dvd
  have h₂ : k∣x := Nat.dvd_trans (by rw [hk];exact Nat.dvd_mul_left .. : k∣z) hz.1.dvd
  have h₃ := f.split hy hz hl
  rcases h₃.2.2.1 with he|⟨he,hz'⟩
  · have hu' := Nat.mul_le_mul_right y hq
    have hs₁' : k<p*m := Nat.lt_of_mul_lt_mul_left (by
      rw [Nat.mul_left_comm s,←hm,←hk];omega : s*k < s*(p*m))
    have hs₂' : p*m≤6*k := Nat.le_of_mul_le_mul_left (by
      rw [Nat.mul_left_comm s,Nat.mul_left_comm s,←hm,←hk]
      omega : s*(p*m) ≤ s*(6*k)) (by omega)
    have ht := f.block_pair (Nat.dvd_mul_left_of_dvd h₂ p) (Nat.mul_dvd_mul_left p h₁)
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt (by
        rw [hm];exact Nat.le_mul_of_pos_left _ (by omega)) (hy.1.lt f.pos)) (by omega))
      (by omega) (by omega) hj (Nat.dvd_mul_left_of_dvd hi _) hs₁' hs₂'
    rw [Nat.mul_mod,f.res,Nat.one_mul,Nat.mod_mod] at ht
    have hv := h₃.2.2.2 (by omega) (by omega)
    rw [hm,Nat.mul_mod,ht] at hv
    omega
  have he' : k≤6*m := Nat.le_of_mul_le_mul_left (by
    rw [Nat.mul_left_comm s,←hm,←hk];omega : s*k ≤ s*(6*m)) (by omega)
  have := hz.1.lt f.pos
  have := Nat.le_mul_of_pos_left x (by omega : 0<p)
  have := Nat.le_mul_of_pos_left k (by omega : 0 < s)
  have ht := f.block_pair (Nat.dvd_mul_left_of_dvd h₁ p) (Nat.dvd_mul_left_of_dvd h₂ p)
    (by omega) hw' (by omega) hi hj hh he'
  rw [hk,Nat.mul_mod,ht] at hz'
  omega

theorem NineTrial.outer_scale (f : NineTrial n b p x w)
    (hs : IsPrime s) (hr : IsPrime r) (hle : s < r)
    (hy : FixedEntry p x w y) (hz : FixedEntry p x w z)
    (hs₁ : s∣y) (hs₂ : s∣z) (hr₁ : r∣y) (hr₂ : r∣z)
    (hl : y<z) (hu : p*y<z) (hv : z≤6*(p*y)) : s%3=1 := by
  have hs' : Factor x s := ⟨hs,Nat.dvd_trans hs₁ hy.1.dvd⟩
  have hr' : Factor x r := ⟨hr,Nat.dvd_trans hr₁ hy.1.dvd⟩
  have hr₀ := f.first r ⟨hr,Nat.dvd_mul_left_of_dvd hr'.dvd p⟩
  have hw := f.large
  have hp := f.lo
  have hq := f.hi
  have hs₀ := hs.large
  have h₀ := hy.2
  obtain ⟨m,hm⟩ := hs₁
  obtain ⟨k,hk⟩ := hs₂
  have hi : r∣m := (hr'.coprime hs' (by omega)).dvd_of_dvd_mul_left
    (by rw [←hm];exact hr₁)
  have hj : r∣k := (hr'.coprime hs' (by omega)).dvd_of_dvd_mul_left
    (by rw [←hk];exact hr₂)
  have hh : m<k := Nat.lt_of_mul_lt_mul_left (by omega : s*m < s*k)
  have hw' : 2*w≤m := by
    have := (hy.room f.large).1
    have := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0 < s*m)) hi
    apply Nat.le_of_not_gt
    intro h₁₀
    have := Nat.mul_lt_mul_of_lt_of_lt (by omega : s < 2*w) h₁₀
    have := Nat.mul_le_mul_right w (by omega : 2*w*2≤100*w)
    rw [Nat.mul_assoc (2*w)] at this
    omega
  have h₁ : m∣x := Nat.dvd_trans (by rw [hm];exact Nat.dvd_mul_left .. : m∣y) hy.1.dvd
  have h₂ : k∣x := Nat.dvd_trans (by rw [hk];exact Nat.dvd_mul_left .. : k∣z) hz.1.dvd
  have := hz.1.lt f.pos
  have := Nat.le_mul_of_pos_left x (by omega : 0<p)
  have := Nat.le_mul_of_pos_left k (by omega : 0 < s)
  have := Nat.le_mul_of_pos_left m (by omega : 0<p)
  have hs₁' : p*m<k := Nat.lt_of_mul_lt_mul_left (by
    rw [Nat.mul_left_comm s,←hm,←hk];omega : s*(p*m)< s*k)
  have hs₂' : k≤6*(p*m) := Nat.le_of_mul_le_mul_left (by
    rw [Nat.mul_left_comm s,Nat.mul_left_comm s,←hm,←hk]
    omega : s*k ≤ s*(6*(p*m))) (by omega)
  have ht := f.block_pair (Nat.mul_dvd_mul_left p h₁) (Nat.dvd_mul_left_of_dvd h₂ p)
    (by omega) (by omega) (by omega) (Nat.dvd_mul_left_of_dvd hi _) hj hs₁' hs₂'
  have hz' : z%3=2 := by
    rcases f.unit (Nat.dvd_mul_left_of_dvd hz.1.dvd p) with e|e
    · have h₄ := (hy.room f.large).2
      have h₅ := Nat.le_mul_of_pos_left y (by omega : 0<p)
      have := f.block_pair (Nat.mul_dvd_mul_left p hy.1.dvd)
        (Nat.dvd_mul_left_of_dvd hz.1.dvd p) (by omega) (by omega) (by omega)
        (Nat.dvd_mul_left_of_dvd hr₁ _) hr₂ hu hv
      omega
    exact e
  rw [hk,Nat.mul_mod,ht] at hz'
  omega

end A211384Rounding
#print axioms A211384Rounding.NineTrial.outer_scale
#print axioms A211384Rounding.NineTrial.scale
