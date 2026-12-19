import A211384Track22OffsetLNineScale

/-!
# Every exceptional gap is followed by a widely separated index congruent to one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem NineTrial.after (f : NineTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y) (hz : FixedEntry p x w z)
    (ht : FixedEntry p x w t ∨ t=x) (hi : d<y) (hj : y<z) (hk : z<t)
    (hu : 2*z+100≤p*y) : t%3=1 := by
  have hr := f.one
  rw [Nat.mul_mod,f.res,Nat.one_mul,Nat.mod_mod] at hr
  rcases ht with ht|rfl
  case inr => exact hr
  obtain ⟨r,hr',_,ha⟩ := hd.1
  obtain ⟨s,hs',_,hb⟩ := ht.1
  have hm := f.scale hs' hr' (fixed_cmp f.pos ha hb (by omega)) hy hz
    (hy.1.divides_other hs' hb (by omega) f.pos) (hz.1.divides_other hs' hb (by omega) f.pos)
    (hy.1.divides_other hr' ha (by omega) f.pos) (hz.1.divides_other hr' ha (by omega) f.pos)
    hj hu
  rw [hb,Nat.mul_mod,hm,Nat.one_mul,Nat.mod_mod] at hr
  exact hr

theorem NineTrial.one_gap (f : NineTrial n b p x w)
    (hy : FixedEntry p x w y) (ht : FixedEntry p x w t ∨ t=x)
    (hk : p*y<t) (hr : t%3=1) : 6*(p*y)<t := by
  have hp := f.lo
  have hw := (hy.room f.large).2
  have := Nat.le_mul_of_pos_left y (by omega : 0<p)
  have ht' : t∣x := ht.elim (fun e => e.1.dvd) (fun e => by rw [e])
  have hl := Nat.le_of_dvd f.pos ht'
  have hx := lt_index (by omega : 1<p) f.pos
  apply Nat.lt_of_not_ge
  intro he
  have hs : ∃ u, 14≤u ∧ u∣y ∧ u∣t := by
    rcases ht with ht|rfl
    case inr => exact ⟨y, by have := (hy.room f.large).1;omega, Nat.dvd_refl _,hy.1.dvd⟩
    obtain ⟨q,r,u,hq,hr,hq',hr',_,h₁,h₂,h₃⟩ := hy.1.common ht.1 f.pos (by omega)
    have h₄ := Nat.lt_of_mul_lt_mul_right (by rw [←h₁,←h₂];omega : q*u<r*u)
    have := f.avoid q r u hq hr hq' hr' h₄ (by rw [h₃,h₁,Nat.mul_comm])
    exact ⟨u,by omega,by rw [h₁];exact Nat.dvd_mul_left ..,by rw [h₂];exact Nat.dvd_mul_left ..⟩
  obtain ⟨u,hv,hu,hu'⟩ := hs
  have := f.block_pair (Nat.mul_dvd_mul_left p hy.1.dvd)
    (Nat.dvd_mul_left_of_dvd ht' p) (by omega) (by omega) hv (Nat.dvd_mul_left_of_dvd hu _)
    hu' hk he
  omega

theorem NineTrial.terminate (f : NineTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y) (hz : FixedEntry p x w z)
    (ht : FixedEntry p x w t ∨ t=x) (hi : d<y) (hj : y<z) (hk : z<t)
    (hu : 2*z+100≤p*y) : 6*(p*z)<t := by
  have hr := f.after hd hy hz ht hi hj hk hu
  have hp := f.lo
  have hh := f.hi
  by_cases he : p*z<t
  · exact f.one_gap hz ht he hr
  exfalso
  rcases ht with ht|rfl
  case inr => have := f.top hz;omega
  obtain ⟨_,hh₁,hh₂,hh₃⟩ := f.split hz ht hk
  have hv := Nat.mul_le_mul_right z hh
  have ht' : 6*z+100≤t := hh₂.resolve_right (by omega)
  have ht'' := hh₁.resolve_left (by omega)
  have hy' := (f.split hy hz hj).1
  have hz' : y%3=1 := by
    obtain ⟨r,hr',_,ha⟩ := hd.1
    obtain ⟨s,hs',_,hb⟩ := hy.1
    have hm := f.scale hs' hr' (fixed_cmp f.pos ha hb hi) hz ht
      (hz.1.divides_other hs' hb (by omega) f.pos) (ht.1.divides_other hs' hb (by omega) f.pos)
      (hz.1.divides_other hr' ha (by omega) f.pos) (ht.1.divides_other hr' ha (by omega) f.pos)
      hk ht''
    have hr := f.one
    rw [Nat.mul_mod,f.res,Nat.one_mul,Nat.mod_mod,hb,Nat.mul_mod,hm,Nat.one_mul,Nat.mod_mod] at hr
    exact hr
  have h₀ := (f.split hy hz hj).2.2
  have := Nat.mul_le_mul_right y hh
  have hl : z≤6*y := by have := h₀.2;omega
  have h₁ := Nat.mul_le_mul_left p hl
  rw [Nat.mul_left_comm] at h₁
  by_cases hu' : p*y<t
  · have := f.one_gap hy (.inl ht) hu' hr
    omega
  obtain ⟨_,h₂,_,h₃⟩ := f.split hy ht (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.NineTrial.after
#print axioms A211384Rounding.NineTrial.one_gap
#print axioms A211384Rounding.NineTrial.terminate
