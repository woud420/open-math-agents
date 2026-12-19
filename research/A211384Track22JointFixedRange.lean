import A211384Track22JointFixedFiftyMiddle
import A211384Track22OffsetLSixEight

/-!
# The row of large deletions up to least prime 71
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure RangeTrial (n b p x w : Nat) extends SpreadTrial n b (p*x) w 0 where
  prime : IsPrime p
  lo : 53≤p
  hi : p≤71
  res : p%3=2
  first : ∀ q, Factor (p*x) q → p≤q
  spare : ∀ i j, ∃ s, Factor x s ∧ s≠p ∧ s≠i ∧ s≠j
  avoid : ∀ q r z, IsPrime q → IsPrime r → q≠p → r≠p → q<r → x=r*(q*z) → 100≤z

theorem RangeTrial.pos (f : RangeTrial n b p x w) : 0<x :=
  Nat.pos_of_mul_pos_left (Nat.lt_trans Nat.zero_lt_one f.low.1)

theorem RangeTrial.big (f : RangeTrial n b p x w) (hi : Factor x i) (hn : i≠p) :
    2*p < i := by
  obtain ⟨s,hs,hs₁,hs₂,_⟩ := f.spare i i
  have h₀ := f.lo
  have h₁ := f.first i ⟨hi.prime,Nat.dvd_mul_left_of_dvd hi.dvd p⟩
  have h₂ := f.first s ⟨hs.prime,Nat.dvd_mul_left_of_dvd hs.dvd p⟩
  have h₃ := (hs.coprime hi hs₂).mul_dvd_of_dvd_of_dvd hs.dvd hi.dvd
  obtain ⟨d,hd⟩ := h₃
  have hi' : i∣p*(i*d) := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _
  exact f.spread.cancel (by omega : 0<p) (Nat.dvd_mul_right ..) hi' (by omega) (by omega : 4≤s)
    ⟨1,by rw [hd,Nat.mul_one];ac_rfl⟩

theorem RangeTrial.top (f : RangeTrial n b p x w) (hd : FixedEntry p x w d) :
    2*(p*d)+100≤x := by
  have := (hd.room f.large).1
  obtain ⟨⟨r,hr,hne,he⟩,_⟩ := hd
  have := Nat.mul_le_mul_right d (show 2*p+1≤r from f.big ⟨hr,_,he⟩ hne)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
  omega

theorem RangeTrial.band_pair (f : RangeTrial n b p x w) (hd : d∣x) (hh : 1<d) :
    Q 2 d≤b ∧ Q 2 (p*d)≤b ∧ 2*(p*d)<n := by
  have h₀ := f.lo
  have he := f.part (Nat.mul_dvd_mul_left p hd)
    (Nat.lt_of_lt_of_le hh (Nat.le_mul_of_pos_left _ (by omega)))
  exact ⟨(f.part (Nat.dvd_mul_left_of_dvd hd p) hh).2.2,he.2.2,he.2.1⟩


theorem RangeTrial.block_pair (f : RangeTrial n b p x w)
    (hi : i∣p*x) (hj : j∣p*x) (hh : j < p*x) (hw : 2*w ≤ i)
    (he : 14≤u) (h₁ : u∣i) (h₂ : u∣j)
    (hl : i<j) (hf : j≤6*i) : j%3=2 := by
  obtain ⟨r,rfl⟩ := h₁
  obtain ⟨s,rfl⟩ := h₂
  rw [Nat.mul_left_comm] at hf
  exact f.multiple hi hj hh hw he (Nat.lt_of_mul_lt_mul_left hl)
    (Nat.le_of_mul_le_mul_left hf (by omega))

theorem RangeTrial.class_two (f : RangeTrial n b p x w) (hd : FixedEntry p x w d)
    (hy : FixedEntry p x w y) (hl : d<y) :
    6*d<y ∧ (2*(p*d)+100≤y ∨ 2*y≤p*d) := by
  have hp := f.lo
  have hw' := f.large
  have hw := (hd.room f.large).2
  obtain ⟨q,r,t,hq,hr,hq',hr',ht,he,hf,hg⟩ := hd.1.common hy.1 f.pos hl
  have h₀ : x=r*(q*t) := by rw [hg,he,Nat.mul_comm]
  have hi := Nat.lt_of_mul_lt_mul_right (by rw [←he,←hf];exact hl : q*t<r*t)
  have hv := f.avoid q r t hq hr hq' hr' hi h₀
  have hh : t∣d := by rw [he];exact Nat.dvd_mul_left ..
  have hh' : t∣y := by rw [hf];exact Nat.dvd_mul_left ..
  have hd' := Nat.dvd_mul_left_of_dvd hd.1.dvd p
  have hy' := Nat.dvd_mul_left_of_dvd hy.1.dvd p
  have h₁ := Nat.mul_dvd_mul_left p hd.1.dvd
  have h₂ := Nat.mul_dvd_mul_left p hy.1.dvd
  have h₃ := Nat.mul_lt_mul_of_pos_left (hd.1.lt f.pos) (by omega : 0<p)
  have h₄ := Nat.mul_lt_mul_of_pos_left (hy.1.lt f.pos) (by omega : 0<p)
  have h₅ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have h₆ := Nat.le_mul_of_pos_left y (by omega : 0<p)
  have h₇ := Nat.dvd_mul_left_of_dvd hh p
  have h₈ := Nat.dvd_mul_left_of_dvd hh' p
  have hs : 6*d<y := by
    apply Nat.lt_of_not_ge
    intro hu
    have hs := f.block_pair hd' hy' (by omega) hw (by omega) hh hh' hl hu
    have ht := f.block_pair h₁ h₂ h₄ (by omega) (by omega) h₇ h₈
      (Nat.mul_lt_mul_of_pos_left hl (by omega))
      (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ hu)
    rw [Nat.mul_mod,f.res,hs] at ht
    omega
  refine ⟨hs,?_⟩
  have hne : r≠p*q := by
    intro hv
    have := hr.factors p (by rw [hv];exact Nat.dvd_mul_right ..)
    omega
  by_cases h₉ : p*q<r
  · have := Nat.mul_le_mul_right t (show p*q+1≤r from h₉)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at this
    have hu := f.spread _ _ h₁ hy' (by omega) (by omega)
    have hu' : 2*(p*q)<r := Nat.lt_of_mul_lt_mul_right (by
      rw [Nat.mul_assoc,Nat.mul_assoc,←he,←hf];exact hu : 2*(p*q)*t<r*t)
    have := Nat.mul_le_mul_right t (show 2*(p*q)+1≤r from hu')
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc,←he,←hf] at this
    exact .inl (by omega)
  have := Nat.mul_le_mul_right t (by omega : r+1≤p*q)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at this
  exact .inr (Nat.le_of_lt (f.spread _ _ hy' h₁ (by omega) (by omega)))


variable {l : List Nat}

theorem RangeTrial.posb (f : RangeTrial n b p x w) : 0<b :=
  Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1)) f.low.2.2

theorem RangeTrial.pair (f : RangeTrial n b p x w) (hd : FixedEntry p x w d) :
    Q 2 d≤b ∧ Q 2 (p*d)≤b ∧ 2*(p*d)<n :=
  f.band_pair hd.1.dvd (by have := (hd.room f.large).1;omega)

theorem RangeTrial.endpoint (f : RangeTrial n b p x w) (hd : FixedEntry p x w d) :
    Q 2 x≤b ∧ Q 2 (p*x)≤b ∧ 2*(p*x)<n :=
  f.band_pair (Nat.dvd_refl _) (by have := (hd.room f.large).1;have := hd.1.lt f.pos;omega)


theorem RangeTrial.mixed (f : RangeTrial n b p x w)
    (hd : FixedEntry p x w d) (hy : FixedEntry p x w y)
    (hl : d<y) (hf : 2*y≤p*d) (hg : p*d≤6*y) : (p*d)%3=2 := by
  have hp := f.lo
  have hw := (hd.room f.large).1
  have hw' := (hy.room f.large).2
  obtain ⟨q,r,t,hq,hr,hq',hr',ht,he,hf',hg'⟩ := hd.1.common hy.1 f.pos hl
  have h₀ : x=r*(q*t) := by rw [hg',he,Nat.mul_comm]
  have hi := Nat.lt_of_mul_lt_mul_right (by rw [←he,←hf'];exact hl : q*t<r*t)
  have hv := f.avoid q r t hq hr hq' hr' hi h₀
  have hh : t∣d := by rw [he];exact Nat.dvd_mul_left ..
  have hh' : t∣y := by rw [hf'];exact Nat.dvd_mul_left ..
  exact f.block_pair (Nat.dvd_mul_left_of_dvd hy.1.dvd p)
    (Nat.mul_dvd_mul_left p hd.1.dvd)
    (Nat.mul_lt_mul_of_pos_left (hd.1.lt f.pos) (by omega))
    hw' (by omega) hh' (Nat.dvd_mul_left_of_dvd hh p) (by omega) hg

end A211384Rounding
#print axioms A211384Rounding.RangeTrial.class_two
#print axioms A211384Rounding.RangeTrial.top
#print axioms A211384Rounding.RangeTrial.mixed
