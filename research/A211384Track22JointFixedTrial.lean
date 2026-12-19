import A211384Track22JointFixedPlan23

/-!
# Spacing at a prime congruent to two modulo three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Discarding a bounded initial segment ensures that the earlier
quotient bounds can still be used after dividing a pair by one prime. -/
def FixedEntry (p x w d : Nat) := Removed p x d ∧ 100*w*w≤d

structure FixedTrial (n b p x w : Nat) extends SpreadTrial n b (p*x) w 0 where
  prime : IsPrime p
  lo : 23≤p
  hi : p≤35
  res : p%3=2
  first : ∀ q, Factor (p*x) q → p≤q
  spare : ∀ i j, ∃ s, Factor x s ∧ s≠p ∧ s≠i ∧ s≠j
  avoid : ∀ q r z, IsPrime q → IsPrime r → q≠p → r≠p → q<r → x=r*(q*z) → 100≤z

theorem FixedTrial.pos (f : FixedTrial n b p x w) : 0<x :=
  Nat.pos_of_mul_pos_left (Nat.lt_trans Nat.zero_lt_one f.low.1)

theorem FixedEntry.room (hd : FixedEntry p x w d) (hw : 100≤w) : 10000≤d ∧ 2*w≤d := by
  have := Nat.le_mul_of_pos_right (100*w) (by omega : 0<w)
  have := hd.2
  omega

theorem FixedTrial.big (f : FixedTrial n b p x w) (hi : Factor x i) (hn : i≠p) :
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

theorem FixedTrial.top (f : FixedTrial n b p x w) (hd : FixedEntry p x w d) :
    2*(p*d)+100≤x := by
  have := (hd.room f.large).1
  obtain ⟨⟨r,hr,hne,he⟩,_⟩ := hd
  have := Nat.mul_le_mul_right d (show 2*p+1≤r from f.big ⟨hr,_,he⟩ hne)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
  omega

theorem FixedTrial.band_pair (f : FixedTrial n b p x w) (hd : d∣x) (hh : 1<d) :
    Q 2 d≤b ∧ Q 2 (p*d)≤b ∧ 2*(p*d)<n := by
  have h₀ := f.lo
  have he := f.part (Nat.mul_dvd_mul_left p hd)
    (Nat.lt_of_lt_of_le hh (Nat.le_mul_of_pos_left _ (by omega)))
  exact ⟨(f.part (Nat.dvd_mul_left_of_dvd hd p) hh).2.2,he.2.2,he.2.1⟩

end A211384Rounding
#print axioms A211384Rounding.FixedTrial.pos
#print axioms A211384Rounding.FixedEntry.room
#print axioms A211384Rounding.FixedTrial.big
#print axioms A211384Rounding.FixedTrial.top
#print axioms A211384Rounding.FixedTrial.band_pair
