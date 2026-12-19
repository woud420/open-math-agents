import A211384Track22SpreadResidue
import A211384Track22JointManyData

/-!
# The large divisors on the two rows of prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A : Nat} {l : List Nat}

structure SpreadRow (n b p A w : Nat) extends SpreadTrial n b (p*A) w p where
  prime : IsPrime p
  first : ∀ q, Factor (p*A) q → p≤q
  spare : ∀ i j k, ∃ s, Factor A s ∧ s≠p ∧ s≠i ∧ s≠j ∧ s≠k

def Live (p A d : Nat) := d=A ∨ Removed p A d ∨ ∃ x, Removed p A x ∧ d=p*x

theorem SpreadRow.pos (f : SpreadRow n b p A w) : 0<A :=
  Nat.pos_of_mul_pos_left (Nat.lt_trans Nat.zero_lt_one f.low.1)

theorem SpreadRow.hi (f : SpreadRow n b p A w) : 17≤p :=
  f.least _ ⟨f.prime,Nat.dvd_mul_right ..⟩

theorem SpreadRow.huge (f : SpreadRow n b p A w) (hd : Removed p A d) :
    2*w≤d := by
  obtain ⟨r,hr,_,he⟩ := hd
  have hh := f.cofactor r (p*d) hr (by rw [he,Nat.mul_left_comm])
  rw [Nat.mul_comm p] at hh
  have hm := Nat.le_of_mul_le_mul_right hh (Nat.lt_trans Nat.zero_lt_one f.prime.large)
  have := Nat.le_mul_of_pos_right (24*w) (by have := f.large;omega : 0<w)
  omega

theorem SpreadRow.less (f : SpreadRow n b p A w) (hd : Removed p A d) : p*d<A := by
  have hv := Nat.pos_of_dvd_of_pos hd.dvd f.pos
  obtain ⟨r,hr,he,hm⟩ := hd
  have hh := f.first r ⟨hr,Nat.dvd_trans ⟨d,hm⟩ (Nat.dvd_mul_left ..)⟩
  rw [hm]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hv

theorem SpreadRow.live (f : SpreadRow n b p A w) (hd : Live p A d) :
    2*w≤d ∧ d≤A ∧ d∣p*A := by
  have hp := f.hi
  rcases hd with hEq|he|⟨x,hx,rfl⟩
  · subst d
    have hh := f.cofactor p A f.prime rfl
    have := Nat.le_mul_of_pos_right (24*w*w) (by omega : 0<p)
    have := Nat.le_mul_of_pos_right (24*w) (by have := f.large;omega : 0<w)
    exact ⟨by omega,Nat.le_refl _,Nat.dvd_mul_left ..⟩
  · exact ⟨f.huge he,Nat.le_of_lt (he.lt f.pos),Nat.dvd_trans he.dvd (Nat.dvd_mul_left ..)⟩
  exact ⟨Nat.le_trans (f.huge hx) (Nat.le_mul_of_pos_left _ (by omega)),
    Nat.le_of_lt (f.less hx),Nat.mul_dvd_mul_left _ hx.dvd⟩

theorem live_rows (hl : ∀ i∈l, Removed p A i) (hi : i∈manyRows p A l) : Live p A i := by
  rcases List.mem_cons.mp hi with he|he
  · exact .inl he
  rcases List.mem_append.mp he with hh|hh
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hh
    exact .inr (.inr ⟨d,hl d hd,rfl⟩)
  exact .inr (.inl (hl i hh))

end A211384Rounding
#print axioms A211384Rounding.SpreadRow.huge
#print axioms A211384Rounding.SpreadRow.less
#print axioms A211384Rounding.SpreadRow.live
#print axioms A211384Rounding.live_rows
