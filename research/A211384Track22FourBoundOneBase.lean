import A211384Track22SpreadLayout

/-!
# Common large factors and residues of complementary divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

structure SingleRow (n b p A w s : Nat) extends OddBand n b (p*A) where
  prime : IsPrime p
  first : ∀ q, Factor (p*A) q → p≤q
  hi : 17≤p
  one : (p*A)%3=1
  spread : DivSpread (p*A)
  large : 100≤w
  sparse : ∀ x z, w≤x → x+4≤z → z≤2*x → 2*z<n → Q 2 x≤b → Q 2 z≤b → False
  back : ∀ d, d∣p*A → w≤d → d<p*A → d%3=1 → Q 2 (d-1)≤b
  high : 2*w≤s
  partA : s∣A
  key : IsPrime s
  once : ¬s*s∣A
  apart : p≠s

theorem SingleRow.pos (f : SingleRow n b p A w s) : 0<A :=
  Nat.pos_of_mul_pos_left (Nat.lt_trans Nat.zero_lt_one f.low.1)

theorem SingleRow.spos (f : SingleRow n b p A w s) : 0<s :=
  Nat.pos_of_dvd_of_pos f.partA f.pos

theorem SingleRow.third (f : SingleRow n b p A w s) (hd : d∣p*A) (hl : w≤d)
    (hi : d<p*A) (he : d%3=1) : Q 2 ((d-1)/3)≤b := by
  have := f.large
  have := f.low.2.1
  exact f.before.low_div (by omega) (by decide) (by omega) (by omega) (f.back d hd hl hi he)

theorem SingleRow.unit (f : SingleRow n b p A w s) (hd : d∣p*A) : d%3=1 ∨ d%3=2 := by
  have := f.one
  have hh : ¬3∣d := fun he => by have := Nat.dvd_trans he hd; omega
  omega

theorem SingleRow.ge (f : SingleRow n b p A w s) (hd : d∣p*A) (hh : s∣d) : 2*w≤d :=
  Nat.le_trans f.high (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos
    hd (Nat.lt_trans Nat.zero_lt_one f.low.1)) hh)

theorem SingleRow.space (f : SingleRow n b p A w s)
    (hi : i∣p*A) (hj : j∣p*A) (hu : s∣i) (hv : s∣j) (ho : i<j) :
    2*i<j ∧ (j<p*A → j%3=1 → 6*i<j) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨v,rfl⟩ := hv
  have hl := Nat.lt_of_mul_lt_mul_left ho
  have ht := f.large
  have hx := f.high
  have hd := f.ge hi (Nat.dvd_mul_right ..)
  have hh := Nat.mul_le_mul_left s (show u+1≤v from hl)
  rw [Nat.mul_add,Nat.mul_one] at hh
  have h₀ := f.spread _ _ hi hj (by omega) (by omega)
  refine ⟨h₀,?_⟩
  intro hf he
  apply Nat.lt_of_not_ge
  intro hz
  have hn := f.low.2.1
  have hc := f.third hj (by omega) hf he
  have hm := (f.part hi (by omega)).2.2
  have h₁ : v≠3*u := by
    intro h
    have : 3∣s*v := by rw [h,Nat.mul_left_comm];exact Nat.dvd_mul_right ..
    omega
  by_cases h₂ : v<3*u
  · have := Nat.mul_le_mul_left s (show v+1≤3*u by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm s 3] at this
    exact f.sparse _ _ (by omega) (by omega) (by omega) (by omega) hc hm
  have := Nat.mul_le_mul_left s (show 3*u+1≤v by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm s 3] at this
  exact f.sparse _ _ (by omega) (by omega) (by omega) (by omega) hm hc

end A211384Rounding
#print axioms A211384Rounding.SingleRow.pos
#print axioms A211384Rounding.SingleRow.spos
#print axioms A211384Rounding.SingleRow.third
#print axioms A211384Rounding.SingleRow.unit
#print axioms A211384Rounding.SingleRow.ge
#print axioms A211384Rounding.SingleRow.space
