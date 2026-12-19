import A211384Track22FourBoundOneAvoid

/-!
# Large deletion pairs far from the boundary ratios
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

structure SingleSet (n b p A : Nat) extends OddBand n b (p*A) where
  prime : IsPrime p
  lo : 17≤p
  first : ∀ q, Factor (p*A) q → p≤q
  avoid : ∀ q r z, IsPrime q → IsPrime r → q≠p → r≠p → q<r → A=r*(q*z) → 100≤z
  spread : DivSpread (p*A)

theorem SingleSet.pos (f : SingleSet n b p A) : 0<A :=
  Nat.pos_of_mul_pos_left (Nat.lt_trans Nat.zero_lt_one f.low.1)

theorem SingleSet.part_pair (f : SingleSet n b p A) (hd : d∣A) (hh : 1<d) :
    Q 2 d≤b ∧ Q 2 (p*d)≤b ∧ 2*(p*d)<n := by
  have h₀ := f.lo
  have he := f.part (Nat.mul_dvd_mul_left p hd)
    (Nat.lt_of_lt_of_le hh (Nat.le_mul_of_pos_left _ (by omega)))
  exact ⟨(f.part (Nat.dvd_mul_left_of_dvd hd p) hh).2.2,he.2.2,he.2.1⟩

theorem SingleSet.apart (f : SingleSet n b p A) (hi : i∣p*A) (hj : j∣p*A)
    (hu : u∣i) (hv : u∣j) (hh : 100≤u) (hl : i<j) : 2*i+100≤j := by
  obtain ⟨r,rfl⟩ := hu
  obtain ⟨s,rfl⟩ := hv
  have hv := Nat.pos_of_dvd_of_pos hi (Nat.lt_trans Nat.zero_lt_one f.low.1)
  have hr := Nat.pos_of_mul_pos_left hv
  have hm := Nat.mul_le_mul_right r hh
  have he := Nat.mul_le_mul_left u (show r+1≤s from Nat.lt_of_mul_lt_mul_left hl)
  rw [Nat.mul_add,Nat.mul_one] at he
  have hi' := f.spread _ _ hi hj (by omega) (by omega)
  rw [Nat.mul_left_comm] at hi'
  have hh' := Nat.mul_le_mul_left u (show 2*r+1≤s from Nat.lt_of_mul_lt_mul_left hi')
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm u 2] at hh'
  omega

theorem SingleSet.top (f : SingleSet n b p A) (hd : Removed p A d) (ht : 100≤d) :
    2*(p*d)+100≤A := by
  have h₀ : p*d∣p*A := Nat.mul_dvd_mul_left p hd.dvd
  have h₁ := hd.dvd
  obtain ⟨r,hr,he,hf⟩ := hd
  have h₂ := f.first r ⟨hr,Nat.dvd_mul_left_of_dvd ⟨d,hf⟩ p⟩
  apply f.apart h₀ (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..) h₁ ht
  rw [hf];exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

theorem SingleSet.separate (f : SingleSet n b p A) (hd : Removed p A d)
    (hy : Removed p A y) (hl : d<y) :
    2*d+100≤y ∧ (2*(p*d)+100≤y ∨ 2*y+100≤p*d) := by
  obtain ⟨q,r,t,hq,hr,hq',hr',ht,he,hf,hg⟩ := hd.common hy f.pos hl
  have h₀ : A=r*(q*t) := by rw [hg,he,Nat.mul_comm]
  have hi := Nat.lt_of_mul_lt_mul_right (by rw [←he,←hf];exact hl : q*t<r*t)
  have hv := f.avoid q r t hq hr hq' hr' hi h₀
  have hh : t∣d := by rw [he];exact Nat.dvd_mul_left ..
  have hh' : t∣y := by rw [hf];exact Nat.dvd_mul_left ..
  have hd' := Nat.dvd_mul_left_of_dvd hd.dvd p
  have hy' := Nat.dvd_mul_left_of_dvd hy.dvd p
  have h₁ := Nat.mul_dvd_mul_left p hd.dvd
  have h₂ := Nat.dvd_mul_left_of_dvd hh p
  refine ⟨f.apart hd' hy' hh hh' hv hl,?_⟩
  rcases Nat.lt_or_gt_of_ne (hd.not_multiple hy f.pos f.prime.large) with h|h
  · exact .inr (f.apart hy' h₁ hh' h₂ hv h)
  exact .inl (f.apart h₁ hy' h₂ hh' hv h)

end A211384Rounding
#print axioms A211384Rounding.SingleSet.pos
#print axioms A211384Rounding.SingleSet.part_pair
#print axioms A211384Rounding.SingleSet.apart
#print axioms A211384Rounding.SingleSet.top
#print axioms A211384Rounding.SingleSet.separate
