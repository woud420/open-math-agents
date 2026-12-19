import A211384Track22OffsetLNineNear

/-!
# The nineteenfold row and the least primes congruent to one modulo three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

structure NinePlan (p k : Nat) : Prop where
  prime : IsPrime p
  lower : 19≤p
  upper : p≤71
  residue : p%3=1
  square : ∀ {n x t b}, Prior n → 10000≤x → 2*(p*x)+100≤t → 2*(p*t)<n →
    Q 2 x≤b → Q 2 (p*x)≤b → Q 2 t≤b → Q 2 (p*t)≤b → Q p x^2≤b^k*Q p t
  short : ∀ {n y z t b}, Prior n → 10000≤y → 2*y+100≤z → 2*z+100≤p*y →
    6*(p*z)+100≤t → 2*(p*t)<n → Q 2 y≤b → Q 2 (p*y)≤b → Q 2 z≤b → Q 2 (p*z)≤b →
    Q 2 ((t-1)/3)≤b → Q 2 t≤b → Q 2 (p*t)≤b → Q p y^2*Q p z≤b^k*Q p t

  medium : ∀ {n y z t b}, Prior n → 10000≤y → 6*y≤z → 6*z≤p*y →
    2*(p*z)+100≤t → 2*(p*t)<n → Q 2 y≤b → Q 2 (p*y)≤b → Q 2 z≤b → Q 2 (p*z)≤b →
    Q 2 t≤b → Q 2 (p*t)≤b → Q p y^2*Q p z≤b^k*Q p t

theorem nineteenPrime : IsPrime 19 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0<19) hd
  revert hd
  interval_cases d <;> decide

theorem off_nine_plan : NinePlan 19 13 := by
  refine ⟨nineteenPrime,by decide,by decide,by decide,?_,?_,?_⟩
  · intro n x t b h hx ht hn hc hf hh hg
    have hl' : OffFivePlan 19 0 3 := ⟨.inl rfl,by decide,by decide,by omega,by omega⟩
    exact Nat.le_trans (h.off_five_square (by decide) hl' hx ht hn hc hf hh hg)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) hc) (by decide)))
  · intro n y z t b h hy hz _ ht hn hf _ hg hi hu hj hk
    exact h.off_nine_near hy hz (by omega : 114*z≤t) (by omega) hf hg hi hu hj hk
  intro n y z t b h hy hz hu
  omega

structure NineTrial (n b p x w : Nat) extends SpreadTrial n b (p*x) w 0 where
  prime : IsPrime p
  lo : 19≤p
  hi : p≤71
  res : p%3=1
  first : ∀ q, Factor (p*x) q → p≤q
  spare : ∀ i j, ∃ s, Factor x s ∧ s≠p ∧ s≠i ∧ s≠j
  avoid : ∀ q r z, IsPrime q → IsPrime r → q≠p → r≠p → q<r → x=r*(q*z) → 100≤z

theorem NineTrial.pos (f : NineTrial n b p x w) : 0<x :=
  Nat.pos_of_mul_pos_left (Nat.lt_trans Nat.zero_lt_one f.low.1)

theorem NineTrial.big (f : NineTrial n b p x w) (hi : Factor x i) (hn : i≠p) :
    2*p < i := by
  obtain ⟨s,hs,hs₁,hs₂,_⟩ := f.spare i i
  have h₀ := f.lo
  have h₁ := f.first i ⟨hi.prime,Nat.dvd_mul_left_of_dvd hi.dvd p⟩
  have h₂ := f.first s ⟨hs.prime,Nat.dvd_mul_left_of_dvd hs.dvd p⟩
  have h₃ := (hs.coprime hi hs₂).mul_dvd_of_dvd_of_dvd hs.dvd hi.dvd
  obtain ⟨d,hd⟩ := h₃
  have hi' : i∣p*(i*d) := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _
  exact f.spread.cancel (by omega : 0<p) (Nat.dvd_mul_right ..) hi' (by omega) (by omega : 4≤ s)
    ⟨1,by rw [hd,Nat.mul_one];ac_rfl⟩

theorem NineTrial.top (f : NineTrial n b p x w) (hd : FixedEntry p x w d) :
    2*(p*d)+100≤x := by
  have := (hd.room f.large).1
  obtain ⟨⟨r,hr,hne,he⟩,_⟩ := hd
  have := Nat.mul_le_mul_right d (show 2*p+1≤r from f.big ⟨hr,_,he⟩ hne)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at this
  omega

theorem NineTrial.band_pair (f : NineTrial n b p x w) (hd : d∣x) (hh : 1<d) :
    Q 2 d≤b ∧ Q 2 (p*d)≤b ∧ 2*(p*d)<n := by
  have h₀ := f.lo
  have he := f.part (Nat.mul_dvd_mul_left p hd)
    (Nat.lt_of_lt_of_le hh (Nat.le_mul_of_pos_left _ (by omega)))
  exact ⟨(f.part (Nat.dvd_mul_left_of_dvd hd p) hh).2.2,he.2.2,he.2.1⟩

end A211384Rounding
#print axioms A211384Rounding.nineteenPrime
#print axioms A211384Rounding.off_nine_plan
#print axioms A211384Rounding.NineTrial.pos
#print axioms A211384Rounding.NineTrial.big
#print axioms A211384Rounding.NineTrial.top
#print axioms A211384Rounding.NineTrial.band_pair
