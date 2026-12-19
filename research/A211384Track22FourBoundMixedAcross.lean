import A211384Track22FourBoundMixedDistance

/-!
# Every pair of nearby deletions forces the residue of a removed prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem ThirteenTrial.cmp (f : ThirteenTrial n b x w)
    (h₁ : x=p*d) (h₂ : x=q*y) (hl : d<y) : q<p := by
  have hv : 0<q := Nat.pos_of_mul_pos_right (by rw [←h₂];exact f.pos : 0<q*y)
  have := Nat.mul_lt_mul_of_pos_left hl hv
  exact Nat.lt_of_mul_lt_mul_right (by omega : q*d<p*d)

theorem ThirteenTrial.ratio (f : ThirteenTrial n b x w)
    (h₁ : x=p*d) (h₂ : x=q*y) (hl : i*y≤j*d) : i*p≤j*q := by
  have hv : 0<d := Nat.pos_of_mul_pos_left (by rw [←h₁];exact f.pos : 0<p*d)
  have := Nat.mul_le_mul_left q hl
  rw [Nat.mul_left_comm,Nat.mul_left_comm q j] at this
  apply Nat.le_of_mul_le_mul_right _ hv
  rw [Nat.mul_assoc,Nat.mul_assoc j,←h₁,h₂]
  exact this

theorem ThirteenTrial.close_cases (f : ThirteenTrial n b x w)
    (hp : IsPrime p) (hq : IsPrime q) (hi : p≠13) (hj : q≠13)
    (h₁ : x=p*d) (h₂ : x=q*y) (hl : d<y) (hh : ¬26*d+100≤y) :
    ThirteenClose p q ∨ ThirteenClose q p := by
  have hv := f.cmp h₁ h₂ hl
  have hs := (f.split ⟨p,hp,hi,h₁⟩ ⟨q,hq,hj,h₂⟩ hl).2.resolve_right hh
  have := f.ratio h₁ h₂ (by omega : 2*y≤13*d)
  unfold ThirteenClose
  omega

theorem ThirteenTrial.unique (f : ThirteenTrial n b x w)
    (hd : Removed 13 x d) (hy : Removed 13 x y) (hz : Removed 13 x z) (ht : Removed 13 x t)
    (hi : d<y) (hj : y<z) (hk : z<t) (hl : ¬26*d+100≤y) : 26*z+100≤t := by
  apply Nat.le_of_not_lt
  intro he
  obtain ⟨s,hs,hs',h₁⟩ := hd
  obtain ⟨r,hr,hr',h₂⟩ := hy
  obtain ⟨q,hq,hq',h₃⟩ := hz
  obtain ⟨p,hp,hp',h₄⟩ := ht
  have := f.cmp h₁ h₂ hi
  have := f.cmp h₂ h₃ hj
  have := f.cmp h₃ h₄ hk
  have ha := f.close_cases hs hr hs' hr' h₁ h₂ hi hl
  have hb := f.close_cases hq hp hq' hp' h₃ h₄ hk (by omega)
  have hp₀ : Factor x p := ⟨hp,_,h₄⟩
  have hq₀ : Factor x q := ⟨hq,_,h₃⟩
  have hr₀ : Factor x r := ⟨hr,_,h₂⟩
  have hs₀ : Factor x s := ⟨hs,_,h₁⟩
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact f.apart hs₀ hr₀ hq₀ hp₀ hs' hr' hq' hp' ha hb (by omega) (.inl (by omega)) (by omega)
  · exact f.apart hs₀ hr₀ hp₀ hq₀ hs' hr' hp' hq' ha hb (by omega) (.inl (by omega)) (by omega)
  · exact f.apart hr₀ hs₀ hq₀ hp₀ hr' hs' hq' hp' ha hb (by omega) (.inl (by omega)) (by omega)
  exact f.apart hr₀ hs₀ hp₀ hq₀ hr' hs' hp' hq' ha hb (by omega) (.inl (by omega)) (by omega)

end A211384Rounding
#print axioms A211384Rounding.ThirteenTrial.cmp
#print axioms A211384Rounding.ThirteenTrial.ratio
#print axioms A211384Rounding.ThirteenTrial.close_cases
#print axioms A211384Rounding.ThirteenTrial.unique
