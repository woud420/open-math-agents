import A211384Track22OffsetLSevDistance

/-!
# At most one adjacent pair lies below ratio thirty four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem SeventeenTrial.close (f : SeventeenTrial n b x w)
    (hp : IsPrime p) (hq : IsPrime q) (hi : p≠17) (hj : q≠17)
    (h₁ : x=p*d) (h₂ : x=q*y) (hl : d<y) (hh : ¬34*d+100≤y) :
    SeventeenClose q p := by
  have hv := f.cmp h₁ h₂ hl
  have hs := (f.split ⟨p,hp,hi,h₁⟩ ⟨q,hq,hj,h₂⟩ hl).2.resolve_right hh
  have hd := Nat.pos_of_mul_pos_left (by rw [←h₁];exact f.pos : 0<p*d)
  have h₃ := Nat.mul_lt_mul_of_pos_left (by omega : 2*y<17*d) (by have := hq.large;omega : 0<q)
  rw [Nat.mul_left_comm q 2,Nat.mul_left_comm q 17,←h₂,h₁,←Nat.mul_assoc,←Nat.mul_assoc 17] at h₃
  exact ⟨f.six ⟨hq,_,h₂⟩ ⟨hp,_,h₁⟩ hj hi hv,Nat.lt_of_mul_lt_mul_right h₃⟩

theorem SeventeenTrial.unique (f : SeventeenTrial n b x w)
    (hd : Removed 17 x d) (hy : Removed 17 x y) (hz : Removed 17 x z) (ht : Removed 17 x t)
    (hi : d<y) (hj : y<z) (hk : z<t) (hl : ¬34*d+100≤y) : 34*z+100≤t := by
  apply Nat.le_of_not_lt
  intro he
  obtain ⟨s,hs,hs',h₁⟩ := hd
  obtain ⟨r,hr,hr',h₂⟩ := hy
  obtain ⟨q,hq,hq',h₃⟩ := hz
  obtain ⟨p,hp,hp',h₄⟩ := ht
  have ha := f.close hs hr hs' hr' h₁ h₂ hi hl
  have hb := f.close hq hp hq' hp' h₃ h₄ hk (by omega)
  exact f.apart ⟨hp,_,h₄⟩ ⟨hq,_,h₃⟩ ⟨hr,_,h₂⟩ ⟨hs,_,h₁⟩ hp' hq' hr' hs' hb ha
    (Nat.le_of_lt (f.cmp h₂ h₃ hj))

theorem SeventeenTrial.adjacent (f : SeventeenTrial n b x w) (hd : Removed 17 x d)
    (hy : Removed 17 x y) (hz : Removed 17 x z) (hi : d<y) (hj : y<z) :
    34*d+100≤y ∨ 34*y+100≤z := by
  by_cases hl : 34*d+100≤y
  · exact .inl hl
  apply Or.inr
  apply Nat.le_of_not_lt
  intro he
  obtain ⟨r,hr,hr',h₁⟩ := hd
  obtain ⟨q,hq,hq',h₂⟩ := hy
  obtain ⟨p,hp,hp',h₃⟩ := hz
  have ha := f.close hr hq hr' hq' h₁ h₂ hi hl
  have hb := f.close hq hp hq' hp' h₂ h₃ hj (by omega)
  exact f.apart ⟨hp,_,h₃⟩ ⟨hq,_,h₂⟩ ⟨hq,_,h₂⟩ ⟨hr,_,h₁⟩ hp' hq' hq' hr' hb ha
    (Nat.le_refl _)

end A211384Rounding
#print axioms A211384Rounding.SeventeenTrial.close
#print axioms A211384Rounding.SeventeenTrial.unique
#print axioms A211384Rounding.SeventeenTrial.adjacent
