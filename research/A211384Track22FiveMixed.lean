import A211384Track22FiveGaps

/-!
# Mixed gaps between a prime and a product of two primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem FiveRules.blocks (h : FiveRules n b y t)
    (hu : t≤u) (hv : t≤v) (hp : t≤p) (hq : t≤q) (he : p≠q)
    (hy : y=u*v*(p*q)) :
    (2*p<q ∨ 2*q<p) ∧
      (q≤6*p → p≤6*q → u%3=1 ∧ v%3=1 ∧ p%3=2 ∧ q%3=2) := by
  have ht := h.large
  rcases Nat.lt_or_gt_of_ne he with hl|hl
  · have hd : q≠3*p := fun hh =>
      h.no_three (x:=q) ⟨u*v*p,by rw [hy];ac_rfl⟩ ⟨p,hh⟩
    exact ⟨.inl (h.separate (p:=p) (q:=q) (u:=u) ⟨v*q,by rw [hy];ac_rfl⟩
      ⟨v*p,by rw [hy];ac_rfl⟩ (by omega) hp hl),
      fun hh _ => h.pair_residues hp hl hh hd hu hv hy⟩
  have hd : p≠3*q := fun hh =>
    h.no_three (x:=p) ⟨u*v*q,by rw [hy];ac_rfl⟩ ⟨q,hh⟩
  refine ⟨.inr (h.separate (p:=q) (q:=p) (u:=u) ⟨v*p,by rw [hy];ac_rfl⟩
    ⟨v*q,by rw [hy];ac_rfl⟩ (by omega) hq hl),?_⟩
  intro _ hh
  obtain ⟨ha,hb,hc,hd⟩ := h.pair_residues hq hl hh hd hu hv (by rw [hy,Nat.mul_comm q p])
  exact ⟨ha,hb,hd,hc⟩

theorem FiveRules.mixed (h : FiveRules n b y t) (hp : t≤p) (hq : t≤q)
    (hr : t≤r) (hs : t≤s) (hu : t≤u) (hr' : IsPrime r)
    (hy : y=p*(q*(r*(s*u)))) :
    (2*(p*q)<r ∨ 2*r<p*q) ∧
    (r≤6*(p*q) → p*q≤6*r → s%3=1 ∧ u%3=1 ∧ (p*q)%3=2 ∧ r%3=2) := by
  have ht := h.large
  have he : p*q≠r := by
    intro hh
    have hl := (hr'.factors p ⟨q,hh.symm⟩).resolve_left (by omega)
    have := lt_index (by omega : 1<q) (by omega : 0<p)
    rw [Nat.mul_comm] at this
    omega
  exact h.blocks hs hu (Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega))) hr he
    (by rw [hy];ac_rfl)

theorem FiveRules.mixed_two (h : FiveRules n b y t) (hp : t≤p) (hq : t≤q)
    (hr : t≤r) (hs : t≤s) (hu : t≤u) (hr' : IsPrime r) (hs' : IsPrime s)
    (hy : y=p*(q*(r*(s*u)))) (hl : r≤6*(p*q)) (hh : p*q≤6*r) :
    6*(p*q)<s ∨ 6*s<p*q := by
  obtain ⟨ha,_,_,_⟩ := (h.mixed hp hq hr hs hu hr' hy).2 hl hh
  have := (h.mixed hp hq hs hr hu hs' (by rw [hy];ac_rfl)).2
  by_cases he : s≤6*(p*q)
  · exact .inr (Nat.lt_of_not_ge fun hx => by have := this he hx;omega)
  exact .inl (by omega)

end A211384Rounding
#print axioms A211384Rounding.FiveRules.blocks
#print axioms A211384Rounding.FiveRules.mixed
#print axioms A211384Rounding.FiveRules.mixed_two
