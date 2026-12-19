import A211384Track22FiveRel

/-!
# At most one adjacent prime ratio is at most six
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

def FiveGaps (p q r s u : Nat) :=
  2*p<q ∧ 2*q<r ∧ 2*r<s ∧ 2*s<u ∧
    ((6*p<q ∧ 6*q<r ∧ 6*r<s) ∨ (6*p<q ∧ 6*q<r ∧ 6*s<u) ∨
     (6*p<q ∧ 6*r<s ∧ 6*s<u) ∨ (6*q<r ∧ 6*r<s ∧ 6*s<u))

theorem FiveRules.adjacent (h : FiveRules n b y t)
    (hp : t≤p) (hq : p<q) (hr : t≤r) (hs : t≤s) (hu : t≤u)
    (hy : y=p*(q*(r*(s*u)))) :
    2*p<q ∧ (q≤6*p → p%3=2 ∧ q%3=2 ∧ r%3=1 ∧ s%3=1 ∧ u%3=1) := by
  have ht := h.large
  have he : q≠3*p := by
    intro he
    have := h.no_three (x:=q) ⟨p*(r*(s*u)),by rw [hy];ac_rfl⟩
    exact this ⟨p,he⟩
  exact ⟨h.separate (u:=r) ⟨q*(s*u),by rw [hy];ac_rfl⟩ ⟨p*(s*u),by rw [hy];ac_rfl⟩
    (by omega) hp hq,fun hl => h.close hp hq hl he hr hs hu hy⟩

theorem FiveRules.gaps (h : FiveRules n b y t) (hf : FiveFactors y p q r s u) :
    FiveGaps p q r s u := by
  obtain ⟨hi,hj,hk,hl⟩ := hf.order
  obtain ⟨hp,_,_,_,_⟩ := hf.primes
  have ht := h.over p ⟨hp,by rw [hf.product];exact Nat.dvd_mul_right ..⟩
  have ht' : t≤q := by omega
  have ht'' : t≤r := by omega
  have ht''' : t≤s := by omega
  have ht₄ : t≤u := by omega
  obtain ⟨hd,he⟩ := h.adjacent ht hi ht'' ht''' ht₄ hf.product
  obtain ⟨hd',he'⟩ := h.adjacent ht' hj ht ht''' ht₄ (by rw [hf.product];ac_rfl)
  obtain ⟨hd'',he''⟩ := h.adjacent ht'' hk ht ht' ht₄ (by rw [hf.product];ac_rfl)
  obtain ⟨hd''',he'''⟩ := h.adjacent ht''' hl ht ht' ht'' (by rw [hf.product];ac_rfl)
  refine ⟨hd,hd',hd'',hd''',?_⟩
  by_cases h₁ : q≤6*p
  · have hx := he h₁
    exact .inr (.inr (.inr ⟨Nat.lt_of_not_ge fun hh => by have := he' hh;omega,
      Nat.lt_of_not_ge fun hh => by have := he'' hh;omega,
      Nat.lt_of_not_ge fun hh => by have := he''' hh;omega⟩))
  by_cases h₂ : r≤6*q
  · have hx := he' h₂
    exact .inr (.inr (.inl ⟨by omega,Nat.lt_of_not_ge fun hh => by have := he'' hh;omega,
      Nat.lt_of_not_ge fun hh => by have := he''' hh;omega⟩))
  by_cases h₃ : s≤6*r
  · have hx := he'' h₃
    exact .inr (.inl ⟨by omega,by omega,Nat.lt_of_not_ge fun hh => by have := he''' hh;omega⟩)
  exact .inl ⟨by omega,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.FiveRules.adjacent
#print axioms A211384Rounding.FiveRules.gaps
