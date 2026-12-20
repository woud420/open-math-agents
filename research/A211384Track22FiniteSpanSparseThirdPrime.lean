import A211384Track22FiniteSpanSparseThirdDvd

/-!
# Allowable prime clusters away from three
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

def SpanThirdDense (x : Nat) := ∃ r s t, Factor x r ∧ Factor x s ∧ Factor x t ∧
  2<r ∧ r<s ∧ s<t ∧ s<9*r ∧ t<3*s

theorem SpanThirdSet.entry (hl : SpanThirdSet x l) (hx : 0<x) (hd : d∈l) :
    ∃ r, Factor (15*x) r ∧ 5≤r ∧ 10*x=r*d ∧ 1<d := by
  obtain ⟨r,hr,hh,he⟩ := (hl d).mp hd
  have h₀ := lane_small_prime hr hh
  have h₁ : r∣5*x := (hr.coprime_of_not_dvd (by
    intro h₂
    have := Nat.le_of_dvd (by decide : 0<2) h₂
    omega)).dvd_of_dvd_mul_left (show r∣2*(5*x) from ⟨d,by omega⟩)
  have h₂ := Nat.le_of_dvd (by omega : 0<5*x) h₁
  have h₃ := Nat.pos_of_mul_pos_left (by omega : 0<r*d)
  have h₄ : d≠1 := by intro h₅;rw [h₅,Nat.mul_one] at he;omega
  exact ⟨r,⟨hr,Nat.dvd_trans h₁ ⟨3,by omega⟩⟩,by omega,he,by omega⟩

theorem SpanThirdSet.sparse (hl : SpanThirdSet x l) (hx : 0<x)
    (ht : ¬SpanThirdDense (15*x)) : SpanTripleSparse l := by
  intro d hd i hi j hj hji hid he
  obtain ⟨r,fr,hr,hr'',_⟩ := hl.entry hx hd
  obtain ⟨s,fs,hs,hs'',_⟩ := hl.entry hx hi
  obtain ⟨t,ft,hz,hz'',_⟩ := hl.entry hx hj
  have h₁ := span_remove_lt (by omega) hr'' hs'' hid
  have h₂ := span_remove_lt (by omega) hs'' hz'' hji
  have h₄ : t<3*s := by
    by_contra! hh
    have := span_room_le (by omega : 0<s) hs'' hz'' (by omega : 3*s≤1*t)
    omega
  have h₅ : 9*r≤s := Nat.le_of_not_lt fun hh=>ht
    ⟨r,s,t,fr,fs,ft,by omega,h₁,h₂,hh,h₄⟩
  have := span_room_le (by omega : 0<r) hr'' hs'' (by omega : 9*r≤1*s)
  omega

theorem SpanThirdSet.allow (hl : SpanThirdSet x l) (hx : 0<x)
    (ht : ¬SpanThirdDense (15*x)) : SpanTripleAllow (15*x-1) l := by
  constructor
  · intro i hi
    obtain ⟨p,_,hp,hp',hi'⟩ := hl.entry hx hi
    have := Nat.mul_le_mul_right i hp
    omega
  intro i hi j hj hji he
  obtain ⟨r,fr,hr,hr'',_⟩ := hl.entry hx hi
  obtain ⟨s,fs,hs,hs'',_⟩ := hl.entry hx hj
  have h₁ := span_remove_lt (by omega) hr'' hs'' hji
  have h₂ : s<3*r := by
    by_contra! hh
    have := span_room_le (by omega : 0<r) hr'' hs'' (by omega : 3*r≤1*s)
    omega
  have h₃ : 27≤r := Nat.le_of_not_lt fun hh=>ht
    ⟨3,r,s,⟨threePrime,5*x,by omega⟩,fr,fs,by decide,by omega,h₁,hh,h₂⟩
  have := Nat.mul_le_mul_right i h₃
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanThirdSet.entry
#print axioms A211384Rounding.SpanThirdSet.sparse
#print axioms A211384Rounding.SpanThirdSet.allow
