import A211384Track22FiniteSpanSparseList

/-!
# Translating sparse prime triples into doubling estimates
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

def SpanDense (x : Nat) := ∃ r s t, Factor x r ∧ Factor x s ∧ Factor x t ∧
  2<r ∧ r<s ∧ s<t ∧ s<6*r ∧ t<2*s

theorem span_remove_lt {i j : Nat} (hx : 0<x) (hi : x=p*i) (hj : x=r*j)
    (hj' : j< i) : p<r := by
  have hp := Nat.pos_of_mul_pos_right (by omega : 0<r*j)
  by_contra! he
  have := Nat.mul_lt_mul_of_le_of_lt he hj' (by omega)
  omega

theorem span_sparse_dvd (hx : 0<x) (ht : ¬SpanDense x)
    (hl : ∀ d∈l, Removed 2 x d) : SpanSparse l := by
  intro d hd i hi j hj hji hid he
  obtain ⟨r,hr,hr',hr''⟩ := hl d hd
  obtain ⟨s,hs,hs',hs''⟩ := hl i hi
  obtain ⟨t,hz,hz',hz''⟩ := hl j hj
  have h₁ := span_remove_lt hx hr'' hs'' hid
  have h₂ := span_remove_lt hx hs'' hz'' hji
  have h₃ := hr.large
  have h₄ : t<2*s := by
    by_contra! hh
    have := span_room_le (by omega : 0<s) hs'' hz'' (by omega : 2*s≤1*t)
    omega
  have h₅ : 6*r≤s := Nat.le_of_not_lt fun hh=>ht
    ⟨r,s,t,⟨hr,d,hr''⟩,⟨hs,i,hs''⟩,⟨hz,j,hz''⟩,by omega,h₁,h₂,hh,h₄⟩
  have := span_room_le (by omega : 0<r) hr'' hs'' (by omega : 6*r≤1*s)
  omega

theorem span_sparse_pair {i j : Nat} (hx : 0<x) (hi : Removed 2 x i) (hj : Removed 2 x j)
    (hh : j< i) (he : ¬(3∣x ∧ 5∣x)) :
    SpanPair (x-1) i j := by
  obtain ⟨r,hr,hr',hr''⟩ := hi
  obtain ⟨s,hs,hs',hs''⟩ := hj
  have h₁ := span_remove_lt hx hr'' hs'' hh
  have h₂ := hr.large
  have h₃ := lane_small_prime hs (by omega)
  have h₄ : r=3 ∨ r=5 ∨ 7≤r := by
    by_cases h₄ : r≤3
    · omega
    have := lane_small_prime hr (by omega)
    omega
  have h₅ : r=3 → s≠5 := by
    intro h₅ h₆
    subst r s
    exact he ⟨⟨i,hr''⟩,⟨j,hs''⟩⟩
  have h₆ := Nat.pos_of_mul_pos_left (by omega : 0<r*i)
  have h₇ := Nat.pos_of_mul_pos_left (by omega : 0<s*j)
  unfold SpanPair
  by_cases h₈ : 2*r≤s
  · have := span_room_le (by omega : 0<r) hr'' hs'' (by omega : 2*r≤1*s)
    omega
  by_cases h₉ : 7≤r
  · have := Nat.mul_le_mul_right i h₉
    omega
  have := span_room_le (by omega : 0<s) hs'' hr'' (by omega : 2*s≤3*r)
  have := Nat.mul_le_mul_right j (by omega : 7≤s)
  omega

end A211384Rounding
#print axioms A211384Rounding.span_remove_lt
#print axioms A211384Rounding.span_sparse_dvd
#print axioms A211384Rounding.span_sparse_pair
