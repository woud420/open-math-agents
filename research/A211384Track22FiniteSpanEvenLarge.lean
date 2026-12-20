import A211384Track22FiniteSpanEvenThird

/-!
# Packing three deletions when the second prime is at least thirteen
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_room_le {i j b e : Nat} (hp : 0<p) (hi : x=p*i) (hj : x=r*j) (he : e*p≤b*r) :
    e*j ≤ b*i := by
  apply Nat.le_of_mul_le_mul_left _ hp
  have hh := Nat.mul_le_mul_right j he
  rw [Nat.mul_assoc e,Nat.mul_left_comm e p,Nat.mul_assoc b,←hj,hi,Nat.mul_left_comm b p] at hh
  exact hh

theorem Prior.span_even_triple (h : Prior n) {i j : Nat}
    (hn : 2*x≤n) (hi : x=p*i) (hj : x=r*j) (hm : x=t*m) (hv : x=u*v)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hl : 11≤p) (ha : p<r) (hb : r<s) (hc : s<t) (hd : t<u)
    (hj' : 100≤j) (hm' : 0<m) (hv' : 100≤v) :
    a (4*j)*a (4*m)*a (4*v)≤a (2*x-1)*(a i*a j) := by
  have h₁ := odd_prime_not_even hp (by omega)
  have h₂ := odd_prime_not_even hr (by omega)
  have h₃ := odd_prime_not_even hs (by omega)
  have h₄ := odd_prime_not_even ht (by omega)
  have h₅ := odd_prime_not_even hu (by omega)
  have h₆ := lane_small_prime hp (by omega)
  have h₇ := lane_small_prime hr (by omega)
  have h₈ := lane_small_prime hs (by omega)
  have h₉ := lane_small_prime ht (by omega)
  have h₀ := lane_small_prime hu (by omega)
  have aux (e b c : Nat) (he : e=12 ∧ 4*r≤3*t ∨ e=18 ∧ 9*r≤8*t ∨ e=20)
      (h₁ : 0<b) (h₂ : 0<c) (ho : ¬2∣b ∨ ¬2∣c)
      (h₃ : e*p≤b*r) (h₄ : 4*p≤c*u) (h₅ : e*c<2*r) (h₆ : 4*b<2*u)
      (h₇ : b*c≤100) (h₈ : b≤100) : a (4*j)*a (4*m)*a (4*v)≤a (2*x-1)*(a i*a j) := by
    have h₉ := h.span_even_partial hn hj hm (by omega) (by omega) hj' hm' he
    have ha' := Nat.mul_le_mul_right j h₅
    have hb' := Nat.mul_le_mul_right v h₆
    rw [Nat.succ_mul (e*c),Nat.mul_assoc 2,←hj,Nat.mul_comm e c,Nat.mul_assoc] at ha'
    rw [Nat.succ_mul (4*b),Nat.mul_assoc 2,←hv,Nat.mul_comm 4 b,Nat.mul_assoc] at hb'
    have hc' := Nat.mul_le_mul_right j (by omega : 2≤e)
    have hd' := h.span_cover h₁ h₂ ho (by omega : b<e*j) (by omega : 0<4*v)
      (span_room_le (by omega : 0<p) hi hj h₃) (span_room_le (by omega : 0<p) hi hv h₄)
      (by omega) (by omega) hn
    exact Nat.le_trans (Nat.mul_le_mul_right _ h₉)
      (by rw [Nat.mul_right_comm,←Nat.mul_assoc];exact Nat.mul_le_mul_right _ hd')
  by_cases hr' : r≤17
  · exact aux 12 11 2 (.inl ⟨rfl,by omega⟩) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  by_cases hr' : r≤23
  · exact aux 12 11 3 (.inl ⟨rfl,by omega⟩) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  by_cases hr' : r≤37
  · have ht' : 37≤t := by
      by_cases h' : t<42
      · have := span_small_prime ht (by omega) h'
        omega
      omega
    have hr'' := span_small_prime hr (by omega) (by omega)
    have hp'' := span_small_prime hp (by omega) (by omega)
    have hn' : 41≤u := by
      by_cases hh : u<42
      · have := span_small_prime hu (by omega) hh
        have := span_small_prime ht (by omega) (by omega)
        have := span_small_prime hs (by omega) (by omega)
        omega
      omega
    have hn'' : 43≤u ∨ r=29 := by
      by_cases hh : u<42
      · have := span_small_prime hu (by omega) hh
        have := span_small_prime ht (by omega) (by omega)
        have := span_small_prime hs (by omega) (by omega)
        omega
      omega
    have hn''' : 43≤t ∨ r≤31 := by
      by_cases hh : t<42
      · have := span_small_prime ht (by omega) hh
        have := span_small_prime hs (by omega) (by omega)
        omega
      omega
    exact aux 18 18 3 (.inr (.inl ⟨rfl,by omega⟩)) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)
  have hh : 41≤r := by
    by_cases hs' : r<42
    · have := span_small_prime hr (by omega) hs'
      omega
    omega
  exact aux 20 21 4 (.inr (.inr rfl)) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)

end A211384Rounding
#print axioms A211384Rounding.span_room_le
#print axioms A211384Rounding.Prior.span_even_triple
