import A211384EdgeSpan

/-!
# Two selected primes improve the forty-prime bound to eighty-three

If the half quotient were 81, all interior prime doubling quotients
would be ≤120 by divisibility by three. At the second selected prime s
we have a(2s)>83a(m). A quotient of 84 or more leaves too little
room for the other 38 jumps. A quotient of 81 or less gives
a(s)>83a(m)/81, making all remaining jumps too expensive.
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global.Lucas
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {m i j s : ℕ}

theorem interior_jump (_hm : 13≤ m) (hs : m≤ s) (hp : s.Prime) (hr : s%432=257)
    (hv : 2*a (2*s)<243*a m) :
    a (2*(s-1))+a s<a (2*s) := by
  have h₀ := prime_multiple hp (by omega)
  have h₁ := increasing.monotone hs
  apply forced_increase (by omega) hp hr
  by_contra! h
  have h₂ := Nat.mul_le_mul_right (a s) (show 123 ≤ mult 2 s by omega)
  rw [←mult_eq] at h₂
  omega

theorem span_increment {ws : List Witness} (hm : 13≤ m) (hi : m≤ i)
    (hv : 2*a (2*j)<243*a m) (hc : span i j ws=true) :
    i≤j ∧ a (2*i) + ws.length*a i ≤ a (2*j) := by
  induction ws generalizing i with
  | nil =>
    have := of_decide_eq_true (show decide (i ≤ j)=true from hc)
    exact ⟨this,by simpa using increasing.monotone (show 2*i ≤ 2*j by omega)⟩
  | cons w ws ih =>
    rw [span,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,hl,hr⟩,hh⟩ := hc
    obtain ⟨h₀,h₁⟩ := ih (by omega : m ≤ w.1) hh
    have h₂ := increasing hl
    have h₃ := increasing.monotone (show 2*i ≤ 2*(w.1-1) by omega)
    have h₄ := interior_jump hm (by omega : m≤ w.1) (valid_prime hp) hr (by omega)
    have h₅ := Nat.mul_le_mul_left ws.length h₂.le
    rw [List.length_cons,add_mul,one_mul]
    omega

theorem span_not_81 {ws : List Witness} (hm : 13≤ m) (hi : m≤ i)
    (hv : 2*a (2*j)<243*a m) (hc : span i j ws=true) (hl : 40≤ws.length)
    (ht : mult 2 m=81) : False := by
  match ws with
  | [] => simp at hl
  | [_] => simp at hl
  | r::s::ws =>
    rw [span,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,span,Bool.and_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hr,hr₁,hr₂⟩,⟨hs,hs₁,hs₂⟩,hh⟩ := hc
    simp only [List.length_cons] at hl
    obtain ⟨h₀,h₁⟩ := span_increment hm (by omega : m≤ s.1) hv hh
    have h₂ := Nat.mul_le_mul_right (a s.1) (show 38≤ws.length by omega)
    have h₃ := increasing.monotone (show 2*m≤2*(r.1-1) by omega)
    have h₄ := increasing.monotone (show 2*r.1≤2*(s.1-1) by omega)
    have h₅ := increasing (show m<r.1 by omega)
    have h₆ := increasing hs₁
    have h₇ := interior_jump hm (by omega : m≤ s.1) (valid_prime hs) hs₂ (by omega)
    have h₈ := interior_jump hm (by omega : m≤ r.1) (valid_prime hr) hr₂ (by omega)
    have h₉ := prime_multiple (valid_prime hs) (by omega)
    rw [mult_eq 2 m,ht] at h₃
    rcases (show mult 2 s.1 ≤ 81 ∨ 84≤ mult 2 s.1 by omega) with h|h
    · have h₁₀ := Nat.mul_le_mul_right (a s.1) h
      rw [←mult_eq] at h₁₀
      omega
    have h₁₀ := Nat.mul_le_mul_right (a s.1) h
    rw [←mult_eq] at h₁₀
    omega

def StrongWide (m : ℕ) := Wide m ∧ (2*a (2*(2*m-1))<243*a m → mult 2 m≠81)

theorem strong_rows {lo hi : ℕ} {L : List (ℕ × List Witness)}
    (hc : Rows lo hi L=true) (hl : lo ≤ m) (hu : m < hi) (hm : 13 ≤ m) : StrongWide m := by
  refine ⟨rows_sound hc hl hu hm,?_⟩
  intro hv ht
  induction L generalizing lo with
  | nil => have := of_decide_eq_true (show decide (hi ≤ lo)=true from hc); omega
  | cons v L ih =>
    obtain ⟨k,ws⟩ := v
    rw [Rows,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hlen,hc⟩,htail⟩ := hc
    by_cases hk : k ≤ m
    · exact ih htail hk
    have h₀ := increasing.monotone (show 2*(2*lo-1)≤2*(2*m-1) by omega)
    exact span_not_81 hm (by omega : m≤k-1) (by omega) hc hlen ht

theorem strong_bound (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (h : StrongWide m) : 83 ≤ mult 2 m ∧ 84 ≤ mult 3 m := by
  have h₀ := (wide_bound hm ha hw h.1)
  have h₁ := (half_facts hm ha).2.2.1
  refine ⟨?_,h₀.2⟩
  by_contra! hh
  have ht : mult 2 m=81 := by omega
  apply h.2 _ ht
  rw [mult_eq 2 (2*m-1),hw]
  rw [mult_eq 2 m,ht] at ha
  omega

#print axioms strong_rows
#print axioms strong_bound
end A211384Edge
