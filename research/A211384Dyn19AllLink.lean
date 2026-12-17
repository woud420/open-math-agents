import A211384Dyn19AllFit
import A211384Edge18Supply

/-!
# Strict growth of the difference from one common multiple
-/
namespace A211384Dyn19.Uniform
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Adjacent
open A211384GreedyTable.Fifth
set_option maxHeartbeats 4000000
variable {p q n k l m u b c C X Y d t U V : ℕ}

def Width : Prop := ∀ {m n : ℕ}, 155≤ m → 12*m≤5*n → 6*a m<a n
theorem six (hb : 12*b≤5*n) (hu : Bad n) (he : Width) : 6*a b<a n := by
  rcases le_total b 155 with h|h
  · have h₂ : 5000000<n := lt_of_not_ge fun h => bounded _ h hu
    have h₃ := A211384Edge.initial_forty (d:=155) le_rfl (by decide)
    have := increasing.monotone h
    have := increasing (show 2*155<n by omega)
    omega
  exact he h hb

theorem large_grid (hb : 4*b≤n) (hu : Bad n) : 21*a b≤a n := by
  let m := max b 200
  have hn : 5000000<n := lt_of_not_ge fun h => bounded _ h hu
  have hm : 200≤ m := le_max_right ..
  have hc : 4*m≤n := by unfold m;omega
  have h₁ := A211384Edge18.fourth hm
  rw [mult_eq 4 m] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_right h₁
  have h₃ := Nat.mul_le_mul (show 21≤ mult 4 m by omega) (increasing.monotone (le_max_left b 200))
  rw [←mult_eq] at h₃
  exact h₃.trans (increasing.monotone hc)

theorem larger_grid (hb : 8*b≤n) (hu : Bad n) (hp : 0<b) : 42*a b≤a n := by
  have h₀ := large_grid (by omega : 4*(2*b)≤n) hu
  have h₁ := Nat.mul_le_mul_right (a b) (mult_lower hp 2)
  rw [←mult_eq] at h₁
  omega

/-- The same inequality covers the two orientations. Use both integer
quotients of the term at b. A one-unit discrepancy cannot absorb a change
of at least two in either C or Y−X. -/
theorem strict_gap (hx : 2≤X) (hy : X+2≤Y) (hc : 2≤C)
    (ha : C*a b≤X*U+1) (hb : Y*V≤X*U+1)
    (hd : Y*V ≠ X*U) (hm : p<q) (hi : X≤a p) (hj : a q≤Y) (h₀ : 0<b) (h₁ : p∣b) (h₂ : q∣b) :
    V+C<U := by
  obtain ⟨i,hi'⟩ := term_dvd h₁
  obtain ⟨j,hj'⟩ := term_dvd h₂
  have h₃ := increasing hm
  have hj₀ : 0<j := Nat.pos_of_mul_pos_left (by rw [←hj'];exact pos _ h₀)
  have h₄ := Nat.lt_of_mul_lt_mul_left
    (show a p*j<a p*i by rw [←hi',hj'];exact Nat.mul_lt_mul_of_pos_right h₃ hj₀)
  have h₅ : X*(j+1)≤a b := (Nat.mul_le_mul hi h₄).trans_eq hi'.symm
  have h₆ : a b≤Y*j := by rw [hj'];exact Nat.mul_le_mul_right j hj
  have h₇ : X≤j*(Y-X) := by
    rw [Nat.mul_succ] at h₅
    rw [Nat.mul_sub,mul_comm j X,mul_comm j Y]
    omega
  have h₈ : C*(j+1)≤U := by
    by_contra! h
    have h' := Nat.mul_le_mul_left X h
    rw [Nat.mul_succ,mul_left_comm X C] at h'
    have := Nat.mul_le_mul_left C h₅
    omega
  by_contra! hv
  rw [Nat.mul_succ] at h₈
  have h₉ : C*j≤V := by omega
  have h₁₀ : V*(Y-X)≤C*X+1 := by
    have := Nat.mul_le_mul_left X hv
    rw [mul_add,mul_comm X C] at this
    rw [Nat.mul_sub,mul_comm V Y,mul_comm V X]
    omega
  have h₁₁ := Nat.mul_le_mul_right (Y-X) h₉
  have h₁₂ : V=C*j := by
    by_contra! h
    have := Nat.mul_le_mul_right (Y-X) (show C*j+1≤V by omega)
    rw [Nat.succ_mul,mul_assoc] at this
    have := Nat.mul_le_mul_left C h₇
    omega
  have h₁₃ : V*(Y-X)=C*X := by
    rw [h₁₂,mul_assoc] at h₁₀ ⊢
    suffices j*(Y-X)=X by rw [this]
    by_contra! h
    have := Nat.mul_le_mul_left C (show X+1≤j*(Y-X) by omega)
    rw [Nat.mul_succ] at this
    omega
  have h₁₄ : U=V+C := by omega
  rw [h₁₄,mul_add,mul_comm X C] at hd
  rw [Nat.mul_sub,mul_comm V X,mul_comm V Y] at h₁₃
  have := Nat.mul_le_mul_right V (show X≤Y by omega)
  omega

structure Pair (n p q k l U V : ℕ) : Prop where
  bad : Bad n
  width : Width
  left : p.Prime
  right : q.Prime
  odd : 3≤p
  sep : p+2≤q
  low : n-1≤k*p
  high : k*p≤n
  low' : n-1≤l*q
  high' : l*q≤n
  index : k*p≠l*q
  terms : (a n=a p*U ∧ a (n-1)=a q*V) ∨ (a (n-1)=a p*U ∧ a n=a q*V)

theorem Pair.from_grid (h : Pair n p q k l U V)
    (hm : p≤ m*u) (hj : (m+1)*u≤q)
    (hc : 2≤C) (hs : C*a (m*((m+1)*u))≤a n) : V+C<U := by
  have h₁ := increasing (show p<p+1 by omega)
  have h₂ := increasing (show p+1<q by have := h.sep;omega)
  have h₃ := h.odd
  have h₄ : p≤a p := increasing.id_le _
  have h₅ := h.bad.2.2.2.2
  have h₆ := h.terms
  have h₇ : 0< m*u := by omega
  have h₈ := Nat.pos_of_mul_pos_right h₇
  have h₉ := Nat.pos_of_mul_pos_left h₇
  exact strict_gap (by omega : 2≤a p) (by omega : a p+2≤a q) hc
    (by omega : C*a (m*((m+1)*u))≤a p*U+1)
    (by omega : a q*V≤a p*U+1) (by omega) (Nat.mul_lt_mul_of_pos_right (by omega : m< m+1) h₉)
    (increasing.monotone hm) (increasing.monotone hj) (by positivity)
    (by rw [mul_left_comm];exact dvd_mul_left ..) (dvd_mul_left ..)

theorem Pair.far (h : Pair n p q k l U V)
    (ht : 2*p≤q) (hd : 5≤k-l) (hd' : k-l≤29) : V+(k-l)<U := by
  have h₀ := h.odd
  have h₁ := h.bad.2.2.2.2
  have h₂ := h.terms
  have h₃ := h.high
  have h₄ := h.low
  have h₅ := h.high'
  have h₆ := h.low'
  have h₇ : 2*a p≤a q := by
    have := Nat.mul_le_mul_right (a p) (mult_lower (by omega : 0<p) 2)
    rw [←mult_eq] at this
    exact this.trans (increasing.monotone ht)
  have h₈ : p≤a p := increasing.id_le p
  have h₉ : 2*V≤U := by
    by_contra! hh
    have := Nat.mul_le_mul_left (a p) hh
    rw [Nat.mul_succ,←mul_assoc,mul_comm (a p) 2] at this
    have := Nat.mul_le_mul_right V h₇
    omega
  have h₁₀ : 2*l≤k := by
    have := Nat.mul_le_mul_left l ht
    rw [←mul_assoc,mul_comm l 2] at this
    by_contra! hh
    have := Nat.mul_le_mul_right p hh
    rw [Nat.succ_mul] at this
    omega
  have h₁₁ : 4*p≤n := (Nat.mul_le_mul_right _ (by omega : 4≤k)).trans h₃
  have h₁₂ : 21≤U := by
    have := large_grid h₁₁ h.bad
    by_contra! hh
    have := Nat.mul_le_mul_right (a p) hh
    rw [Nat.succ_mul,mul_comm U] at this
    omega
  by_cases hh : k-l≤10
  · omega
  by_cases hh' : k-l≥21
  · have h₁₃ : 12*p≤n := (Nat.mul_le_mul_right _ (by omega : 12≤k)).trans h₃
    have h₁₄ : 60≤U := by
      have := large_grid (by omega : 4*(3*p)≤n) h.bad
      have := triple (by omega : 0<p)
      by_contra! hu
      have := Nat.mul_le_mul_right (a p) hu
      rw [Nat.succ_mul,mul_comm U] at this
      omega
    omega
  have h₁₃ : 8*p≤n := (Nat.mul_le_mul_right _ (by omega : 8≤k)).trans h₃
  have h₁₄ : 42≤U := by
    have := larger_grid h₁₃ h.bad h.left.pos
    by_contra! hu
    have := Nat.mul_le_mul_right (a p) hu
    rw [Nat.succ_mul,mul_comm U] at this
    omega
  omega

theorem Pair.nine (h : Pair n p q k l U V) (hd : 9≤k-l) (hd' : k-l≤29) :
    V+(k-l)<U := by
  by_cases hx : 2*p≤q
  · exact h.far hx (by omega) hd'
  have hp := h.odd
  have hq := h.sep
  have h₀ := h.high
  have h₁ := h.low'
  by_cases hz : 21≤k-l
  · obtain ⟨m,u,hm,hj,h₂⟩ := short_grid (by omega : 2≤p) (by omega : p<q)
      h.bad h.low (by omega : k*p≤l*q+1) (by omega) (by decide : 0<8) (by decide)
      (by omega) (by omega)
    have h₃ : 8*(m*((m+1)*u))≤n := by
      rw [←mul_assoc]
      exact (Nat.mul_le_mul h₂ hj).trans h.high'
    have h₄ : 0< m*u := by omega
    have h₅ := Nat.pos_of_mul_pos_right h₄
    have h₆ := Nat.pos_of_mul_pos_left h₄
    have := h.from_grid hm hj (by decide : 2≤42) (larger_grid h₃ h.bad (by positivity))
    omega
  obtain ⟨m,u,hm,hj,h₂⟩ := short_grid (by omega : 2≤p) (by omega : p<q)
    h.bad h.low (by omega : k*p≤l*q+1) (by omega) (by decide : 0<4) (by decide)
    (by omega) (by omega)
  have h₃ : 4*(m*((m+1)*u))≤n := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul h₂ hj).trans h.high'
  have := h.from_grid hm hj (by decide : 2≤21) (large_grid h₃ h.bad)
  omega

theorem Pair.five (h : Pair n p q k l U V) (hd : 5≤k-l) (hd' : k-l≤29) :
    V+(k-l)≤U := by
  by_cases hx : 2*p≤q
  · exact (h.far hx hd hd').le
  by_cases hn : 9≤k-l
  · exact (h.nine hn hd').le
  have hp := h.odd
  have hq := h.sep
  have h₀ := h.high
  have h₁ := h.low'
  obtain ⟨m,u,hm,hj,h₂⟩ := fit_five (by omega : 2≤p) (by omega : p<q)
    h.bad h.low (by omega : k*p≤l*q+1) (by omega) hd hd'
  have h₃ : 12*(m*((m+1)*u))≤5*n := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul h₂ hj).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ h.high')
  have := h.from_grid hm hj (by decide : 2≤6) (six h₃ h.bad h.width).le
  have h₄ := h.left.eq_two_or_odd.resolve_left (by omega)
  have h₅ := h.right.eq_two_or_odd.resolve_left (by omega)
  have h₆ := h.low
  have h₇ := h.high'
  have h₈ := h.index
  have hp' : k*p%2=k%2 := by rw [Nat.mul_mod,h₄,mul_one,Nat.mod_mod]
  have hq' : l*q%2=l%2 := by rw [Nat.mul_mod,h₅,mul_one,Nat.mod_mod]
  omega

end A211384Dyn19.Uniform
#print axioms A211384Dyn19.Uniform.Pair.five
