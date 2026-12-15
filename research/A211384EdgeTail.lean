import A211384EdgeRatio

/-!
# Nonincreasing doubling quotient in the final part of the interval

After three halves of the second prime past m, the available growth
is less than nine eighths. A doubling quotient no greater than eight
cannot increase on this interval.
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000

variable {m r s t u N i j : ℕ}

theorem tail_facts (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N)
    (hr : r.Prime) (hs : s.Prime) (hl : m<r) (hj : r<s)
    (h₁ : 3*s≤2*i) (h₂ : i≤2*m-1) :
    28*a m<3*a (2*i) ∧ 2*a (2*i)<21*a m ∧
      3 ≤ mult 2 i ∧ mult 2 i≤8 := by
  have h₃ := (pre_six hm ha hw ht hn he hr hs hl hj (by omega)).2.2.2.2
  have h₄ := (six_at_prime hm ha hw ht hn he hs (by omega) (by omega)).2.1
  have h₅ := increasing.monotone h₁
  have h₆ := increasing.monotone (Nat.mul_le_mul_left 2 h₂)
  have h₇ := increasing.monotone h₂
  have h₈ := increasing (show s< i by omega)
  rw [mult_eq 3 s,h₃] at h₅
  rw [mult_eq 2 (2*m-1),hw] at h₆
  rw [mult_eq 2 m,ht] at ha
  refine ⟨by omega,by omega,?_,?_⟩
  · by_contra! h
    have h' := Nat.mul_le_mul_right (a i) (show mult 2 i≤2 by omega)
    rw [←mult_eq] at h'
    omega
  by_contra! h
  have h' := Nat.mul_le_mul_right (a i) (show 9 ≤ mult 2 i by omega)
  rw [←mult_eq] at h'
  omega

theorem tail_anti (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N)
    (hr : r.Prime) (hs : s.Prime) (hl : m<r) (hj : r<s)
    (h₁ : 3*s≤2*i) (h₂ : i≤j) (h₃ : j≤2*m-1) :
    mult 2 j≤ mult 2 i := by
  obtain ⟨h₄,_,_,h₅⟩ := tail_facts hm ha hw ht hn he hr hs hl hj h₁ (h₂.trans h₃)
  have h₆ := (tail_facts hm ha hw ht hn he hr hs hl hj (by omega) h₃).2.1
  by_contra! h
  have h₇ := Nat.mul_le_mul_right (a i) h₅
  have h₈ := Nat.mul_le_mul (show mult 2 i+1≤ mult 2 j by omega) (increasing.monotone h₂)
  rw [←mult_eq] at h₇
  rw [add_mul,one_mul,←mult_eq,←mult_eq] at h₈
  omega

theorem tail_regular (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N)
    (hr : r.Prime) (hs : s.Prime) (hp : t.Prime)
    (hl : m<r) (hj : r<s) (hu : s<t) (hb : 3*t≤4*m-2)
    (heq : 2*u=3*t-1) :
    mult 2 u< mult 2 (u-1) ∨
      (mult 2 u=3 ∧ a u=a (u-1)+2 ∧ ¬u.Prime) ∨
      ((mult 2 u=3 ∨ mult 2 u=6) ∧ u.Prime ∧ a u=a (u-1)+1) := by
  have h₀ := tail_anti hm ha hw ht hn he hr hs hl hj (i:=u-1) (j:=u)
    (by omega) (by omega) (by omega)
  rcases lt_or_eq_of_le h₀ with h|h
  · exact .inl h
  obtain ⟨h₁,h₂,h₃,_⟩ := ratio_bounds hm ha hw ht hn he hr hs hp hl hj hu hb heq
  have h₄ := (stable_prime hm ha hw ht hn he hr hs hp hl hj hu hb).2.2.1
  have h₅ := mult_eq 2 (u-1)
  rw [←h,show 2*(u-1)=3*(t-1) by omega,mult_eq 3 (t-1),h₄] at h₅
  have hd : 5000000<2*m := lt_of_not_ge fun h => no_edge (by omega) h ha
  have h₆ : a u=a (u-1)+1 → u.Prime := by
    intro hh
    by_contra hh'
    exact he ⟨u,by omega,by omega,hh',by omega,by omega,hh⟩
  have h₇ : u.Prime → a u=a (u-1)+1 := OMA.A211384.prime_increment u (by omega)
  by_cases hz : u.Prime
  · refine .inr (.inr ⟨?_,hz,h₇ hz⟩)
    have := h₇ hz
    interval_cases mult 2 u <;> omega
  refine .inr (.inl ⟨?_,?_,hz⟩) <;> have := mt h₆ hz <;> interval_cases mult 2 u <;> omega

#print axioms tail_facts
#print axioms tail_anti
#print axioms tail_regular
end A211384Edge
