import A211384GreedyBackOrder

/-!
# One split suffices to reject arbitrarily many candidate values
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem rewind_all {n i : ℕ} {I : Bounds} (hi : 26≤ i) (hn : i < n)
    (hl : M (n-1)∣I.lo-1) (hh : M (n-1)∣I.hi-1)
    (hm : a (n-1)+1 < I.lo ∨ I.hi ≤ a (n-1)) : rejects i n I (n-1-i) := by
  have h := recover_order (I:=I) (show 25+(n-1-i)<n by omega) hl hh
  rw [show n-1-(n-1-i)=i by omega] at h
  refine ⟨by omega,?_⟩
  rw [show n-1-(n-1-i)=i by omega,forward]
  simp only [Nat.sub_self,cost,add_zero,disjoint]
  exact .inr (hm.elim (fun h' => .inr (h.2.2.1 h')) (fun h' => .inl (h.2.2.2 h')))

theorem meets_prev {n x : ℕ} (hx : meets n x) : M (n-1)∣x-1 := by
  by_cases h : 1≤x
  · exact (Nat.modEq_iff_dvd' h).mp hx.2.symm
  rw [show x-1=0 by omega];simp

theorem next_meets {n x : ℕ} (hx : meets n x) : meets n (x+period n) := by
  refine ⟨dvd_add hx.1 (dvd_mul_right ..),?_⟩
  have h : period n ≡ 0 [MOD M (n-1)] := (dvd_mul_left (M (n-1)) (M n)).modEq_zero_nat
  simpa using hx.2.add h

theorem one_split {n i l h x : ℕ} (hi : 26≤ i) (hn : i < n)
    (hl : meets n l) (hh : meets n h) (hx : meets n x)
    (h₀ : x≤a (n-1)) (h₁ : a (n-1)+1<x+period n) :
    Checked i n ⟨l,h⟩ := by
  apply Checked.split hx
  · exact .rejected (rewind_all hi hn (meets_prev hl) (meets_prev hx) (.inr h₀))
  exact .rejected (rewind_all hi hn (meets_prev (next_meets hx)) (meets_prev hh) (.inl h₁))

theorem one_cut_descent {n i x : ℕ} (hi : 26≤ i) (hn : i < n)
    (hu : Bad n) (hx : meets n x)
    {t u : ℕ} (h₀ : rejects i n ⟨0,x⟩ t)
    (h₁ : rejects i n ⟨x+period n,(initial_window i n).hi⟩ u) :
    Earlier n := by
  by_contra hm
  have h₂ := (initial_sound hu hi hn hm).2
  exact hm (checked_descent (I:=⟨0,(initial_window i n).hi⟩) hi hn hu ⟨Nat.zero_le _,h₂⟩
    (.split hx (.rejected h₀) (.rejected h₁)))

#print axioms one_split
#print axioms one_cut_descent
end A211384Greedy
