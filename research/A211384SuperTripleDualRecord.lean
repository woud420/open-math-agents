import A211384SuperTripleDualBands

/-!
# Counting quotient increases with a running maximum

A prime t≥3 has a doubling quotient divisible by three. When this
quotient increases at t, either a new maximum consumes another multiple
of three, or the entire doubled sequence gains a multiplicative factor
at least b/(b−1), with b the previous maximum. Carry both the original
and doubled sequence along to allow the maximum to change.
-/

namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter Finset
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {b i j x y p r C : ℕ}

theorem two_floor (hx : 0<x) : 2≤Q 2 x := by
  have h := increasing (show x<2*x by omega)
  by_contra! hh
  have h₁ := Nat.mul_le_mul_right (a x) (show Q 2 x ≤ 1 by omega)
  rw [mul_Q,one_mul] at h₁
  omega

theorem three_at (hp : p.Prime) (ht : 3≤p) : 3∣Q 2 p := by
  have h₀ := hp.eq_two_or_odd
  have h₁ : 3 ∣ a (p-1) := (show 3∣a 2 by decide).trans (term_dvd (by omega))
  have h₂ : 3 ∣ Q 2 p * a p := by
    rw [mul_Q]
    exact (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right ..))
  rcases Nat.prime_three.dvd_mul.mp h₂ with h|h
  · exact h
  rw [OMA.A211384.prime_increment p ht hp] at h
  omega

theorem one_step (hl : y<p) (hj : Q 2 (p-1) < Q 2 p) (hu : Q 2 p ≤ r) :
    r*a (2*y) ≤ (r-1)*a (2*p) := by
  have h₁ := Nat.mul_le_mul_left r (show Q 2 (p-1)+1 ≤ Q 2 p by omega)
  have h₂ : r*Q 2 (p-1) ≤ (r-1)*Q 2 p := by
    rw [mul_add,mul_one] at h₁
    rw [Nat.sub_mul,one_mul]
    omega
  have h₃ := Nat.mul_le_mul h₂ (increasing.monotone (Nat.sub_le p 1))
  rw [mul_assoc,mul_assoc, mul_Q,mul_Q] at h₃
  exact (Nat.mul_le_mul_left _ (increasing.monotone (by omega : 2*y ≤ 2*(p-1)))).trans h₃

def Accum (x y i : ℕ) : Prop :=
  ∃ b j, 2≤b ∧ i+Q 2 x/3 ≤ j+b/3 ∧
    ∀ r : ℕ, b≤r → r^j*a x ≤ (r-1)^j*a y ∧ b*(r^j*a x) ≤ (r-1)^j*a (2*y)

theorem Accum.start (hx : 0<x) : Accum x x 0 := by
  exact ⟨Q 2 x,0,two_floor hx,by omega,by simp only [pow_zero,one_mul,mul_Q,le_refl,implies_true,and_self]⟩

theorem Accum.extend (ha : Accum x y i) (hl : y ≤ p) : Accum x p i := by
  obtain ⟨b,j,hb,hj,he⟩ := ha
  refine ⟨b,j,hb,hj,fun r hr => ?_⟩
  exact ⟨(he r hr).1.trans (Nat.mul_le_mul_left _ (increasing.monotone hl)),
    (he r hr).2.trans (Nat.mul_le_mul_left _ (increasing.monotone (by omega : 2*y≤2*p)))⟩

theorem Accum.step (ha : Accum x y i) (hl : y<p) (hp : p.Prime) (ht : 3≤p)
    (hjump : Q 2 (p-1)<Q 2 p) : Accum x p (i+1) := by
  obtain ⟨b,j,hb,hj,he⟩ := ha
  rcases lt_or_ge b (Q 2 p) with h|h
  · have h₀ := three_at hp ht
    refine ⟨Q 2 p,j,by omega,by omega,fun r hr => ?_⟩
    have h₁ := (he r (h.le.trans hr)).1.trans
      (Nat.mul_le_mul_left _ (increasing.monotone hl.le))
    refine ⟨h₁,?_⟩
    rw [←mul_Q, mul_left_comm ((r-1)^j)]
    exact Nat.mul_le_mul_left _ h₁
  refine ⟨b,j+1,hb,by omega,fun r hr => ?_⟩
  have h₁ : b*(r^(j+1)*a x) ≤ (r-1)^(j+1)*a (2*p) := by
    calc
      _ = r*(b*(r^j*a x)) := by ring
      _ ≤ r*((r-1)^j*a (2*y)) := Nat.mul_le_mul_left _ (he r hr).2
      _ = (r-1)^j*(r*a (2*y)) := by ring
      _ ≤ (r-1)^j*((r-1)*a (2*p)) :=
        Nat.mul_le_mul_left _ (one_step hl hjump (h.trans hr))
      _ = _ := by ring
  refine ⟨?_,h₁⟩
  rw [←mul_Q, mul_left_comm ((r-1)^(j+1))] at h₁
  exact Nat.le_of_mul_le_mul_left (h₁.trans (Nat.mul_le_mul_right _ h)) (by omega)

theorem count (hx : 0<x) (hxy : x ≤ y) (S : Finset ℕ)
    (hs : ∀ p∈S, x<p ∧ p≤y ∧ p.Prime ∧ 3≤p ∧ Q 2 (p-1)<Q 2 p) :
    Accum x y S.card := by
  induction S using Finset.induction_on_max generalizing y with
  | empty => simpa only [card_empty] using (Accum.start hx).extend hxy
  | @insert p S hmax ih =>
    obtain ⟨hl,hu,hp,ht,hj⟩ := hs p (mem_insert_self ..)
    have h₁ := ih (y:=p-1) (by omega) (by
      intro q hq
      have := hmax q hq
      obtain ⟨ha,_,hb⟩ := hs q (mem_insert_of_mem hq)
      exact ⟨ha,by omega,hb⟩)
    rw [card_insert_of_notMem (fun h => (hmax p h).false)]
    exact (h₁.step (by omega) hp ht hj).extend hu

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.count
