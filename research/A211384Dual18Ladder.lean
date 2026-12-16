import A211384Dual18Result

/-!
# Cyclic inequalities at three prime exponents
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
variable {d p q r x y v t : ℕ} {S : Finset ℕ}

def val (x r : ℕ) := (a x).factorization r

theorem Family.weak (h : Family d t S) (hp : p∈S) (hq : q∈S)
    (hr : r.Prime) (hu : r∣mult 2 (d/p)) (hg : ¬r∣gain (d/p) (d/q)) :
    val (d/q) r ≤ val (d/p) r :=
  le_of_not_gt (fun hlt => hg (h.grow hp hq hr hu hlt))

structure Ladder (x y v : ℕ) : Prop where
  two : val y 2 ≤ val x 2 ∧ val x 2 < val v 2
  three : val x 3 ≤ val v 3 ∧ val v 3 < val y 3
  five : val v 5 ≤ val y 5 ∧ val y 5 < val x 5
  qx : mult 2 x=4
  qy : mult 2 y=5
  qv : mult 2 v=6

theorem Six.ladder (h : Six d S) :
    ∃ p∈S, ∃ q∈S, ∃ r∈S, p≠q ∧ p≠r ∧ q≠r ∧ Ladder (d/p) (d/q) (d/r) := by
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr,hx,hy,hv,ht,hu,hw,h₀,h₁,h₂⟩ := h.mandatory
  have h₃ := h.toFamily.weak hp hq Nat.prime_two (by omega) (by omega)
  have h₄ := h.toFamily.lt_top hw hp Nat.prime_two (by rw [need,hx];decide)
  have h₅ := h.toFamily.weak hr hp Nat.prime_three (by omega)
    (by rw [gain_symm,h₁];decide)
  have h₆ := h.toFamily.lt_top hu hr Nat.prime_three (by rw [need,hv];decide)
  have h₇ := h.toFamily.weak hq hr (by decide : Nat.Prime 5) (by omega) (by omega)
  have h₈ := h.toFamily.lt_top ht hq (by decide : Nat.Prime 5) (by rw [need,hy];decide)
  exact ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr,⟨h₃,h₄⟩,⟨h₅,h₆⟩,⟨h₇,h₈⟩,hx,hy,hv⟩

theorem Ladder.three_dvd (h : Ladder x y v) (hx : 0<x) (hv : 0<v) : 3∣a v := by
  have h₀ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 x))
  rw [mult_eq 2 x,h.qx] at h₀
  have h₁ := (Nat.prime_three.pow_dvd_iff_le_factorization (k:=1) (pos _ hx).ne').mp (by omega)
  exact (Nat.prime_three.pow_dvd_iff_le_factorization (k:=1) (pos _ hv).ne').mpr
    (h₁.trans h.three.1)

theorem Ladder.eight_dvd (h : Ladder x y v) (hx : 0<x) (hy : 0<y) (hv : 0<v)
    (ht : 3∣x ∨ 3∣y) : 8∣a v := by
  have h₀ (z : ℕ) (hz : 0<z) (he : 3∣z) : 2≤val z 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (pos _ hz).ne').mp
      ((show 4∣a 3 by decide).trans (term_dvd he))
  have h₁ : 2≤val x 2 := ht.elim (h₀ x hx) (fun hh => (h₀ y hy hh).trans h.two.1)
  have h₂ : 3≤val v 2 := Nat.succ_le_of_lt (h₁.trans_lt h.two.2)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (k:=3) (pos _ hv).ne').mpr h₂

end A211384Dual18
#print axioms A211384Dual18.Six.ladder
#print axioms A211384Dual18.Ladder.eight_dvd
