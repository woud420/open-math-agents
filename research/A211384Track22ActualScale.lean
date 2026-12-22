import A211384Track22FiniteStrict
import A211384Track22Row
import Mathlib.Data.Nat.Prime.Basic

/-!
# The final crossing of a quotient threshold
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- After index i−1 the row stays strictly below c through y. -/
structure Exit (p y c i : ℕ) : Prop where
  pos : 1 < i
  upto : i ≤ y
  high : c ≤ Q p (i-1)
  low : ∀ t, i ≤ t → t ≤ y → Q p t < c

theorem exists_exit (hz : 1 < z) (hy : z ≤ y)
    (hu : c ≤ Q p z) (hv : Q p y < c) :
    ∃ i, z < i ∧ Exit p y c i := by
  let f := fun t => c ≤ Q p t
  let m := Nat.findGreatest f y
  have hm : f m := Nat.findGreatest_spec hy (show f z from hu)
  have hl : m ≤ y := Nat.findGreatest_le _
  have hx (t : ℕ) (h : m < t) (ht : t ≤ y) : Q p t < c :=
    Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P:=f) h ht)
  have h₁ : z ≤ m := Nat.le_of_not_lt fun h => (hx z h hy).not_ge hu
  have h₂ : m ≠ y := fun h => hv.not_ge (show f y by rw [←h]; exact hm)
  exact ⟨m+1, by omega, by constructor <;> first | omega | exact hm | exact hx⟩

theorem Exit.unique (h : Exit p y c i) (g : Exit p y c j) : i=j := by
  have hi := h.pos
  have hj := g.pos
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim ((h.low (j-1) (by omega) ((Nat.sub_le ..).trans g.upto)).not_ge g.high)
  · exact l
  exact False.elim ((g.low (i-1) (by omega) ((Nat.sub_le ..).trans h.upto)).not_ge h.high)

theorem Exit.ordered (h : Exit p y c i) (g : Exit p y b j) (hc : b ≤ c) : i ≤ j := by
  have hi := h.pos
  exact Nat.le_of_not_lt fun l =>
    (g.low (i-1) (by omega) ((Nat.sub_le ..).trans h.upto)).not_ge (hc.trans h.high)

theorem Exit.project (h : Exit p y c i) (hb : Prior (p*y)) (hp : IsPrime p)
    (hx : 1 < x) (hu : 0 < u) (ho : p ≠ 2 ∨ ¬ 2 ∣ u)
    (hl : i ≤ u*x) (hr : u*x < y) : Q p x < c := by
  have h₁ := hp.large
  exact Nat.lt_of_le_of_lt (hb.scale hp hx hu ho
    (Nat.mul_lt_mul_of_pos_left hr (by omega))) (h.low _ hl hr.le)

theorem Exit.barrier (h : Exit p y c i) (hb : Prior (p*y)) (hp : IsPrime p)
    (hx : 1 < x) (hu : 0 < u) (ho : p ≠ 2 ∨ ¬ 2 ∣ u)
    (he : c ≤ Q p x) (hr : u*x < y) : u*x < i :=
  Nat.lt_of_not_ge fun hl => (h.project hb hp hx hu ho hl hr).not_ge he

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.exists_exit
#print axioms A211384Rounding.LastFall.Exit.unique
#print axioms A211384Rounding.LastFall.Exit.ordered
#print axioms A211384Rounding.LastFall.Exit.project
#print axioms A211384Rounding.LastFall.Exit.barrier
