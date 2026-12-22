import A211384Track22ActualInside
import A211384Track22ActualNext

/-!
# A composite doubling crossing from small products and prime squares
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

structure Obstruction (n r t : ℕ) : Prop where
  summit : Summit n r
  cross : Boundary r t
  room : 2*r < n
  late : 1664 < t
  comp : ¬ t.Prime
  jump : 2^45 < a t - a (t-1)
  heavy : 2^46 < modulus t
  factors : ∀ p q, p.Prime → q.Prime → p ≤ q → p*q=t → p=2 ∨ p=3

theorem obstruction (hx : 257 ≤ x) (hy : 257 ≤ y) (hs : a (x*y) ≤ 2^56*a x*a y) :
    ∃ r t, Obstruction (x*y) r t := by
  have hn : 4096 ≤ x*y := le_trans (by decide : 4096 ≤ 257*257) (Nat.mul_le_mul hx hy)
  obtain ⟨r,g⟩ := summit_exists (by omega : 257 ≤ x*y)
  have hu := g.half hx hy hs
  obtain ⟨t,h⟩ := g.boundary hn hu.le
  have hl := h.half
  have hr := (g.large hn).2
  have hd := h.cost (by omega)
  have hj := h.minimum g hn hd.2
  refine ⟨r,t,g,h,hu,by omega,?_,by omega,h.minimum g hn hd.1,
    fun _ _ => h.semiprime g hn⟩
  intro hp
  have := prime_step (prime_iff.mpr hp) (by omega)
  omega

theorem obstruction_square (hp : p.Prime) (hl : 257 ≤ p)
    (hu : OMA.S_oeis_a211384.a (p^2)=OMA.S_oeis_a211384.a (p^2-1)+1)
    (hs : orbitBowScale p (p^2) ≤ 2^56) :
    ∃ r t, Obstruction (p^2) r t ∧ 2*t < p^2 ∧
      Q 2 t < Q 2 (t-1) ∧
      2^45 < OMA.S_oeis_a211384.a t - OMA.S_oeis_a211384.a (t-1) := by
  rw [←a_eq,←a_eq] at hu
  have hh := (square_price hp (by omega) hu).2.trans (Nat.mul_le_mul_right _ hs)
  rw [sq,sq,←Nat.mul_assoc] at hh
  obtain ⟨r,t,h⟩ := obstruction hl hl hh
  rw [sq]
  simp only [←a_eq]
  exact ⟨r,t,h,(Nat.mul_le_mul_left _ h.cross.upto).trans_lt h.room,h.cross.drop,h.jump⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.obstruction
#print axioms A211384Rounding.LastFall.obstruction_square
