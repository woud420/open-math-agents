import A211384Track22FiniteTieTotientGlobal
import A211384Track22FiniteSquareCollide

/-!
# Repeated amplification along an arbitrary sequence of small doubling quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- A chain of pairs of low quotients. Each pair transfers a square
of a preceding doubling quotient to the output index. -/
inductive TieBoost (n b d : Nat) : Nat → Nat → Prop
  | start : TieBoost n b d 0 d
  | step {u i j k : Nat} : TieBoost n b d k u → 10*u≤ i → 3*i≤j → 4*j<n →
      Q 2 i≤b → Q 2 j≤b → TieBoost n b d (k+1) (2*j)

theorem TieBoost.restrict (h : TieBoost n b d k x) (hu : u≤d) :
    ∃ y, y≤x ∧ TieBoost n b u k y := by
  induction h with
  | start => exact ⟨u,hu,.start⟩
  | step _ hi hj hn hb hc ih =>
    obtain ⟨y,hy,hu⟩ := ih
    exact ⟨_,le_rfl,.step hu (by omega) hj hn hb hc⟩

theorem TieBoost.amplify (h : TieBoost n b d k x) (hn : Prior n) (hd : 1<d) :
    1<x ∧ Q 2 d^(2^k)*b^2≤(b^2)^(2^k)*Q 2 x := by
  induction h with
  | start => simp [hd,Nat.mul_comm]
  | @step u i j k _ hi hj ht hb hc ih =>
    have hv := hn.two_centers ih.1 hi hj ht hb hc
    rw [←Nat.pow_two,←Nat.pow_two] at hv
    have he := Nat.pow_le_pow_left ih.2 2
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_pow ((b^2)^(2^k)),←Nat.pow_mul (b^2),
      Nat.pow_two (b^2),←Nat.mul_assoc] at he
    have hp := q_pos (by decide : 0<2) (by omega : 0< i)
    refine ⟨by omega, Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by omega : 0<b) (n:=2))⟩
    rw [Nat.pow_succ]
    apply Nat.le_trans he
    rw [Nat.mul_assoc _ (Q 2 (2*j)),Nat.mul_comm (Q 2 (2*j))]
    exact Nat.mul_le_mul_left _ hv

end A211384Rounding
#print axioms A211384Rounding.TieBoost.restrict
#print axioms A211384Rounding.TieBoost.amplify
