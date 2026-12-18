import A211384Track20WidthReduce

/-!
# Preserving the doubling quotient on the shortened interval
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19 A211384Direct20
variable {l V s : ℕ}

theorem ExactWidth.retain (f : ExactWidth n l V (s*d)) (he : ¬Decrease n)
    (hs : 0< s) (ho : ¬2∣s) (hd : 2≤d) (hf : ∀ r, r.Prime → r∣s → r∣l+1) :
    ExactWidth n l V d ∧
    ∀ r, r∣l ∨ r∣l+1 → mult r d=mult r (s*d) := by
  have g := f.remove he hs ho hd hf
  have ht := f.top
  have hl := f.height
  have ht' := (Nat.mul_le_mul_right (s*d) (Nat.le_mul_of_pos_left (l+1)
    (by omega : 0<l))).trans_lt ht
  refine ⟨g,?_⟩
  rintro r (hr|hr)
  · exact equal_subrow he hd hs ho (by omega : 0<l)
      ((Nat.mul_le_mul_right (s*d) (Nat.le_succ l)).trans_lt ht')
      (g.low.trans f.low.symm) hr
  exact equal_subrow he hd hs ho (by omega : 0<l+1) ht'
    (g.high.trans f.high.symm) hr

theorem binary_strict_cap (hl : 2≤d) (hu : d≤105104) : mult 2 d<2^122 := by
  have h : a (2*d)≤(2^122-1)*a d := upperRows_sound
    (xs:=[7559,26162,44369,56489,71609,89099,105104]) (by decide +kernel) hl hu
  rw [mult_eq] at h
  have := Nat.le_of_mul_le_mul_right h (pos _ (by omega))
  omega

theorem reduced_width (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=s*d) (ho : ¬2∣s) (hf : ∀ r, r.Prime → r∣s → r∣l+1) :
    105105≤d ∧ 2^122≤ mult 2 d ∧ ExactWidth n l V d ∧
      (∀ r, r∣l ∨ r∣l+1 → mult r d=mult r (q-p)) ∧
      a (l*d)+a d=a ((l+1)*d) := by
  have hp := h.odd
  have hq := h.order
  have hi := h.left.eq_two_or_odd
  have hj := h.right.eq_two_or_odd
  have hs := Nat.pos_of_mul_pos_right (by omega : 0< s*d)
  have hd := Nat.pos_of_mul_pos_left (by omega : 0< s*d)
  have hd' : 2∣d := (Nat.prime_two.dvd_mul.mp (by omega : 2∣s*d)).resolve_left ho
  have f := width_start h he
  have hx := (long_gap h he).2.1
  rw [ht] at f hx ⊢
  obtain ⟨g,hg⟩ := f.retain he hs ho (by omega) hf
  rw [←hg 2 (by omega)] at hx
  refine ⟨le_of_not_gt (fun hh => hx.not_gt (binary_strict_cap (by omega) (by omega))),
    hx,g,hg,?_⟩
  rw [mult_eq l,mult_eq (l+1),g.low,g.high,add_mul,one_mul]

end A211384Track20
#print axioms A211384Track20.ExactWidth.retain
#print axioms A211384Track20.binary_strict_cap
#print axioms A211384Track20.reduced_width
