import A211384Track21GcdReduce

/-!
# A decreasing row on every sufficiently short rescaled gap

When t=rd and 1<r<l, each a(i) for i∈[ld,(l+1)d] is larger
than the entire increase from a(lt) to a((l+1)t). Therefore none
of the quotients Q_r(i) can rise.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem aligned_antitone (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d) (hl : r<l)
    (hx : l*d≤x) (hy : y≤(l+1)*d) (hxy : x≤y) :
    mult r y≤ mult r x := by
  have h₀ := (aligned_subrow_bound h f he hb hd hr ht hl).1
  have h₁ := Nat.mul_lt_mul_of_pos_right h₀ (pos d (by omega))
  rw [mul_assoc,←mult_eq,←mult_eq,←ht] at h₁
  have h₂ := h₁.trans_le (increasing.monotone hx)
  have h₃ := increasing.monotone (Nat.mul_le_mul_left r hx)
  have h₄ := increasing.monotone (Nat.mul_le_mul_left r hy)
  rw [mul_left_comm,←ht,mult_eq l,f.left,mul_assoc] at h₃
  rw [mul_left_comm r (l+1),←ht,mult_eq (l+1),f.right,mul_assoc,Nat.succ_mul] at h₄
  by_contra! hh
  have h₅ := Nat.mul_le_mul hh (increasing.monotone hxy)
  rw [Nat.succ_mul,←mult_eq,←mult_eq] at h₅
  omega

theorem aligned_constant (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d) (hl : r<l)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d))
    (hx : l*d≤x) (hy : x≤(l+1)*d) :
    mult r x=B*mult r d := by
  have h₁ := ((aligned_reduce h f he hb hd hr ht).resolve_left h₀.not_gt).2.2.1
  exact (le_antisymm (aligned_antitone h f he hb hd hr ht hl le_rfl hy hx)
    (h₀.trans (aligned_antitone h f he hb hd hr ht hl hx le_rfl hy))).trans h₁

theorem aligned_prime_intersection (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d) (hl : r<l)
    (hx : l*d<x) (hy : x≤(l+1)*d) (hp : x.Prime)
    (hw : mult r (l*d)<a (l*d)) :
    a r∣mult r x ∧ mult r x=mult r (x-1) := by
  have h₀ := Nat.le_mul_of_pos_left d h.size
  have h₁ := aligned_antitone h f he hb hd hr ht hl
    (show l*d≤x-1 by omega) hy (by omega)
  have h₃ := aligned_antitone h f he hb hd hr ht hl
    (x:=l*d) le_rfl (show x-1≤(l+1)*d by omega) (by omega)
  have h₄ := h₃.trans_lt (hw.trans_le (increasing.monotone (show l*d≤x-1 by omega)))
  have h₅ : mult r (x-1)=mult r x := by
    apply le_antisymm _ h₁
    by_contra! hh
    have h₆ := Nat.mul_le_mul_right (a (x-1)) hh
    rw [Nat.succ_mul,←mult_eq] at h₆
    have h₇ := increasing (Nat.mul_lt_mul_of_pos_left (show x-1<x by omega) (show 0<r by omega))
    rw [mult_eq r x,OMA.A211384.prime_increment x (by omega) hp,mul_add,mul_one] at h₇
    omega
  exact ⟨scale_constant_dvd (by omega) hp h₅,h₅.symm⟩

end A211384Track20
#print axioms A211384Track20.aligned_antitone
#print axioms A211384Track20.aligned_constant
#print axioms A211384Track20.aligned_prime_intersection
