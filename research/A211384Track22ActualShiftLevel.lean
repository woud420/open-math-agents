import A211384Track22ActualShiftPrimeCost

/-!
# A separate large crossing for every sufficiently large divisor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def WindowHit (p z y i : ℕ) : Prop :=
  z < i ∧ i ≤ y ∧ y < i+(if p=2 then 2 else 1)*z ∧
  Exit p y (Q p z) i ∧ ¬i.Prime ∧ a z < a i-a (i-1) ∧ a z < modulus i

theorem wide_window (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ z) (hq : z < q)
    (hd : x ∣ z) (hl : (p+2)*z ≤ q*x) :
    ∃ i, WindowHit p z (q*x) i := by
  have hp := h.pair.left.large
  have hz := h.base
  have hh := wide_divisor h hw ho hq hd
  have he := Nat.le_of_dvd (by omega : 0 < z) hd
  have ht := Nat.mul_le_mul_left q he
  have hb : Prior (p*(q*x)) := by
    intro a b t hr hs hf
    apply h.before a b t hr hs
    rw [Nat.mul_assoc p q]
    exact hf.trans_le (Nat.mul_le_mul_left _ ht)
  rw [Nat.add_mul] at hl
  have hh' := Nat.mul_le_mul_right z hp
  obtain ⟨i,hi,g⟩ := exists_exit hz (by omega : z ≤ q*x) le_rfl hh
  have hj := g.bound hb h.pair.left hz le_rfl (by omega)
  have hk := shifted_cost (by omega : 0 < p) (by omega : 3 ≤ i)
    g.high (g.low _ le_rfl g.upto)
    (by split at hj <;> omega : p*z ≤ i) le_rfl
  refine ⟨i,hi,g.upto,hj,g,?_,hk⟩
  intro hs
  have := prime_step (prime_iff.mpr hs) (by omega)
  have := positive (show 0 < z by omega)
  omega

theorem ordered_windows (ho : p ≠ 2 ∨ ¬2 ∣ z) (hq : z < q)
    (hx : x ∣ z) (hy : y ∣ z) (hxy : x < y)
    (hi : WindowHit p z (q*x) i) (hj : WindowHit p z (q*y) j) : i < j := by
  have hh := hi.2.1
  have hf := hj.2.2.1
  split at hf
  · rename_i hp
    have hg := ho.resolve_left (by omega)
    have ha : ¬2 ∣ x := fun h => hg (Nat.dvd_trans h hx)
    have hb : ¬2 ∣ y := fun h => hg (Nat.dvd_trans h hy)
    have ht := Nat.mul_le_mul_left q (show x+2 ≤ y by omega)
    rw [Nat.mul_add,Nat.mul_comm q 2] at ht
    omega
  have ht := Nat.mul_le_mul_left q (show x+1 ≤ y by omega)
  rw [Nat.mul_add,Nat.mul_one] at ht
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.wide_window
#print axioms A211384Rounding.LastFall.ordered_windows
