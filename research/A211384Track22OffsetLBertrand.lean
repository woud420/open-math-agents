import A211384Track22OffsetLClash
import Mathlib.NumberTheory.Bertrand

/-!
# Bertrand's postulate excludes every first decrease with two sufficiently large primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 600001 in
theorem OffsetFlat.impossible (h : OffsetFlat z w) (hn : Prior n)
    (hz : 24≤z) (hm : 6*z≤v) (hb : 10000000000≤v)
    (hw : 576*(5*v^300000*z)^5≤w) (hl : w*z<n) : False := by
  have hv := Nat.mul_pos (Nat.mul_pos (by decide : 0<2)
    (Nat.pow_pos (by omega : 0<v) (n:=300000))) (by omega : 0<z)
  obtain ⟨r,hr,ha,hc⟩ := Nat.exists_prime_lt_and_le_two_mul _ hv.ne'
  obtain ⟨h₁,h₂⟩ := Nat.prime_def.mp hr
  exact h.clash hn hz hm hb hw hl (p:=r) ⟨h₁,h₂⟩ ha hc

theorem Prior.offset_barrier (h : Prior (p*q*z)) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v)
    (hp : 4*v^600000≤p) (hq : 4*v^600000*(576*(5*v^300000*z)^5)≤q) (hu : 0<q) :
    Q p z < Q p (q*z) := by
  apply Nat.lt_of_not_ge
  intro hl
  obtain ⟨hf,hw⟩ := h.offset_rigid hz hm hb hp hq hu hl
  exact hf.impossible h hz hm hb (Nat.le_refl _) hw

theorem Peak.offset_barrier (h : Peak p q z) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v) :
    p < 4*v^600000 ∨ q < 4*v^600000*(576*(5*v^300000*z)^5) := by
  by_cases hp : 4*v^600000≤p
  · right
    apply Nat.lt_of_not_ge
    intro hq
    exact Nat.not_le_of_lt (h.before.offset_barrier hz hm hb hp hq
      (by have := h.pair.right.large;omega)) (Nat.le_of_lt h.loss)
  exact .inl (Nat.lt_of_not_ge hp)

end A211384Rounding
#print axioms A211384Rounding.OffsetFlat.impossible
#print axioms A211384Rounding.Prior.offset_barrier
#print axioms A211384Rounding.Peak.offset_barrier
