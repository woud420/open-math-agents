import A211384Track22RecoverPowerGate

/-!
# A common small prime occurs in many selected falls unless a third factor occurs
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {m : ℕ}

structure PrimeFalls (z t r : ℕ) (S : Finset ℕ) : Prop where
  prime : r.Prime
  indices : S ⊆ paidFalls z t
  split : ∀ i ∈ S, ∃ s, s.Prime ∧ r < s ∧ i=r*s ∧ Q r (s-1)<Q r s

theorem paid_fiber {R : ℕ} (h : FirstTie n z x y) (hg : PowerGate z m)
    (hl : 2*t ≤ 3*z) (he : ∀ i ∈ paidFalls z t, ¬ShiftTriple i)
    (hc : 3*2^m*R < #(paidFalls z t)) :
    ∃ r S, r < 3*2^m ∧ PrimeFalls z t r S ∧ R < #S := by
  have hx (i) (hi : i ∈ paidFalls z t) : ∃ r, r ∈ range (3*2^m) ∧ r.Prime ∧
      ∃ s, s.Prime ∧ r < s ∧ i=r*s ∧ Q r (s-1)<Q r s := by
    have hh := mem_paid.mp hi
    obtain ⟨r,s,hr,hs,ha,hb,hd⟩ := hh.primes h.base (he i hi)
    exact ⟨r,mem_range.mpr (hh.fixed h hg hl hr hs hb ha.le),hr,s,hs,ha,hb,hd⟩
  choose! f hf using hx
  obtain ⟨S,hs,hc',hd⟩ := step_fiber f (fun i hi => (hf i hi).1) (by rw [card_range];exact hc)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hc')
  have hi' := hf i (hs hi)
  refine ⟨f i,S,mem_range.mp hi'.1,⟨hi'.2.1,hs,?_⟩,hc'⟩
  intro j hj
  rw [hd i hi j hj]
  exact (hf j (hs hj)).2.2

theorem PowerGate.earlier (hg : PowerGate z m) (hb : (2*z+2)/3 ≤ b) :
    abovePower b := by
  have ht : 2 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by have := hg.enough;omega : 1 ≤ m)
  exact hg.high.up ((Nat.div_le_div_left ht (by decide : 0 < 2)).trans (by omega))

theorem FirstTie.paid_fiber (h : FirstTie n z (2*z) (3*q)) (hg : PowerGate z m)
    (hp : q.Prime) (hz : 8838*8838 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hb : (2*z+2)/3 ≤ b) (hl : 4*b ≤ 3*z)
    (he : ∀ i ∈ paidFalls z (2*b), ¬ShiftTriple i) :
    ∃ r S, r < 3*2^m ∧ PrimeFalls z (2*b) r S ∧
      Q 2 b < 144*(3*2^m*#S) ∧ b < (144*(3*2^m*#S))^4352 := by
  have hn := h.floor
  have hv := h.jump_rest hp hz hu hd (by omega : 2*((2*z+2)/3) ≤ 2*b) (by omega)
  have hm := paid_mass (by omega) (by omega) hv
  have hc := h.paid_count hl hm he
  have hf := h.polynomial (hg.earlier hb) (by omega)
  let R := Q 2 b/(144*(3*2^m))
  have ht : 3*2^m*R < #(paidFalls z (2*b)) := by
    have hh := Nat.mul_div_le (Q 2 b) (144*(3*2^m))
    rw [Nat.mul_assoc 144] at hh
    exact Nat.lt_of_mul_lt_mul_left (hh.trans_lt hc)
  obtain ⟨r,S,hr,hs,hk⟩ := A211384Rounding.LastFall.paid_fiber h hg (by omega) he ht
  have hj : Q 2 b < 144*(3*2^m*#S) :=
    ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 144*(3*2^m))).mp hk).trans_eq
      (by ac_rfl)
  have htake {c d e b : ℕ} (hv : b < c^e) (hh : c < d) : b < d^e :=
    hv.trans_le (Nat.pow_le_pow_left hh.le e)
  exact ⟨r,S,hr,hs,hj,htake hf hj⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.paid_fiber
#print axioms A211384Rounding.LastFall.PowerGate.earlier
#print axioms A211384Rounding.LastFall.FirstTie.paid_fiber
