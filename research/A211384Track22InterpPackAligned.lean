import A211384Track22InterpPackThirtySeven

/-!
# When the predecessor of the odd prime divides the predecessor of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem pack_aligned (hz : 1<z) (hq : 3≤q) (hd : q-1∣z-1) :
    a (q-1)≤interior q z := by
  have hh := interior_aligned hz (by omega : 0<q-1)
    (Nat.dvd_trans hd (Nat.dvd_mul_left (z-1) q)) (by omega : 1*(q-1)<q)
  rwa [Nat.one_mul,Nat.one_mul,Nat.sub_self,Nat.add_zero] at hh

theorem Peak.pack_aligned (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hd : q-1∣z-1) :
    Q 2 q<Q 2 z ∧ (Q 2 z-Q 2 q)*a (q-1)<Q 2 q ∧
    a q≤Q 2 q ∧ a q^2≤a (2*q) ∧ interior q z=a (q-1) := by
  have ho := h.pair.odd
  have hq := h.pair.right.large
  have hi : 3≤q := by omega
  have hp := odd_prime_not_even h.pair.right hi
  have hh := Nat.dvd_trans (by omega : 2∣q-1) hd
  have hc : ¬IsPrime z := by
    intro ht
    have := h.step_strict (by omega) hb hs hf
    have := prime_step ht (by omega)
    have := positive (by omega : 0<z-1)
    omega
  have hl := h.prime_low hc (.inr (by omega)) (h.step_resets (by omega) hb hs hf).2.2
  obtain ⟨_,_,_,_,_,hw⟩ := (h.crossing (by omega)).exact_half hb hs hf (by omega) he
  have hg := A211384Rounding.pack_aligned (by omega : 1<z) hi hd
  have ht := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hg) hw
  have ha := prime_step h.pair.right hi
  rw [←quot 2 q,ha,Nat.mul_succ] at ht
  have hn : (Q 2 z-Q 2 q)*a (q-1)<Q 2 q := by
    have := q_pos (by decide : 0<2) (by omega : 0<q)
    rw [Nat.sub_mul]
    omega
  have hv := Nat.le_mul_of_pos_left (a (q-1)) (by omega : 0<Q 2 z-Q 2 q)
  have hu : a q≤Q 2 q := by omega
  refine ⟨hl,hn,hu,by rw [Nat.pow_two,←quot];exact Nat.mul_le_mul_right _ hu,?_⟩
  apply Nat.le_antisymm _ hg
  apply Nat.le_of_not_lt
  intro h₁
  rw [←quot 2 q] at hw
  exact Nat.not_le_of_lt hw (Nat.mul_le_mul (by omega) (by omega))

end A211384Rounding
#print axioms A211384Rounding.pack_aligned
#print axioms A211384Rounding.Peak.pack_aligned
