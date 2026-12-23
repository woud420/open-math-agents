import A211384Track22ActualRecoverPrime

/-!
# A recovery within two base lengths of a projected low value
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem recover_right (h : Peak p q z)
    (hx : 0 < x) (hy : x+2*z ≤ q*z) (hl : Q p x ≤ b) (hb : b < Q p z) :
    ∃ i, x < i ∧ i < x+2*z ∧ Q p (i-1) ≤ b ∧ b < Q p i := by
  have hp := h.pair.left.large
  have hz := h.base
  obtain ⟨u,hu,ho,hu',hv⟩ := odd_above (show 0 < z by omega) hx
  have ht := h.before.scale h.pair.left hz hu (.inr ho)
    (by rw [Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have ha := hb.trans_le ht
  have hh : x < u*z := lt_of_le_of_ne hu' (fun e => by rw [e] at hl;omega)
  obtain ⟨i,hi,hk,hs⟩ := recovery hh hl ha
  exact ⟨i,hi,by omega,hs⟩

theorem prime_recovery (h : Peak 2 q z) (hw : Widest 2 q z)
    (hz : z.Prime) (hx : 5 ≤ z) (hq : 2*z ≤ q) :
    3 ∣ Q 2 q ∧ Q 2 q+3 ≤ Q 2 z ∧ Q 2 (q-1) ≤ Q 2 q ∧
      ∀ b : ℕ, Q 2 q ≤ b → b < Q 2 z →
      ∃ i, q < i ∧ i < q+2*z ∧ Q 2 (i-1) ≤ b ∧ b < Q 2 i := by
  have ho := odd_prime_not_even (prime_iff.mpr hz) (by omega)
  have hg := Nat.mul_le_mul_left q hx
  rw [Nat.mul_comm q 5] at hg
  have hh := wide_prime h hw (.inr ho) hq
  have hs := (odd_prime_binary hz (by omega)).2
  have hv := (odd_prime_binary (prime_iff.mp h.pair.right) (by omega)).2
  refine ⟨hv,by omega,hh.1,?_⟩
  intro b hl hb
  exact recover_right h (by omega : 0 < q) (by omega) hl hb

theorem prime_gain (hu : 3 ≤ i) (hi : i.Prime) (hb : 3 ∣ b)
    (hl : Q 2 (i-1) ≤ b) (hh : b < Q 2 i) :
    (b-Q 2 (i-1))*a (i-1)+b ≤ a (2*i-1)-a (2*i-2) := by
  have he := (odd_prime_binary hi hu).1
  have hv := recover_gain (by decide : 1 < 2) hu hl (by rwa [he]) hh
  rwa [interiorGain,show 2*(i-1)=2*i-2 by omega,
    show a i-a (i-1)=1 by have := prime_step (prime_iff.mpr hi) hu;omega,Nat.mul_one] at hv

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.recover_right
#print axioms A211384Rounding.LastFall.prime_recovery
#print axioms A211384Rounding.LastFall.prime_gain
