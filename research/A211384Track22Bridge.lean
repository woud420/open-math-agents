import A211384Track22Change
import OMAStatements.S_oeis_a211384

/-!
# Agreement with the OMA statement and its primality predicate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem terms_eq (s : ℕ) : terms s=OMA.S_oeis_a211384.terms s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [terms,OMA.S_oeis_a211384.terms,ih]

theorem a_eq (n : ℕ) : a n=OMA.S_oeis_a211384.a n := by
  rw [a,OMA.S_oeis_a211384.a,terms_eq]

theorem prime_iff : IsPrime p ↔ Nat.Prime p := by
  rw [Nat.prime_def]
  exact ⟨fun h => ⟨h.large,h.factors⟩,fun h => ⟨h.1,h.2⟩⟩

theorem prior_iff : ¬Prior n ↔ ∃ p q z : ℕ, p.Prime ∧ q.Prime ∧ (p≠2 ∨ q≠2) ∧
    1<z ∧ p*q*z<n ∧
    OMA.S_oeis_a211384.a (p*(q*z))/OMA.S_oeis_a211384.a (q*z) <
      OMA.S_oeis_a211384.a (p*z)/OMA.S_oeis_a211384.a z := by
  simp only [←a_eq,←prime_iff]
  constructor
  · intro h
    obtain ⟨p,q,z,hp,hl⟩ := peak_exists h
    exact ⟨p,q,z,hp.pair.left,hp.pair.right,hp.pair.odd,hp.base,hl,hp.loss⟩
  rintro ⟨p,q,z,hp,hq,ho,hz,hl,hd⟩ h
  exact Nat.not_lt_of_le (h p q z ⟨hp,hq,ho⟩ hz hl) hd

theorem composite_from_failure (h : Peak p q z) (hi : 26≤i) (hl : i≤z)
    (hc : ¬Nat.Prime i) (hd : d∣a i) (hf : ¬(test p q z).fits (proposal a i d z)) :
    ∃ j, j<p*q*z ∧ 1<j ∧ ¬Nat.Prime j ∧ j≠10 ∧ j≠25 ∧
      OMA.S_oeis_a211384.a j=OMA.S_oeis_a211384.a (j-1)+1 := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have ht := lt_index (Nat.lt_of_lt_of_le hp (Nat.le_mul_of_pos_right p (by omega : 0<q)))
    (by omega : 0<z)
  have hw := (h.crossing (by omega)).witness (by omega) hl hd hf
  exact ⟨i,by omega,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq];exact hw.2.1⟩

end A211384Rounding
#print axioms A211384Rounding.terms_eq
#print axioms A211384Rounding.a_eq
#print axioms A211384Rounding.prime_iff
#print axioms A211384Rounding.prior_iff
#print axioms A211384Rounding.composite_from_failure
