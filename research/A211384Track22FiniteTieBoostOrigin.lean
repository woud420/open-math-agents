import A211384Track22FiniteTieBoostFresh

/-!
# A simultaneous jump and multiplier obstruction at the first changed divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieColumn (q z i : Nat) :=
  1< i ∧ i<z ∧ i∣z ∧ Q i (q-1)<Q i q ∧
  (∀ j, 0<j → j< i → j∣i → Q j q=Q j (q-1) ∧
    Q j q ≤ Q i q-Q i (q-1) ∧ a j∣Q i q-Q i (q-1) ∧
    Q j q*a q+Q i (q-1)+a (i*(q-1))≤a (i*q)) ∧
  (1<residual (Q i q) (Q i (q-1)) ∧
    residual (Q i q) (Q i (q-1))∣multiplier (q*i)*multiplier i) ∧
  (modulus i∣Q i q-Q i (q-1)) ∧
  (a i∣Q i (q-1)*a q → residual (Q i q) (Q i (q-1))∣multiplier (q*i))

theorem Peak.tie_origin (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z^7≤q) : ∃ i, TieColumn q z i := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  obtain ⟨r,x,hp,he,hl,ht,_⟩ := h.tie_column hz hc hs hf hq
  have hd : x∣z := by rw [he];exact Nat.dvd_mul_left ..
  have hh := lt_index hp.large (by omega : 0<x)
  obtain ⟨i,⟨hi,hu,hv⟩,hm⟩ := least_of_exists
    (P:=fun j=>0<j ∧ j∣z ∧ Q j (q-1)<Q j q) ⟨x,by omega,hd,ht⟩
  have hx : i≤x := Nat.le_of_not_lt fun hl'=>hm x hl' ⟨by omega,hd,ht⟩
  have hi' : 1< i := by
    by_contra! hn
    rw [show i=1 by omega] at hv
    have huv (y : Nat) (hy : 0<y) : Q 1 y=1 := by
      apply Nat.eq_of_mul_eq_mul_right (positive hy)
      rw [quot,Nat.one_mul,Nat.one_mul]
    rw [huv _ (by omega),huv _ (by omega)] at hv;omega
  have h₁ (j : Nat) (hj : 0<j) (hl : j< i) (hd : j∣i) : Q j q=Q j (q-1) :=
    Nat.le_antisymm (Nat.le_of_not_lt fun ht' =>hm j hl ⟨hj,Nat.dvd_trans hd hu,ht'⟩)
      (h.tie_carry hz hc hs hf hq hj (by omega))
  have h₂ (j : Nat) (hj : 0<j) (hl : j< i) (hd : j∣i) : Q j q∣Q i (q-1) := by
    rw [h₁ j hj hl hd]
    exact tie_carry_divisor hd (by omega)
  have h₃ : ¬Q i q∣Q i (q-1) := fun hd' =>
    Nat.not_le_of_lt hv (Nat.le_of_dvd (q_pos hi (by omega)) hd')
  have h₄ (j : Nat) (hj : 0<j) (hl : j< i) (hd : j∣i) := tie_fresh_jump (by omega)
    h.pair.right hi hv hj hd (h₁ j hj hl hd)
  refine ⟨i,hi',by omega,hu,hv,fun j a b d=>⟨h₁ j a b d,h₄ j a b d⟩,
    tie_column_fresh h.pair.right hi h₃ h₂,?_,fun ha =>
      (tie_column_first h.pair.right hi ha h₃ h₂).2⟩
  exact (part_spec ..).mpr (fun j a b d=>(h₄ j a b d).2.1)

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_origin
