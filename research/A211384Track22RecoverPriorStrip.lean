import A211384Track22RecoverShoreRange

/-!
# Tripling records control every slightly wider interval under Prior
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem prior_record (m c d : ℕ) (hd : 0 < d) :
    ∀ᶠ x : ℕ in atTop, ∃ i, 2 < i ∧ d*i ≤ x ∧ c*x^m < Q 3 i^(m+1) := by
  filter_upwards [scale_fixed m c d hd] with x hx
  obtain ⟨b,i,hb,hi,ht,hq⟩ := hx
  have hh : Q b i ≤ Q 3 i := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0 < i))
    rw [quot,quot]
    exact term_mono (Nat.mul_le_mul_right _ (by omega))
  exact ⟨i,hi,ht,hq.trans_le (Nat.pow_le_pow_left hh _)⟩

theorem prior_advance (h : Prior n) (hi : 1 < i) (hv : 0 < v)
    (hw : 3^k*(v*i) < n) :
    Q 3 i^k*a (v*i) ≤ a (3^k*(v*i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hw
    have hs := h.row (by decide : 0 < 3) (Nat.mul_pos (Nat.pow_pos
      (by decide : 0 < 3)) hv : 0 < 3^k*v) hi (.inl (by decide))
      (by rwa [Nat.mul_assoc (3^k) v])
    rw [Nat.mul_assoc] at hs
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    exact (Nat.mul_le_mul hs (ih (by omega))).trans_eq (quot _ _)

theorem prior_separated (h : Prior n) (hi : 1 < i) (hx : 0 < x)
    (hs : 3^k*(x+i) ≤ y) (hn : y ≤ n) :
    Q 3 i^k*a x ≤ a y := by
  let v := (x-1)/i+1
  have he : x ≤ v*i ∧ v*i < x+i := by
    have ht := Nat.div_add_mod (x-1) i
    have hv := Nat.mod_lt (x-1) (show 0 < i by omega)
    unfold v
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm]
    omega
  have ht := (Nat.mul_lt_mul_of_pos_left he.2 (Nat.pow_pos
    (by decide : 0 < 3) : 0 < 3^k)).trans_le hs
  exact (Nat.mul_le_mul_left _ (term_mono he.1)).trans
    ((prior_advance h hi (show 0 < v from Nat.succ_pos _) (ht.trans_le hn)).trans
      (term_mono ht.le))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_record
#print axioms A211384Rounding.LastFall.prior_advance
#print axioms A211384Rounding.LastFall.prior_separated
