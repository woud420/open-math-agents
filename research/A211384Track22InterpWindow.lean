import A211384Track22InterpCubic

/-!
# Quotient conditions for a passing proposal
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TopWindow (p q z k : Nat) :=
  CubicWindow p q z k ∧
    (Q p z≤2*Q p (q*z) ∨ 4*k*(Q p z-Q p (q*z))<Q p (q*z)^2)

def weight (p z : Nat) := if 4≤p then Q 2 ((z+2)/3) else 1

theorem Peak.top_window (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hk : 0<k) (ha : k*a z≤Q p (q*z)*a (z-1)) : TopWindow p q z k := by
  refine ⟨h.cubic_window hz hs hf hk ha,?_⟩
  by_cases he : Q p z≤2*Q p (q*z)
  · exact .inl he
  right
  have hl := Nat.mul_lt_mul_of_pos_left (h.loss_price hz hs hf (by omega)) hk
  rw [Nat.mul_left_comm k (Q ..) (a z)] at hl
  have ht := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left _ ha)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [Nat.pow_two,Nat.mul_assoc (Q ..) (Q ..)]
  apply Nat.lt_of_le_of_lt _ ht
  rw [show 4*k*(Q p z-Q p (q*z))=k*(4*(Q p z-Q p (q*z))) by ac_rfl,Nat.mul_assoc k]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem Peak.large_bound (h : Peak p q z) (hz : 26≤z) (hp : 3≤p) :
    0<weight p z ∧ weight p z*a z≤Q p (q*z)*a (z-1) := by
  unfold weight
  split
  · next ht =>
    exact ⟨q_pos (by decide) (by omega),
      Nat.le_trans (Nat.mul_le_mul_left _ (h.interp_third hz ht)) (by
        rw [Nat.mul_left_comm,quot]
        exact Nat.mul_le_mul_left _ (term_mono (by omega)))⟩
  exact ⟨by decide,by rw [Nat.one_mul];exact Nat.le_trans (h.interp_half hz hp) (Nat.mul_le_mul_left _ (term_mono (by omega)))⟩

theorem Peak.large_window (h : Peak p q z) (hz : 26≤z) (hp : 3≤p)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) : TopWindow p q z (weight p z) :=
  h.top_window hz hs hf (h.large_bound hz hp).1 (h.large_bound hz hp).2

end A211384Rounding
#print axioms A211384Rounding.Peak.top_window
#print axioms A211384Rounding.Peak.large_bound
#print axioms A211384Rounding.Peak.large_window
