import A211384Track22FiniteReturnSilentWitness

/-!
# An explicit earlier prime pair where the quotient changes from even to odd
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnParityDrop (r m : Nat) :=
  ∃ s i, IsPrime s ∧ 1< i ∧ s*i∣m ∧ 2∣Q r i ∧ ¬2∣Q r (s*i)

theorem return_parity_drop (hx : 1<x) (he : 2∣Q r x)
    (hd : x∣m) (ho : ¬2∣Q r m) (hm : 0<m) :
    ReturnParityDrop r m := by
  obtain ⟨k,hk⟩ := hd
  induction k using Nat.strongRecOn generalizing m with
  | ind k ih =>
    have hl := Nat.pos_of_mul_pos_left (by omega : 0<x*k)
    have hh : 1<k := by
      by_contra! ht
      rw [show k=1 by omega,Nat.mul_one] at hk
      exact ho (hk.symm ▸ he)
    obtain ⟨s,hs,y,hy⟩ := prime_factor hh
    have hy' := Nat.pos_of_mul_pos_left (by omega : 0<s*y)
    have hi := Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_right x hy')
    have hm' : m=s*(x*y) := by rw [hk,hy];ac_rfl
    by_cases ht : 2∣Q r (x*y)
    · exact ⟨s,x*y,hs,hi,hm' ▸ dvd_refl _,ht,by rw [←hm'];exact ho⟩
    have hu : y<k := by rw [hy];exact lt_index hs.large hy'
    obtain ⟨p,i,hp,hi,hd,h₁,h₂⟩ := ih y hu ht
      (Nat.mul_pos (by omega) hy') rfl
    exact ⟨p,i,hp,hi,Nat.dvd_trans hd (by rw [hm'];exact Nat.dvd_mul_left ..),h₁,h₂⟩

theorem return_parity_loss (hr : 0<r) (hi : 1< i) (he : 2∣Q r i) (ho : ¬2∣Q r (s*i)) :
    2∣lossDiv r s i := by
  have hv := (residual_spec (q_pos hr (by omega : 0< i))).mp
    (dvd_refl _ : lossDiv r s i∣lossDiv r s i)
  exact (Nat.prime_two.dvd_mul.mp (Nat.dvd_trans he hv)).resolve_right ho

end A211384Rounding
#print axioms A211384Rounding.return_parity_drop
#print axioms A211384Rounding.return_parity_loss
