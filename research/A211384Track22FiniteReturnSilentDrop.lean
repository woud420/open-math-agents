import A211384Track22FiniteReturnSilentDouble

/-!
# Tracking parity drops through the admissible pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_parity_silent (hx : 1<x) (he : 2∣Q r x)
    (hd : x∣m) (ho : ¬2∣Q r m) (hm : 0<m) (hh : r≠2 ∨ ¬2∣m/x) :
    ∃ s i, IsPrime s ∧ (r≠2 ∨ s≠2) ∧ 1< i ∧ s*i∣m ∧ 2∣Q r i ∧ ¬2∣Q r (s*i) := by
  obtain ⟨k,hk⟩ := hd
  rw [hk,Nat.mul_div_cancel_left k (by omega)] at hh
  induction k using Nat.strongRecOn generalizing m with
  | ind k ih =>
    have hl := Nat.pos_of_mul_pos_left (by omega : 0<x*k)
    have hg : 1<k := by
      by_contra! ht
      rw [show k=1 by omega,Nat.mul_one] at hk
      exact ho (hk.symm ▸ he)
    obtain ⟨s,hs,y,hy⟩ := prime_factor hg
    have hy' := Nat.pos_of_mul_pos_left (by omega : 0<s*y)
    have hi := Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_right x hy')
    have hm' : m=s*(x*y) := by rw [hk,hy];ac_rfl
    by_cases ht : 2∣Q r (x*y)
    · have hne : r≠2 ∨ s≠2 := hh.imp_right (fun h he'=>h ⟨y,by rw[hy,he']⟩)
      exact ⟨s,x*y,hs,hne,hi,hm' ▸ dvd_refl _,ht,by rw [←hm'];exact ho⟩
    have hu : y<k := by rw [hy];exact lt_index hs.large hy'
    have hh' : r≠2 ∨ ¬2∣y :=
      hh.imp_right (fun h he'=>h (by rw[hy];exact Nat.dvd_mul_left_of_dvd he' _))
    obtain ⟨p,i,hp,hne,hi,hd,h₁,h₂⟩ := ih y hu ht
      (Nat.mul_pos (by omega) hy') hh' rfl
    exact ⟨p,i,hp,hne,hi,Nat.dvd_trans hd (by rw [hm'];exact Nat.dvd_mul_left ..),h₁,h₂⟩

end A211384Rounding
#print axioms A211384Rounding.return_parity_silent
