import A211384Track22RecoverScaleWindow

/-!
# A free prime endpoint forces a reset at the very next base or an earlier exception
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.prime_charge (h : BestTie n z x y)
    (hp : x.Prime) (hl : x ≤ y) (hw : (y+1)*z ≤ x*(z+1)) (hy : 3*(z+1) ≤ y) :
    (a (y+1)-a y)*a z < a (z+1) := by
  have hz := h.after_two
  have hx := h.left
  have hv := h.fit
  have hf : 2*z < x := by
    by_contra! he
    have := (Nat.dvd_prime hp).mp (show 2 ∣ x from ⟨z,by omega⟩)
    omega
  have hh := h.window_base (by omega : 2*z ≤ x-1) (by omega) (by omega : y ≤ y+1)
    (by rw [Nat.sub_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul];omega) (by omega) hy
    hw
  rwa [prime_step (prime_iff.mpr hp) (by omega),Nat.add_sub_cancel_left,Nat.one_mul] at hh

theorem sudden_reset (hz : 2 ≤ z) (hd : 2*a z < a (z+1)) :
    a (z+1)=modulus (z+1) ∧ multiplier (z+1)=1 := by
  have he := multiplier_less (k:=1) (i:=z+1) (by omega) (by rw [Nat.add_sub_cancel];omega)
  have hm := multiplier_eq (by omega : 0 < z+1)
  have hi := positive (by omega : 0 < z+1)
  have hv : multiplier (z+1)=1 := by
    by_contra! hh
    rw [show multiplier (z+1)=0 by omega,Nat.zero_mul] at hm
    omega
  rw [hv,Nat.one_mul] at hm
  exact ⟨hm.symm,hv⟩

theorem BestTie.prime_reset (h : BestTie n z x y)
    (hp : x.Prime) (hl : x ≤ y) (hw : (y+1)*z ≤ x*(z+1)) (hy : 3*(z+1) ≤ y)
    (hs : 26 ≤ y+1) (he : ¬(y+1).Prime) (hn : ¬ Earlier n) :
    2*a z < a (z+1) ∧ a (z+1)=modulus (z+1) ∧ multiplier (z+1)=1 := by
  have ht := h.floor
  have hz := h.after_two
  have hu := fee_bound hn y
  rw [fee,if_pos ⟨hs,by omega,he⟩] at hu
  have hd := (Nat.mul_le_mul_right (a z) (show 2 ≤ a (y+1)-a y by omega)).trans_lt
    (h.prime_charge hp hl hw hy)
  exact ⟨hd,sudden_reset (by omega) hd⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.prime_charge
#print axioms A211384Rounding.LastFall.sudden_reset
#print axioms A211384Rounding.LastFall.BestTie.prime_reset
