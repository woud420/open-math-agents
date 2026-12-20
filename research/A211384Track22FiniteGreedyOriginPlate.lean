import A211384Track22FiniteGreedyOriginChoice

/-!
# A common prime power at two earlier smooth steps and the top with arbitrary side primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginPlate (p q z b c d w i j : Nat) :=
  w∣cornerNew p q z i j ∧ w∣residual (requirement p q z) c ∧
    CornerSupply p z b w i ∧ CornerSupply q z b w j ∧
    (p≠q → ¬p*i∣q*j ∧ ¬q*j∣p*i) ∧
    (Nat.lcm i j=z ∨ (Nat.lcm i j<z ∧ w∣residual (lossDiv p q (Nat.lcm i j)) c)) ∧
    JointEdges p q z 202752 c d w i j

theorem origin_plate_iff : JointSupply p q z 202752 b c d ↔
    ∃ i j t n, IsPrime t ∧ 0<n ∧ b<t^n ∧ OriginPlate p q z b c d (t^n) i j := Iff.rfl

theorem origin_plate_mono (hp : 1<p) (hq : 1<q) (hb : 3≤b)
    (ht : b<t) (hd : t∣w) (hh : OriginPlate p q z u c d w i j) :
    OriginPlate p q z b c d t i j := by
  obtain ⟨h₁,h₂,hi,hj,h₃,h₄,h₅⟩ := hh
  have hi' := hi.1.1
  have hj' := hj.1.1
  have hx := lt_index hp hi'
  have hy := lt_index hq hj'
  have hm := Nat.dvd_trans hd hi.2.2.2.2.1
  have hn := Nat.dvd_trans hd hj.2.2.2.2.1
  have hv := lt_of_lt_of_le ht (Nat.le_of_dvd (mul_pos_of_step (by omega)) hm)
  have hw := lt_of_lt_of_le ht (Nat.le_of_dvd (mul_pos_of_step (by omega)) hn)
  have hg : 3≤p*i := by
    by_contra! he
    rw [show p*i=2 by omega] at hv
    exact Nat.not_lt_of_ge (by rw [show multiplier 2=3 by decide];exact hb) hv
  have hg' : 3≤q*j := by
    by_contra! he
    rw [show q*j=2 by omega] at hw
    exact Nat.not_lt_of_ge (by rw [show multiplier 2=3 by decide];exact hb) hw
  refine ⟨Nat.dvd_trans hd h₁,Nat.dvd_trans hd h₂,⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hm,
    Nat.dvd_trans hd hi.2.2.2.2.2.1,shift_mult_le hg hv⟩,
    ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,hn,
    Nat.dvd_trans hd hj.2.2.2.2.2.1,shift_mult_le hg' hw⟩,h₃,
    h₄.imp_right (fun he=>⟨he.1,Nat.dvd_trans hd he.2⟩),?_⟩
  intro r hr s hs
  obtain ⟨h₆,h₇,h₈,h₉⟩ := h₅ r hr s hs
  exact ⟨h₆,h₇,Nat.dvd_trans hd h₈,h₉⟩

end A211384Rounding
#print axioms A211384Rounding.origin_plate_iff
#print axioms A211384Rounding.origin_plate_mono
