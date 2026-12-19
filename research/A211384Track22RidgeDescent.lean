import A211384Track22RidgeProduct
import A211384Track22JointSemi

/-!
# An earlier unit at a semiprime without the shared bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.ridge_of_small (h : Crossing p q z)
    (hs : (test p q z).highProduct (a (z-1)+2))
    (hl : a z≤2*(a (z-1)+2)) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 :=
  h.ridge_base hs.1 fun he => Nat.not_lt_of_ge hl (h.ridge_two (by omega) hs
    (h.reset he.1 he.2 (by omega)))

theorem Peak.ridge_semi (h : Peak p q (r*t)) (hr : IsPrime r) (ht : IsPrime t)
    (hs : (test p q (r*t)).highProduct (a (r*t-1)+2)) :
    (∀ d, 0<d → ¬(test p q (r*t)).fits (proposal a (r*t) d (r*t))) ∧
      a (r*t)=a (r*t-1)+1 := by
  have hz := Nat.mul_le_mul hr.large ht.large
  have hn := lt_index (show 1<p*q from Nat.lt_of_lt_of_le h.pair.left.large
    (Nat.le_mul_of_pos_right _ (by have := h.pair.right.large;omega))) (by omega : 0<r*t)
  have hi := h.before.joint_semi hr ht hn
  exact (h.crossing (by omega)).ridge_of_small hs (by omega)

theorem Peak.ridge_power (h : Peak p q (r^(k+2))) (hr : IsPrime r)
    (hs : (test p q (r^(k+2))).oneSided (a (r^(k+2)-1)+2)) :
    (∀ d, 0<d → ¬(test p q (r^(k+2))).fits (proposal a (r^(k+2)) d (r^(k+2)))) ∧
      a (r^(k+2))=a (r^(k+2)-1)+1 := by
  have hz := Nat.pow_le_pow_left (show 2≤r from hr.large) (k+2)
  have ht := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k+2)
  exact (h.crossing (by omega)).ridge_base hs (h.exclude_power hr)

def Test.nontrivial (r : Test) (b : Nat) :=
  r.oneSided b ∧ ¬(r.first b=r.kp ∧ r.second b=r.kq)

theorem Crossing.nontrivial_of_share (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2)) :
    (test p q z).nontrivial (a (z-1)+2) := by
  refine ⟨h.ridge_of_share hs,?_⟩
  rintro ⟨he,_⟩
  change side (a (p*z-1)) (K p z) (G p q z) (a (z-1)+2)=K p z at he
  have hk := pitch_pos h.hp (by have := h.hz;omega : 0<z)
  have hu : G p q z∣K p z := by
    have := ridge_side (Nat.le_of_eq he)
    omega
  have hh := ridge_large_side hk (by omega) hu (h.share_small hs).1
  omega

theorem Crossing.ridge_nontrivial (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).nontrivial b) (hf : (test p q z).fits b) : 2*b<a z := by
  apply h.ridge_two hb _ hf
  refine ⟨hs.1,?_⟩
  have hl := h.left_positive
  change (test p q z).left≤T p q z*((test p q z).first b*(test p q z).second b*a z) at hf
  apply Classical.byContradiction
  intro hh
  apply hs.2
  have ha := Nat.le_of_not_lt fun he => hh (.inl he)
  have hc := Nat.le_of_not_lt fun he => hh (.inr he)
  have hu : (test p q z).kp∣(test p q z).first b :=
    Nat.dvd_trans (Nat.dvd_lcm_right ..) (Nat.dvd_mul_left ..)
  have hv : (test p q z).kq∣(test p q z).second b :=
    Nat.dvd_trans (Nat.dvd_lcm_right ..) (Nat.dvd_mul_left ..)
  have he := Nat.lt_of_lt_of_le hl hf
  have hi := Nat.pos_of_mul_pos_left he
  have hj := Nat.pos_of_mul_pos_right hi
  exact ⟨Nat.le_antisymm ha (Nat.le_of_dvd (Nat.pos_of_mul_pos_right hj) hu),
    Nat.le_antisymm hc (Nat.le_of_dvd (Nat.pos_of_mul_pos_left hj) hv)⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.ridge_semi
#print axioms A211384Rounding.Peak.ridge_power
#print axioms A211384Rounding.Crossing.nontrivial_of_share
#print axioms A211384Rounding.Crossing.ridge_nontrivial
