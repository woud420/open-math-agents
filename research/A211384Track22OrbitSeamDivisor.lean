import A211384Track22OrbitSeamPrior

/-!
# Every nontrivial prime-side divisor must give a reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_seam_lcm (hj : 0 < j) (hr : 1 < r) (hk : Q 2 (r*j)=Q 2 j)
    (hu : Nat.Coprime (Q 2 j) (Q r j)) :
    a (2*(r*j))=Nat.lcm (a (r*j)) (a (2*j)) ∧ a (2*(r*j))=modulus (2*(r*j)) := by
  have hi := lt_index hr hj
  have h₂ := Nat.mul_lt_mul_of_pos_left hi (by decide : 0<2)
  have hh := (part_spec (2*(r*j)) (2*(r*j)) (modulus (2*(r*j)))).mp (Nat.dvd_refl _)
  have ha := Nat.lcm_dvd (hh (r*j) (by omega) (by omega) (Nat.dvd_mul_left ..))
    (hh (2*j) (by omega) h₂ (by rw [Nat.mul_left_comm];exact Nat.dvd_mul_left ..))
  have hb := modulus_dvd (by omega : 3 ≤ 2*(r*j))
  have hc : a (2*(r*j)) ∣ Nat.lcm (a (r*j)) (a (2*j)) := by
    obtain ⟨w,hw⟩ := Nat.dvd_lcm_left (a (r*j)) (a (2*j))
    obtain ⟨z,hz⟩ := Nat.dvd_lcm_right (a (r*j)) (a (2*j))
    have he : w*Q r j = Q 2 j*z := by
      apply Nat.eq_of_mul_eq_mul_right (positive hj)
      rw [Nat.mul_assoc,quot,Nat.mul_comm w,←hw,hz,←quot 2 j,
        Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm z]
    obtain ⟨s,hs⟩ := hu.dvd_of_dvd_mul_right (by rw [he];exact Nat.dvd_mul_right .. : Q 2 j ∣ w*Q r j)
    exact ⟨s,by rw [hw,hs,←quot 2 (r*j),hk,Nat.mul_assoc,Nat.mul_left_comm (a (r*j))]⟩
  exact ⟨Nat.dvd_antisymm hc (Nat.dvd_trans ha hb),Nat.dvd_antisymm (Nat.dvd_trans hc ha) hb⟩

theorem Prior.orbit_seam_resets (hj : 1 < j) (ht : 1 < t) (hq : IsPrime q)
    (he : q=2*j+1) (hl : 2*d=t*q+1) (hs : a (2*d)=a (2*d-1)+1)
    (hf : Q 2 d*(a d-a (t*j)) < Q t q+1+Nat.gcd (a (t*j)) (a (2*j)))
    (hg : Q t q+1 < Q 2 d*(a d-a (t*j))+Nat.gcd (a (t*j)) (a (2*j)))
    (h : Prior (2*d)) (hr : 1<r) (hd : r ∣ t) :
    a (2*(r*j))=Nat.lcm (a (r*j)) (a (2*j)) ∧ a (2*(r*j))=modulus (2*(r*j)) := by
  obtain ⟨hk,hu,_,hm,_⟩ := h.orbit_seam hj ht hq he hl hs hf hg
  have ho : ¬2∣t := by
    intro hh
    have := Nat.dvd_mul_right_of_dvd hh q
    omega
  have hn : 2*(t*j)<2*d := by
    rw [he,Nat.mul_succ,Nat.mul_left_comm t 2] at hl
    omega
  have hc := orbit_seam_coprime (by rw [hs,hl,Nat.add_sub_cancel] : a (2*d)=a (t*q)+1)
  rw [←hk,←hu] at hc
  have hv := divides (Nat.mul_dvd_mul_right hd j)
  rw [←quot,←quot t j] at hv
  have hy := Nat.dvd_of_mul_dvd_mul_right (positive (by omega : 0<j)) hv
  exact orbit_seam_lcm (by omega) hr (h.orbit_seam_factor hj ht ho hn hm hd).1 (by
    apply Nat.eq_one_of_dvd_one
    have hv' := Nat.dvd_gcd (Nat.gcd_dvd_left (Q 2 j) (Q r j))
      (Nat.dvd_trans (Nat.gcd_dvd_right ..) hy)
    rwa [show Nat.gcd (Q 2 j) (Q t j)=1 from hc] at hv')

end A211384Rounding
#print axioms A211384Rounding.orbit_seam_lcm
#print axioms A211384Rounding.Prior.orbit_seam_resets
