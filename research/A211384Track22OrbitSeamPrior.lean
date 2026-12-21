import A211384Track22OrbitSeamBand

/-!
# The earlier quotients and every intermediate row at odd divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_seam (hj : 1 < j) (ht : 1 < t) (hq : IsPrime q)
    (he : q=2*j+1) (hl : 2*d=t*q+1) (hs : a (2*d)=a (2*d-1)+1)
    (hf : Q 2 d*(a d-a (t*j)) < Q t q+1+Nat.gcd (a (t*j)) (a (2*j)))
    (hg : Q t q+1 < Q 2 d*(a d-a (t*j))+Nat.gcd (a (t*j)) (a (2*j)))
    (h : Prior (2*d)) :
    Q 2 j=Q 2 d ∧ Q t j=Q t q ∧ Q t j+1=Q 2 j*(a d-a (t*j)) ∧
    Q 2 (t*j)=Q 2 j ∧ (∀ i, t*j ≤ i → i ≤ d → Q 2 i=Q 2 j) := by
  obtain ⟨_,_,hv,hb,w,hw,h₃,h₄⟩ := orbit_seam_band hj ht hq he hl hs hf hg
  have ho : ¬2∣t := by
    intro hh
    have := Nat.dvd_mul_right_of_dvd hh q
    omega
  have h₀ : 2*(t*j)<2*d := by
    rw [he,Nat.mul_succ,Nat.mul_left_comm t 2] at hl
    omega
  have hm := hb (t*j) (Nat.le_refl _) (by omega)
  have hp := h.row (by decide : 0<2) (by omega : 0<t) hj (.inr ho) h₀
  have hh := Nat.le_mul_of_pos_left (Q 2 d) hw
  have hk : Q 2 j=Q 2 d := by omega
  have hw' : w=1 := Nat.eq_of_mul_eq_mul_right (q_pos (by decide : 0<2) (by omega : 0<d))
    (by rw [←h₃,Nat.one_mul,hk])
  rw [hw',Nat.one_mul] at h₄
  rw [hk,h₄]
  exact ⟨rfl,rfl,hv.symm,hm,hb⟩

theorem Prior.orbit_seam_factor (h : Prior n) (hj : 1<j) (ht : 1<t)
    (ho : ¬2∣t) (hn : 2*(t*j)<n) (hm : Q 2 (t*j)=Q 2 j)
    (hr : r∣t) :
    Q 2 (r*j)=Q 2 j ∧ Q r (2*j)=Q r j := by
  obtain ⟨s,hs⟩ := hr
  have hu : 0 < s*r := by rw [Nat.mul_comm,←hs];omega
  have hu' := Nat.pos_of_mul_pos_left hu
  have hv := Nat.pos_of_mul_pos_right hu
  rw [hs,Nat.mul_comm r s,Nat.mul_assoc] at hn hm
  have ht' := Nat.le_mul_of_pos_left (r*j) hv
  have h₀ := h.row (by decide : 0<2) hu' hj
    (.inr fun hh => ho (by rw [hs];exact Nat.dvd_mul_right_of_dvd hh _)) (by omega)
  have h₁ := h.row (by decide : 0<2) hv (by have := Nat.le_mul_of_pos_left j hu';omega : 1<r*j)
    (.inr fun hh => ho (by rw [hs];exact Nat.dvd_mul_left_of_dvd hh _)) hn
  have hh : Q 2 (r*j)=Q 2 j := by omega
  refine ⟨hh,Nat.eq_of_mul_eq_mul_right (q_pos (by decide : 0<2) (by omega : 0<j)) ?_⟩
  rw [←q_mul (by decide : 0<2) (by omega),Nat.mul_comm (Q r j),←hh,←q_mul hu' (by omega),Nat.mul_comm 2 r]

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_seam
#print axioms A211384Rounding.Prior.orbit_seam_factor
