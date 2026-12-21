import A211384Track22OrbitSeamReset

/-!
# A common doubling quotient on the entire lower block
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_seam_band (hj : 1 < j) (ht : 1 < t) (hq : IsPrime q)
    (he : q=2*j+1) (hl : 2*d=t*q+1) (hs : a (2*d)=a (2*d-1)+1)
    (hf : Q 2 d*(a d-a (t*j)) < Q t q+1+Nat.gcd (a (t*j)) (a (2*j)))
    (hg : Q t q+1 < Q 2 d*(a d-a (t*j))+Nat.gcd (a (t*j)) (a (2*j))) :
    a (2*(t*j))=modulus (2*(t*j)) ∧ Q t (2*j)=Q t q ∧
    Q 2 d*(a d-a (t*j))=Q t q+1 ∧
    (∀ i, t*j ≤ i → i ≤ d → Q 2 i=Q 2 d) ∧
    ∃ w, 0 < w ∧ Q 2 j=w*Q 2 d ∧ Q t j=w*Q t q := by
  have h₀ : 2*(t*j)=t*(2*j) := Nat.mul_left_comm ..
  have h₁ : a q=a (2*j)+1 := by rw [prime_step hq (by omega),he,Nat.add_sub_cancel]
  have h₂ : t*j ≤ d := by
    rw [he,Nat.mul_succ,←h₀] at hl
    omega
  obtain ⟨hm,hk,hu,hv,_⟩ := orbit_seam_reset h₂ (by omega) ht h₀ hl hs h₁
    (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) hf hg
  obtain ⟨w,hw,h₃,h₄⟩ := orbit_junction_ratio (by omega : 0<j)
    (by omega : d=t*j+(d-t*j)) (by rw [hs,hl,Nat.add_sub_cancel]) hk hu (by omega)
  refine ⟨hm,hu,hv,?_,w,hw,h₃,h₄⟩
  intro i hi hi'
  apply orbit_junction_middle (by omega : 0<j) rfl hi hi' hk.symm rfl hv _ ht hj
  have hh := Nat.mul_le_mul_right (a j) (Nat.le_mul_of_pos_left (Q t q) hw)
  rwa [←h₄,quot] at hh

end A211384Rounding
#print axioms A211384Rounding.orbit_seam_band
