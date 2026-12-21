import A211384Track22OrbitBowRounding

/-!
# The two exact carries at an unrestricted prime square
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_square (hp : IsPrime p) (hj : 2 ≤ j) (he : p=2*j+1)
    (hs : a (p*p)=a (p*p-1)+1) :
    ∃ T H m, 0 < T ∧ 0 < H ∧ H ≤ a (p+1)-a p ∧ 0 < m ∧ m < a p ∧
      Q p p=Q 2 j*a j*T+1 ∧
      Q (p-1) (p+1)=Q (p-1) (p+1)/a p*a p+m ∧
      Q p p-Q (p-1) (p+1)=Q (p-1) (p+1)/a p*(a (p+1)-a p)+H ∧
      H*a p=m*(a (p+1)-a p)+1 ∧
      (H=1 ↔ a (p+1)-a p ∣ a (p-1)) := by
  have h₀ := orbit_bow_id (by omega : 1 ≤ p)
  have hv := above hp.large
  have hu := prime_step hp (by omega)
  have h₁ : Q p p*a p=Q (p-1) (p+1)*a (p+1)+1 := by
    rw [quot,quot,hs,show p*p-1=(p-1)*(p+1) by omega]
  obtain ⟨H,m,hm,hx,hh,hy,h₂,h₃,h₄,h₅⟩ := orbit_bow_remainder (by omega) (increases p) h₁
  have h₆ := divides (Nat.dvd_mul_right (p-1) (p+1))
  rw [←quot] at h₆
  have h₇ := Nat.dvd_sub h₆ (Nat.dvd_mul_left (a (p-1)) (Q p p))
  have h₈ := orbit_junction_two (by omega : 0 < p)
  have h₉ := quotient_spacing (by omega : 0 < p) (by decide : 0 < 2) (by omega : 2 ≤ p)
  rw [hu,Nat.mul_succ] at h₁
  rw [show Q (p-1) (p+1)*a (p+1)-Q p p*a (p-1)=Q p p-1 by omega] at h₇
  obtain ⟨T,ht⟩ := h₇
  have := Nat.pos_of_mul_pos_left (by omega : 0 < a (p-1)*T)
  rw [show a p-1=a (p-1) by omega] at h₅
  exact ⟨T,H,m,this,hh,hy,hm,hx,by rw [quot,show 2*j=p-1 by omega];omega,h₃,h₄,h₂,h₅⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_square
