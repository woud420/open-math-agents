import A211384Track22FiveCertificate

/-!
# Nine large divisors and all selected low predecessors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem distinct_three (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hi : p<q) (hj : q<r) : ThreeDistinct (p*(q*r)) :=
  ⟨p,q,r,hp,hq,hr,by omega,by omega,by omega,Nat.dvd_mul_right ..,
    Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _,Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _⟩

theorem distinct_multiply (h : ThreeDistinct x) (p : Nat) : ThreeDistinct (p*x) := by
  obtain ⟨i,j,k,hi,hj,hk,ha,hb,hc,h₁,h₂,h₃⟩ := h
  exact ⟨i,j,k,hi,hj,hk,ha,hb,hc,Nat.dvd_mul_left_of_dvd h₁ _,
    Nat.dvd_mul_left_of_dvd h₂ _,Nat.dvd_mul_left_of_dvd h₃ _⟩

theorem FiveRules.layout (h : FiveRules n b y t) (hf : FiveFactors y p q r s u) :
    FiveLayout b p (q*(r*(s*u))) (p*(r*(s*u))) (p*(q*(s*u)))
      (p*(q*(r*u))) (p*(q*(r*s))) := by
  obtain ⟨hp,hq,hr,hs,hu⟩ := hf.primes
  obtain ⟨hi,hj,hk,hl⟩ := hf.order
  have h₀ := hp.large
  have h₁ := distinct_three hr hs hu hk hl
  have h₂ := distinct_three hq hs hu (by omega) hl
  have h₃ := distinct_three hq hr hu hj (by omega)
  have h₄ := distinct_three hq hr hs hj hk
  apply h.certificate hf hf.product (by rw [hf.product];ac_rfl) (by rw [hf.product];ac_rfl)
    (by rw [hf.product];ac_rfl) (by rw [hf.product];ac_rfl)
    (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)
  simp only [nineList,List.forall_mem_cons,Nat.mul_div_cancel_left _ (by omega : 0<p)]
  exact ⟨distinct_multiply h₁ _,distinct_multiply h₁ _,distinct_multiply h₂ _,
    distinct_multiply h₃ _,distinct_multiply h₄ _,h₁,h₂,h₃,h₄,by simp⟩

end A211384Rounding
#print axioms A211384Rounding.distinct_three
#print axioms A211384Rounding.distinct_multiply
#print axioms A211384Rounding.FiveRules.layout
