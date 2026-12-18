import A211384Track20Third

/-!
# Odd composite exponents and square terms at every lower prime
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V j : ℕ}

theorem lower_shape (h : Aligned n p q l V) (hr : r.Prime) (hs : a (n-1)=r^k) :
    r%6=5 ∧ k%2=1 ∧ 21≤k ∧ ¬k.Prime ∧
    ∃ j d, 3≤j ∧ j%2=1 ∧ 7≤d ∧ 6∣d-1 ∧ V=r^j ∧ a q=V^(d-1) ∧ k=j*d := by
  obtain ⟨j,d,hj,hd,hf,hv,hq,hk⟩ := h.lower_six hr hs
  obtain ⟨ho,h₀,_⟩ := h.lower_side hr hs
  obtain ⟨h₁,h₂⟩ := mod_power (h.odd_residue ho) hv
  have h₃ : 3≤j := by
    by_contra! hh
    rw [show j=1 by omega,pow_one] at hv
    exact composite_lower h (hv.symm ▸ hr)
  have h₄ : k%2=1 := by rw [hk,Nat.mul_mod,h₂,show d%2=1 by omega]
  have h₅ : ¬k.Prime := Nat.not_prime_of_dvd_of_ne (show j∣k from ⟨d,hk⟩)
    (by omega) (by have := Nat.mul_le_mul_left j hd;omega)
  have := Nat.mul_le_mul h₃ hd
  exact ⟨by omega,h₄,by omega,h₅,j,d,h₃,h₂,hd,hf,hv,hq,hk⟩

theorem lower_factor (h : Aligned n p q l V) (hr : r.Prime)
    (ho : ¬2∣l) (hv : V=r^j) (ht : t.Prime) (hd : t∣l) :
    ∃ u, 0<u ∧ 2*u<j ∧ a t=r^(2*u) ∧ a t=(r^u)^2 := by
  obtain ⟨z,hz,hm,_,_⟩ := proper_lower h ho ht hd
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hr).mp (show a t∣r^j from ⟨z,hv.symm.trans hz⟩)
  obtain ⟨h₀,h₁⟩ := mod_power (h.odd_residue ho) hv
  have hi' : 0< i := by
    have := ht.two_le.trans (increasing.id_le t)
    by_contra! hh
    rw [show i=0 by omega,pow_zero] at he
    omega
  have h₂ : 2∣i := by
    by_contra h'
    obtain ⟨u,hu⟩ := (show 2∣i-1 by omega)
    have h₃ : i=2*u+1 := by omega
    rw [he,h₃,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,
      show r^2%3=1 by rw [Nat.pow_mod,h₀],one_pow,h₀] at hm
    omega
  obtain ⟨u,hu⟩ := h₂
  refine ⟨u,by omega,by omega,by rw [he,hu],?_⟩
  rw [he,hu,mul_comm 2,pow_mul]

end A211384Track20
#print axioms A211384Track20.lower_shape
#print axioms A211384Track20.lower_factor
