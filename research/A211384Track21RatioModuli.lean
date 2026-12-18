import A211384Track21RatioTwice

/-!
# Divisibility at the two side moduli in the double case
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem First.double_side (h : First p q z) (hz : 26≤z)
    (hc : ¬z.Prime) (hn : ¬Bad z)
    (hr : 2*upperG p q z≤factorG p q z)
    (hp : narrow p z) (hq : narrow q z)
    (hm : a (p*z)≠M (p*z)) : a (p*z)=2*M (p*z) := by
  have hl := Nat.le_mul_of_pos_left z h.hp.pos
  have ht : a (p*z)<3*M (p*z) := by
    by_contra! hv
    exact hn (h.side_descent hz hc hr hv (narrow_small hz hp) hq).1
  obtain ⟨r,h₀⟩ := modulus_dvd (show 3≤p*z by omega)
  have hv := pos _ (show 0<p*z by omega)
  rw [h₀] at hv ht hm ⊢
  have := Nat.pos_of_mul_pos_left hv
  rw [mul_comm 3] at ht
  have := Nat.lt_of_mul_lt_mul_left ht
  have : r=2 := by
    by_contra hh
    simp [show r=1 by omega] at hm
  rw [this,mul_comm]

theorem First.double_residue (h : First p q z) (hz : 26≤z)
    (hc : ¬z.Prime) (hn : ¬Bad z)
    (hu : upperG p q z=1) (hp : narrow p z) (hq : narrow q z)
    (hm : a (p*z)≠M (p*z)) (hk : a (q*z)≠M (q*z)) :
    factorG p q z=2 ∧ (M (p*z)).gcd (M (q*z))=a z ∧
    ∃ j : ℕ, 0<j ∧ j≤3 ∧ a z=2*a (z-1)+j := by
  have := h.strict_upperG
  have hr : 2*upperG p q z≤factorG p q z := by omega
  have hs : factorG p q z=2 := by
    by_contra hh
    exact hm (h.ratio_three hz hc hn (by omega) hp hq)
  have h₁ := h.double_side hz hc hn hr hp hq hm
  have h₂ := h.swap.double_side hz hc hn (by rwa [upperG,Nat.gcd_comm,←upperG,
    factorG,Nat.gcd_comm,←factorG]) hq hp hk
  have h₃ := pair_gcd p q z
  rw [h₁,h₂,hs,Nat.gcd_mul_left] at h₃
  exact ⟨hs,Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h₃,
    h.twice_exact hz hc hn hr hp hq h₁.ge h₂.ge⟩

theorem First.moduli_descent (h : First p q z) (hz : 26≤z)
    (hc : ¬z.Prime) (hu : upperG p q z=1) (hp : narrow p z) (hq : narrow q z)
    (hm : a (p*z)≠M (p*z)) (hk : a (q*z)≠M (q*z))
    (hd : d∣M (p*z)) (he : d∣M (q*z)) (hf : d∣2*a (z-1)) (hl : 3<d) :
    Bad z ∧ Earlier (p*q*z) := by
  suffices hb : Bad z by
    have h₀ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
    exact ⟨hb,z,by simpa using Nat.mul_lt_mul_of_pos_right h₀ (show 0<z by omega),hb⟩
  by_contra hn
  obtain ⟨_,hh,j,hj,hi,ha⟩ := h.double_residue hz hc hn hu hp hq hm hk
  have h₀ := Nat.dvd_gcd hd he
  rw [hh,ha] at h₀
  have := Nat.le_of_dvd hj ((Nat.dvd_add_right hf).mp h₀)
  omega

end A211384Track20
#print axioms A211384Track20.First.double_side
#print axioms A211384Track20.First.double_residue
#print axioms A211384Track20.First.moduli_descent
