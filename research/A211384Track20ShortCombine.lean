import A211384Track20ShortDivisor

/-!
# A lower bound for the product of the two earlier moduli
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
variable {e : ℕ}

theorem short_joint (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2) :
    let Y := a d-a (d-1)
    let B := a (d-1)/a (p-1)
    let A := B.gcd (2^(k%e))
    let D := a (p+1)-a p
    a (p+1)∣A*(D^2-1) ∧ a (p+1)∣(D+1)*B ∧
      a p<A*D^2 ∧ a p<(D+1)*B ∧ a p<Y*D^2 ∧ a p<M d*M (p+1)^2 := by
  intro Y B A D
  obtain ⟨hp₀,hB⟩ := scale_floor hu hp hi
  change p+1≤2*B at hB
  have h₀ := (block_successor hu hp hi Nat.prime_two hs ha).1
  change 2≤D at h₀
  have h₁ : a (p+1)=a p+D := by
    have := increasing (show p<p+1 by omega)
    unfold D
    omega
  have h₂ : 1<a p := by have hₚ : p≤a p := increasing.id_le _;omega
  have h₃ : B=A*(B/A) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have h₄ : a (p+1)∣(a p-1)*B := by
    have h := term_dvd (shifted_half hp (by omega) hi).2
    have h' := term_dvd (shifted_half hp (by omega) hi).1
    rw [OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel]
    unfold B
    rwa [Nat.mul_div_cancel' h']
  obtain ⟨_,h₆,_,_⟩ := short_pair hu hp hi hs ha ht
  rw [←ha] at h₆
  obtain ⟨hd,hd',hm,hm'⟩ := shift_pair h₂ h₀ h₁ h₆ h₃ h₄ (by omega)
  have h₇ : a p<Y*D^2 := by
    by_cases hb : 2*Y≤B
    · obtain ⟨_,_,hv,hw⟩ := (short_control hu hp hi Nat.prime_two hs ha ht
        (coprime_drop hu hp hi hs ha (b:=1) ht).2).2 hb
      have := Nat.le_mul_of_pos_right A (by positivity : 0<(2:ℕ)^(e-k%e))
      exact hm.trans_le (Nat.mul_le_mul_right _ (this.trans (hv.trans hw).le))
    have h₈ : 3≤D := by
      by_contra! hh
      have h₉ := (power_window hu hp hi Nat.prime_two hs ha).1
      rw [ht] at h₉
      have h₁₀ := Nat.pow_le_pow_left (show D≤2 by omega) 3
      have hₚ : p≤a p := increasing.id_le _
      change a p≤D^3 at h₉
      omega
    have h₉ : 2*(D+1)≤D^2 := by nlinarith
    apply hm'.trans_le
    calc
      _ ≤ (D+1)*(2*Y) := Nat.mul_le_mul_left _ (by omega)
      _ = Y*(2*(D+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₉
  have h₈ := greedy d (by by_contra! hh;exact bounded _ (by omega) hu)
  have h₉ := greedy (p+1) (by omega)
  rw [Nat.add_sub_cancel] at h₉
  exact ⟨hd,hd',hm,hm',h₇,h₇.trans_le (Nat.mul_le_mul h₈ (Nat.pow_le_pow_left h₉ _))⟩

end A211384Track20
#print axioms A211384Track20.short_joint
