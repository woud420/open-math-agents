import A211384Track20ShortScale

/-!
# The gap at a composite half index in the short binary case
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

theorem short_binary (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) (ha : a p=2^e) (ht : k/e=2) :
    let Y := a d-a (d-1)
    let B := a (d-1)/a (p-1)
    let j := k%e
    ¬d.Prime ∧ 129≤Y ∧ p+1<4*Y^2 ∧ 64∣B ∧
      (2*Y≤B → 64*2^(e-j)<Y ∧ 2^(e-j)*B<Y^2 ∧ B^2<2^j*Y) := by
  intro Y B j
  have hv := (coprime_drop hu hp hi hs ha (b:=1) ht).2
  have h₀ := short_control hu hp hi Nat.prime_two hs ha ht hv
  obtain ⟨h₁,h₂⟩ := scale_floor hu hp hi
  obtain ⟨h₃,h₄⟩ := scale_two hu hp hi hs ha
  have h₅ := Nat.dvd_gcd h₃ h₄
  have h₆ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right B
    (Nat.pow_pos (by decide : 0<2) : 0<2^j)) h₅
  obtain ⟨he,_,_,_,_⟩ := common_test hu hp hi Nat.prime_two hs ha (one_dvd _) (one_dvd _)
  have h₇ : 2≤2^(e-j) := by
    have : j<e := Nat.mod_lt k he
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤e-j by omega)
  have h₈ : 2*Y≤B → 64*2^(e-j)<Y := by
    intro hb
    obtain ⟨_,_,h₉,h₁₀⟩ := h₀.2 hb
    exact (Nat.mul_le_mul_right _ h₆).trans_lt (h₉.trans h₁₀)
  have h₉ : 129≤Y := by
    by_cases hb : 2*Y≤B
    · have := h₈ hb
      omega
    change p+1≤2*B at h₂
    omega
  have h₁₀ : ¬d.Prime := by
    intro hd
    have := OMA.A211384.prime_increment d (by
      by_contra! h
      exact bounded _ (by omega) hu) hd
    unfold Y at h₉
    omega
  have h₁₁ : B<2*Y^2 := h₀.1
  change p+1≤2*B at h₂
  exact ⟨h₁₀,h₉,by omega,h₃,fun hb => ⟨h₈ hb,(h₀.2 hb).1,(h₀.2 hb).2.1⟩⟩

end A211384Track20
#print axioms A211384Track20.short_binary
