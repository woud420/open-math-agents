import A211384SuperTripleInteriorPrimePower

/-!
# A uniform bound for the logarithmic gain at all prime powers in a short interval
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

open Finset Uniform.Grid

open Classical in
noncomputable def charge (d : ℕ) := if IsPrimePow d then f d-f (d-1) else 0

theorem charge_nonneg (hd : 1<d) : 0≤charge d := by
  unfold charge
  split
  · exact sub_nonneg.mpr (f_mono (by omega) (by omega))
  exact le_rfl

theorem apart (hx : IsPrimePow x) (hy : IsPrimePow y)
    (h : x.minFac=y.minFac) (ho : x<y) : 2*x≤y := by
  obtain ⟨i,hi⟩ := prime_power_form hx
  obtain ⟨j,hj⟩ := prime_power_form hy
  rw [h] at hi
  have hp := Nat.minFac_prime (show y≠1 by
    obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff y).mp hy
    exact hpk ▸ (one_lt_pow₀ hp.one_lt hk.ne').ne')
  have h₀ : i<j := by
    by_contra! hh
    exact ho.not_ge (hj.trans_le ((Nat.pow_le_pow_right hp.pos
      (Nat.succ_le_succ hh)).trans_eq hi.symm))
  calc
    _ ≤ y.minFac*x := Nat.mul_le_mul_right _ hp.two_le
    _ = y.minFac^(i+1+1) := by rw [hi,pow_succ' y.minFac (i+1)]
    _ ≤ _ := (Nat.pow_le_pow_right hp.pos (by omega : i+1+1≤j+1)).trans_eq hj.symm

theorem bounded :
    ∃ B : ℝ, 0≤B ∧ ∀ b c : ℕ, 2≤b → c≤2*b → ∑ d ∈ Ioc b c, charge d ≤ B := by
  classical
  obtain ⟨C,hC,h⟩ := scaled
  let w (p : ℕ) := 1/(p:ℝ)^2
  have hs : Summable w := Real.summable_one_div_nat_pow.mpr (by decide)
  have hw (p : ℕ) : 0≤w p := by unfold w; positivity
  refine ⟨C*∑' p, w p,mul_nonneg (by positivity) (tsum_nonneg hw),?_⟩
  intro b c hb hc
  let s := (Ioc b c).filter IsPrimePow
  have hi : Set.InjOn Nat.minFac s := by
    intro x hx y hy he
    obtain ⟨hx',hp⟩ := mem_filter.mp hx
    obtain ⟨hy',hq⟩ := mem_filter.mp hy
    obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx'
    obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy'
    rcases lt_trichotomy x y with ho|ho|ho
    · have := apart hp hq he ho
      omega
    · exact ho
    have := apart hq hp he.symm ho
    omega
  calc
    _ = ∑ d ∈ s, (f d-f (d-1)) := by
      unfold s
      rw [sum_filter]
      rfl
    _ ≤ ∑ d ∈ s, C*w d.minFac := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hd'⟩ := mem_filter.mp hd
      exact weight C h (by have := (mem_Ioc.mp hd).1; omega) hd'
    _ = C*∑ p ∈ s.image Nat.minFac, w p := by rw [sum_image hi,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ (fun p _ => hw p)) (by positivity)

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.apart
#print axioms SuperGrowth.Triple.Interior.bounded
