import A211384CrossingSum
import A211384OddSquare
import A211384Joint

/-!
# Bidirectional restrictions at square equality

Suppose a(p²)=X² for X=a(p), and let 1 ≤ r with r² < p. Put
E=X−a(p−r), F=a(p+r)−X, W=a(p²)−a(p²−r²). Both endpoint index
divisibilities impose congruences on W, while every crossing
from p to p+r increases W by more than a(p+1)−X.
-/

namespace A211384CrossingLeft
open Finset OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384CrossingSum A211384Joint

set_option maxHeartbeats 1000000

def before (p r : ℕ) := (offsets p).filter (fun s => s ≤ r)

private theorem telescope (p k : ℕ) (hk : 1 ≤ k) :
    (∑ s ∈ Icc 2 k, width p s) + a (p^2-k^2) = a (p^2-1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Icc_succ_top (by omega),add_assoc,width,Nat.add_sub_cancel]
    have h := increasing.monotone (Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.le_succ k) 2) (p^2))
    rw [Nat.sub_add_cancel h]
    exact ih

theorem cost_before {p r : ℕ} (hp : 0 < p) (hr : 1 ≤ r) (he : a (p^2) = (a p)^2) :
    #(before p r) * (a (p+1) - a p + 1) < gap p r := by
  have hsub : before p r ⊆ Icc 2 r := by
    intro s hs
    obtain ⟨hu,hv⟩ := mem_filter.mp hs
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hu).1).1,hv⟩
  have hsum : ∑ _ ∈ before p r, (a (p+1) - a p + 1) ≤
      ∑ s ∈ before p r, width p s := by
    apply sum_le_sum
    intro s hs
    have h₂ := (mem_Icc.mp (hsub hs)).1
    have h₃ := increasing.monotone (show p+1 ≤ p+s by omega)
    have h₄ := cost (mem_filter.mp hs).1 he
    omega
  rw [sum_const,smul_eq_mul] at hsum
  have h₁ := hsum.trans (sum_le_sum_of_subset hsub)
  have h₂ := telescope p r hr
  have h₃ := increasing (Nat.sub_lt (pow_pos hp 2) (by decide : 0 < 1))
  unfold gap
  omega

theorem left_le {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr : 1 ≤ r) (hr' : r^2 < p) (he : a (p^2) = (a p)^2) :
    gap p r ≤ (left p r)^2 := by
  by_cases hr1 : r = 1
  · subst r
    have hu := A211384GapDescent.equality hp hp3 he
    simp [gap,left,hu,OMA.A211384.prime_increment p hp3 hp]
  by_contra! h
  obtain ⟨_,ht,hv',_⟩ := residues hp hp3 he hr hr'
  have hv := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hv'.symm.dvd'
  unfold left at h hv
  have hi := increasing (show p-r < p-1 by omega)
  have hp' := OMA.A211384.prime_increment p hp3 hp
  have he' : a p-a (p-r) < (a p-a (p-r))^2 := by
    have : 1 < a p-a (p-r) := by omega
    nlinarith
  omega

theorem fourth {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr : 1 ≤ r) (hr' : r^2 < p) (he : a (p^2) = (a p)^2) :
    #(before p r)^2 * a p < (left p r)^4 := by
  have hd := (A211384OddSquare.signed hp hp3 (by decide : 2 ≤ 2) he
    (A211384GapDescent.equality hp hp3 he)).2.1
  have h := (cost_before hp.pos hr he).trans_le (left_le hp hp3 hr hr' he)
  calc
    _ ≤ #(before p r)^2 * (a (p+1)-a p+1)^2 :=
      Nat.mul_le_mul_left _ (hd.le.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))
    _ = (#(before p r) * (a (p+1)-a p+1))^2 := (mul_pow ..).symm
    _ < ((left p r)^2)^2 := Nat.pow_lt_pow_left h (by decide)
    _ = _ := by ring

/-- Every prime crossing has an exact cost. -/
theorem identity {p s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hs : s ∈ offsets p)
    (he : a (p^2) = (a p)^2) :
    (width p s - (right p s - 1)) * a (p+s) =
      a p * right p s + gap p s := by
  obtain ⟨hs₁,ht⟩ := mem_filter.mp hs
  obtain ⟨hs₂,hs₃⟩ := mem_Icc.mp hs₁
  have hs₄ : s^2 < p := by
    refine lt_of_le_of_ne (by rw [sq]; exact Nat.le_sqrt.mp hs₃) ?_
    exact fun h => Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (by rwa [h])
  obtain ⟨u,hu,hu',h₁,_,_,h₂⟩ := adjacent hp hp3 he hs₂ hs₄ ht
  have h₃ := increasing.monotone (Nat.sub_le (p^2) ((s-1)^2))
  have h₄ := increasing.monotone
    (Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.sub_le s 1) 2) (p^2))
  have h₅ := OMA.A211384.prime_increment (p+s) (by omega) ht
  have h₆ := increasing (show p < p+s by omega)
  have hc : width p s - (right p s - 1) + u = a p := by
    unfold gap at h₂
    unfold width right
    omega
  have h₇ : a (p+s) = a p + right p s := (Nat.add_sub_of_le h₆.le).symm
  have h₈ : u * a (p+s) + gap p s = (a p)^2 := by
    rw [mul_comm u,← h₁,← he]
    unfold gap
    omega
  have h₉ := congrArg (fun x => x * a (p+s)) hc
  rw [add_mul] at h₉
  have h₁₀ : a p * a (p+s) = (a p)^2 + a p * right p s := by
    rw [h₇, mul_add, sq]
  omega

private theorem compare {X Y V F W G : ℕ}
    (h : (W-(F-1))*Y = X*F+G) (h₁ : X+F = Y)
    (h₂ : F ≤ V) (h₃ : F-1 ≤ W) :
    (F-1)*(X+V) + X*F ≤ W*(X+V) := by
  have hv : Y ≤ X+V := by omega
  have := Nat.mul_le_mul_left (W-(F-1)) hv
  rw [h,Nat.sub_mul] at this
  have := Nat.mul_le_mul_right (X+V) h₃
  omega

/-- Writing S = ∑ F, T = S−#primes, total width exceeds T + XS/(X+S). -/
theorem budget {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    (he : a (p^2) = (a p)^2) :
    let S := ∑ s ∈ before p r, right p s
    let T := ∑ s ∈ before p r, (right p s-1)
    (1+T)*(a p+S) + a p*S ≤ gap p r*(a p+S) := by
  let S := ∑ s ∈ before p r, right p s
  let T := ∑ s ∈ before p r, (right p s-1)
  have hsub : before p r ⊆ Icc 2 r := by
    intro s hs
    obtain ⟨hu,hv⟩ := mem_filter.mp hs
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hu).1).1,hv⟩
  have hsum : T*(a p+S) + a p*S ≤ (∑ s ∈ before p r, width p s)*(a p+S) := by
    unfold T S
    rw [sum_mul,mul_sum,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro s hs
    have hs' := (mem_filter.mp hs).1
    apply compare (identity hp hp3 hs' he) (Nat.add_sub_of_le (increasing.monotone (Nat.le_add_right p s)))
    · exact single_le_sum (f:=right p) (fun _ _ => Nat.zero_le _) hs
    · have h := cost hs' he
      unfold right
      omega
  have h₁ := sum_le_sum_of_subset (f:=width p) hsub
  have h₂ := telescope p r hr
  have h₃ := increasing (Nat.sub_lt (pow_pos hp.pos 2) (by decide : 0 < 1))
  have h₄ : 1 + ∑ s ∈ before p r, width p s ≤ gap p r := by unfold gap; omega
  have h₅ := Nat.mul_le_mul_right (a p+S) h₄
  rw [add_mul] at h₅
  change (1+T)*(a p+S) + a p*S ≤ gap p r*(a p+S)
  rw [add_mul]
  omega

theorem golden {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr : 1 ≤ r) (hr' : r^2 < p) (he : a (p^2) = (a p)^2) :
    let T := ∑ s ∈ before p r, (right p s-1)
    T^2 + a p*T < (a p)^2 := by
  let S := ∑ s ∈ before p r, right p s
  let T := ∑ s ∈ before p r, (right p s-1)
  have hgap := (residues hp hp3 he hr hr').2.1
  have h := budget hp hp3 hr he
  have hh : (1+T)*(a p+S) + a p*S ≤ gap p r*(a p+S) := h
  have ht : T ≤ S := sum_le_sum (fun i _ => Nat.sub_le ..)
  have h₁ := Nat.mul_lt_mul_of_pos_right hgap (show 0 < a p+S by omega)
  change T^2 + a p*T < (a p)^2
  clear * - h₁ ht hh
  nlinarith [Nat.mul_le_mul_left T ht]


private theorem slope {X Y B F W G g : ℕ} (hx : 0 < X)
    (h : (W-(F-1))*Y = X*F+G) (h₁ : X+F = Y)
    (h₂ : B ≤ Y) (h₃ : g+X < B) :
    2*g*X ≤ W*B := by
  have h₆ : Y*g ≤ B*F := by
    rw [← h₁]
    nlinarith [Nat.mul_le_mul_left X (show g ≤ F by omega),
      Nat.mul_le_mul_left F (show g+X ≤ B by omega)]
  have h₇ : g*X ≤ (W-(F-1))*B := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Y by omega)
    rw [mul_right_comm _ B,h]
    nlinarith [Nat.mul_le_mul_left X h₆]
  have h₈ : g*X ≤ (F-1)*B := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.sub_mul] at h₇
  rw [two_mul,add_mul]
  omega

/-- Twice the crossing count is strictly smaller than the common
divisor of the top-half predecessors from CrossingSum.common. -/
theorem twice {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) :
    2 * #(offsets p) < a (p+1) / (a (p+1)).gcd (a p+1) := by
  let g := (a (p+1)).gcd (a p+1)
  have h₁ : g ∣ a (p+1) := Nat.gcd_dvd_left ..
  have h₂ : g ∣ a p+1 := Nat.gcd_dvd_right ..
  have h₃ := (A211384OddSquare.signed hp hp3 (by decide : 2 ≤ 2) he
    (A211384GapDescent.equality hp hp3 he)).1
  have h₄ := Nat.le_of_dvd (by omega : 0 < a (p+1)-(a p+1)) (Nat.dvd_sub h₁ h₂)
  have hx := positive p hp.pos
  have hsum : ∑ _ ∈ offsets p, (2*g*a p) ≤ ∑ s ∈ offsets p, width p s*a (p+1) := by
    apply sum_le_sum
    intro s hs
    obtain ⟨hs',_⟩ := mem_Icc.mp (mem_filter.mp hs).1
    apply slope hx (identity hp hp3 hs he)
      (Nat.add_sub_of_le (increasing.monotone (Nat.le_add_right p s)))
      (increasing.monotone (by omega)) (by omega)
  rw [sum_const,smul_eq_mul,← sum_mul] at hsum
  have hw := total hp.one_lt
  have hc := (A211384SquareInterval.equality hp hp3 (A211384GapDescent.equality hp hp3 he) he).1
  have he' : a (p^2) = a (p*(p-1))+a p := by
    rw [he,hc,OMA.A211384.prime_increment p hp3 hp]; ring
  have hw' : ∑ s ∈ offsets p, width p s < a p := by omega
  have h := hsum.trans_lt (Nat.mul_lt_mul_of_pos_right hw' (positive _ (by omega)))
  apply Nat.lt_of_mul_lt_mul_left (show g * (2 * #(offsets p)) < g * (a (p+1) / g) from ?_)
  rw [Nat.mul_div_cancel' h₁]
  apply Nat.lt_of_mul_lt_mul_right (show g * (2 * #(offsets p))*a p < a (p+1)*a p from ?_)
  rw [mul_comm (a (p+1)), show g * (2 * #(offsets p))*a p = #(offsets p)*(2*g*a p) by ring]
  exact h

end A211384CrossingLeft
