import A211384Reflect19Divisor
import A211384AP19Verified

/-!
# A quadratic lower bound through the first 101 prime cofactors

If 3≤k≤101 then a(kp)>a(k)a(p) for every p≥600.
Thus an aligned pair with prime cofactor k in this range satisfies
a(k)²≤U and the strict quotient drop holds even for prime k.
-/

namespace A211384Reflect19

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global
set_option maxHeartbeats 2500000

variable {n p q l V c i j r s R k : ℕ}


namespace Aligned
open A211384GreedyTable.Fifth A211384Bit19
set_option maxRecDepth 48000
set_option maxHeartbeats 9000000

private theorem below (hk : k≤ i) (hi : 0< i) (hi' : i≤2500000) (hc : table5 i<c)
    (hp : 0<p) (hg : c*a p≤a (k*p)) : a k*a p<a (k*p) := by
  rw [table_eq i hi hi'] at hc
  exact (Nat.mul_lt_mul_of_pos_right ((increasing.monotone hk).trans_lt hc) (pos _ hp)).trans_le hg

theorem small_growth (hk : 3≤k) (hk' : k≤101) (hp : 600≤p) :
    a k*a p<a (k*p) := by
  have hv := Nat.mul_le_mul_right p hk
  have h₀ := A211384AP19.six (by omega : 155≤p) (by omega : 12*p≤5*(3*p))
  by_cases h : k≤3
  · exact below h (by decide) (by decide) (by decide +kernel : table5 3<6) (by omega)
      (h₀.le.trans (increasing.monotone hv))
  have h₁ := thirty (by omega : 10≤p)
  by_cases h' : k≤7
  · exact below h' (by decide) (by decide) (by decide +kernel : table5 7<30) (by omega)
      (h₁.trans (increasing.monotone (Nat.mul_le_mul_right _ (by omega))))
  have h₂ := eightfold hp
  by_cases hh : k≤15
  · exact below hh (by decide) (by decide) (by decide +kernel : table5 15<150) (by omega)
      (h₂.trans (increasing.monotone (Nat.mul_le_mul_right _ (by omega))))
  have h₃ := thirty (by omega : 10≤4*p)
  by_cases hh' : k≤31
  · have := increasing.monotone (Nat.mul_le_mul_right p (show 16≤k by omega))
    rw [show 4*(4*p)=16*p by omega] at h₃
    exact below hh' (by decide) (by decide) (by decide +kernel : table5 31<900) (by omega) (by omega)
  have h₄ := thirty (by omega : 10≤8*p)
  by_cases hl : k≤51
  · have := increasing.monotone (Nat.mul_le_mul_right p (show 32≤k by omega))
    rw [show 4*(8*p)=32*p by omega] at h₄
    exact below hl (by decide) (by decide) (by decide +kernel : table5 51<4500) (by omega) (by omega)
  by_cases hm : k≤63
  · have ht := over400 (by omega : 600≤4*p) (n:=k*p)
      (by have := Nat.mul_le_mul_right p (show 52≤k by omega);omega)
    exact below hm (by decide) (by decide) (by decide +kernel : table5 63<12000) (by omega) (by omega)
  have h₅ := thirty (by omega : 10≤4*(4*p))
  by_cases hn : k≤95
  · have := increasing.monotone (Nat.mul_le_mul_right p (show 64≤k by omega))
    rw [show 4*(4*(4*p))=64*p by omega] at h₅
    exact below hn (by decide) (by decide) (by decide +kernel : table5 95<27000) (by omega) (by omega)
  have ht := over36 A211384AP19.six (by omega : 600≤4*(4*p))
  have := increasing.monotone (Nat.mul_le_mul_right p (show 96≤k by omega))
  rw [show 6*(4*(4*p))=96*p by omega] at ht
  exact below hk' (by decide) (by decide) (by decide +kernel : table5 101<32400) (by omega) (by omega)

theorem square_through_101 (h : Aligned n p q l V)
    (hk : (l+1).Prime) (hl : 2≤l) (hl' : l≤100) :
    a (l+1)^2≤V+1 ∧ mult (q-p) (l+1)+ (a q-a p) ≤ mult (q-p) l := by
  have hp : 600≤p := by
    by_contra! hh
    have ht := Nat.mul_le_mul (show l+1≤101 by omega) hh.le
    exact bounded n (by rw [h.first];omega) h.bad
  have hv := small_growth (by omega : 3≤l+1) (by omega) hp
  rw [←h.first,h.top,mul_comm (a p)] at hv
  have hx := Nat.lt_of_mul_lt_mul_right hv
  obtain ⟨B,D,hf⟩ := h.fall
  refine ⟨(hf.prime hk (by omega)).2.2.resolve_left hx.ne',?_⟩
  obtain ⟨hb,hd,_,_⟩ := hf.exact (by omega)
  have ht : B<D := hb.lt_of_ne (by
    intro hz
    have hh := (hf.strict (by omega)).2.1.mp (by rw [hf.head,hf.prior,hz])
    have := hf.left
    rw [hh.1,mul_one] at this
    omega)
  rw [Nat.add_sub_cancel] at hd
  have := Nat.le_mul_of_pos_left (a q-a p) (show 0<D-B by omega)
  have := hf.zero
  omega

end Aligned
end A211384Reflect19
#print axioms A211384Reflect19.Aligned.small_growth
#print axioms A211384Reflect19.Aligned.square_through_101
