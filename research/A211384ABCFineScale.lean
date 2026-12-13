import A211384ABCFine
import A211384BridgeCubic

/-!
# A common scale for all small parameters in a square exception

Take the largest natural N whose one hundred millionth power is at
most H. Every parameter allowed by that bound fits simultaneously.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective A211384Bridge Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 2800000

set_option exponentiation.threshold 10000000000000
theorem uniform_scale :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let X := a p
      let Y := a (p-1)
      let A := a (p^2)
      let B := a (p^2-1)
      let H := (A-X)/(X*Y)
      A < mass (A*B) (X*Y) 5 ^ 10000000000000 ∨
      ∃ N D K Z I C : ℕ, 100≤N ∧ N^100000000≤H ∧
        (∀ m : ℕ, m^100000000 ≤ H → m≤N) ∧
        (heightThreshold (1/1000):ℝ) ≤ L H / 10 ∧ Avoid X H ∧
        X=Y+1 ∧ A=X*(Y*H+1) ∧ B=Y*(X*H+1) ∧
        H^3≤N*X ∧ X≤N*H^3 ∧ 0<D ∧ D≤N ∧ 0<K ∧ K≤N ∧
        H^2-1 ∣ D*(H*(X+Y)+1) ∧ D*(X*H+1)=(H+1)*K*Z^6 ∧
        I≤N ∧ D*(Y*H+1)=(H-1)*I*C^6 := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (heightThreshold (1/10000000000000) : ℝ)),
    h.eventually (eventually_ge_atTop (25000000000000*L 2)),
    h.eventually (eventually_ge_atTop (40*(heightThreshold (1/1000) : ℝ))),
    eventually_ge_atTop 3,avoid_cubic] with p ht hl hη hp₀ hs hp hu X Y A B H
  by_cases hm : A < mass (A*B) (X*Y) 5 ^ 10000000000000
  · exact .inl hm
  have hx : X=Y+1 := OMA.A211384.prime_increment p hp₀ hp
  have hy : 0<Y := pos (p-1) (by omega)
  obtain ⟨J,_,ha,hb⟩ := split_square hp hp₀ hu
  have hH : H=J := by
    unfold H X Y A
    rw [ha,mul_add,mul_one,←mul_assoc,Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (Nat.mul_pos (pos p hp.pos) hy)]
  rw [←hH] at ha hb
  obtain ⟨hlo,_,hav⟩ := (hs hp hu H ha).resolve_left fun h' => hm (h'.trans_le
    (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  have hh : 1<H := by
    by_contra! h
    have h₀ := Nat.pow_le_pow_left h 100
    rw [one_pow] at h₀
    have h₁ : 1≤(a p)^32 := Nat.one_le_pow _ _ (pos p hp.pos)
    omega
  have h₁ : L p ≤ L X := lmono hp.pos (increasing.id_le p)
  have h₂ := lmono (pow_pos (pos p hp.pos) 32) hlo.le
  rw [lpow,lpow] at h₂
  norm_num at h₂
  have h₃ : 40*(heightThreshold (1/1000) : ℝ) ≤ L (a p) := le_trans hη h₁
  have h₄ : (heightThreshold (1/1000) : ℝ) ≤ L H/10 := by
    linarith only [h₂,h₃,lpos hh]
  let s := (Finset.range (H+1)).filter fun n : ℕ => n^100000000 ≤ H
  have h₅ : s.Nonempty := ⟨1,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by simpa using hh.le⟩⟩
  let m := s.max' h₅
  obtain ⟨N,D,K,Z,I,C,hn,hn',hd,hw⟩ := fine_scale hx hy hh ha hb
    (le_trans ht h₁) (le_trans hl h₁) hm (Finset.mem_filter.mp (s.max'_mem h₅)).2
  refine .inr ⟨N,D,K,Z,I,C,hn,hn',?_,h₄,hav,hx,ha,hb,hw⟩
  intro i hi
  have hi' := (Nat.le_self_pow (by decide : 100000000≠0) i).trans hi
  exact (Finset.le_max' s i (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),hi⟩)).trans hd

#print axioms uniform_scale
end A211384ABC
