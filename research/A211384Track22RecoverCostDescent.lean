import A211384Track22RecoverCostFinal

/-!
# Separating the classification and recovery hypotheses in the descent
-/

namespace A211384Rounding.LastFall

theorem triple_return_descent {N : ℕ} (h : ¬Prior N)
    (classify : ∀ n z x y, n < N → FirstTie n z x y → ¬Earlier n →
      ∃ q b : ℕ, x=2*z ∧ y=3*q ∧ q.Prime ∧ 6630 ≤ z ∧ 2*z ≤ q ∧
        Q 2 (3*q) < Q 2 z ∧ b=(2*z+2)/3 ∧ (z ≤ 174756 ∨ 9*(2*b-z)+5 ≤ Q 2 b))
    (stop : ∀ n z q b i, n < N → FirstTie n z (2*z) (3*q) → q.Prime →
      6630 ≤ z → 2*z ≤ q → Q 2 (3*q) < Q 2 z → b=(2*z+2)/3 →
      z < i → i ≤ 2*b → ShiftTriple i → Q 2 i < Q 2 (i-1) →
      a (2*b) ≤ 18*a i → 4*a b < a i-a (i-1) → 7281*Q 2 i < Q 2 z →
      ∃ v, 3*z ≤ v ∧ v < 3*q ∧ bothBounds n 2 i (Q 2 i) (v-i) ≤ Q 2 z) :
    Earlier N := by
  obtain ⟨n,z,x,y,hn,hh⟩ := earliest_tie h
  by_contra he
  have hs : ¬ Earlier n := by
    rintro ⟨j,hj,hj'⟩
    exact he ⟨j,hj.trans hn,hj'⟩
  obtain ⟨q,b,rfl,rfl,hp,hz,hu,hd,hb,hc⟩ := classify n z x y hn hh hs
  obtain ⟨i,hx,hy,hi,hf,ha,hj,hm,hv⟩ := hh.cost_final hp hz hu hd hb hc
  obtain ⟨v,hl,hr,hg⟩ := stop n z q b i hn hh hp hz hu hd hb hx hy hi hf ha hj hm
  exact ((hv v hl hr).2 hs).not_ge hg

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.triple_return_descent
