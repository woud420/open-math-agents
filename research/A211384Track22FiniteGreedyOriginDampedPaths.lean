import A211384Track22FiniteGreedyOriginDampedDelta

/-!
# Every common lifted prime furnishes an earlier large multiplier on the other side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {B : Nat}

theorem origin_upper_any (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (hr : IsPrime (z/i)) (ht : IsPrime t)
    (hd : t∣originUpperDamped p q z (Nat.lcmUpto b) i) :
    ∃ v n,0<v ∧ v∣i ∧ 0<n ∧ b<t^n ∧
      ((t^n∣multiplier (p*v) ∧ t^n∣cofaceFree p z v) ∨
      (t^n∣multiplier (q*p*v) ∧ t^n∣residual (Q q (p*v)) (Q q z) ∧ t^n∣cofaceAsk q p z v)) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  let B := Nat.lcmUpto b
  have hu : 0<originUpperDamped p q z B i :=
    Nat.pos_of_dvd_of_pos (origin_upper_damped_div hp' hq' hz hi.1 hi.2.2)
      (origin_upper_active hp' hq' hz hi.1 hi.2.2)
  have hh : 0<originDamped p z B i := origin_damped_pos hp' hi.1
  by_cases hv : (originDamped p z B i).factorization t<(originUpperDamped p q z B i).factorization t
  · obtain ⟨v,n,h₁,h₂,h₃,h₄,h₅⟩ := origin_damped_cut hp hq hz hi ht hv
    exact ⟨v,n,h₁,h₂,h₃,h₄,.inr h₅⟩
  have he := ((prime_iff.mp ht).dvd_iff_one_le_factorization hu.ne').mp hd
  have hx := ((prime_iff.mp ht).dvd_iff_one_le_factorization hh.ne').mpr
    (le_trans he (Nat.le_of_not_lt hv))
  have h₀ : t∣originDelta (originDamped p z B) {i} i := by
    simpa [originDelta,residual] using hx
  have hn : i∈primeRows z := by
    exact (prime_rows_iff hz).mpr ⟨hi,hr⟩
  obtain ⟨v,n,h₁,h₂,_,h₃,h₄,h₅⟩ := origin_delta_witness hp hz
    (Finset.singleton_subset_iff.mpr hn) (Finset.mem_singleton_self _) ht h₀
  exact ⟨v,n,h₁,h₂,h₃,h₄,.inl h₅⟩

def OriginPath (p q z b i j : Nat) :=
  ∃ t u v n m,IsPrime t ∧ 0<u ∧ u∣i ∧ 0<n ∧ b<t^n ∧
    t^n∣multiplier (q*p*u) ∧ t^n∣residual (Q q (p*u)) (Q q z) ∧ t^n∣cofaceAsk q p z u ∧
    0<v ∧ v∣j ∧ 0<m ∧ b<t^m ∧
    ((t^m∣multiplier (p*v) ∧ t^m∣cofaceFree p z v) ∨
    (t^m∣multiplier (q*p*v) ∧ t^m∣residual (Q q (p*v)) (Q q z) ∧ t^m∣cofaceAsk q p z v))

theorem origin_path (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : PrimeCut z i) (hj : PrimeCut z j) (ht : IsPrime t)
    (hh : (originDamped p z (Nat.lcmUpto b) i).factorization t <
      (originUpperDamped p q z (Nat.lcmUpto b) i).factorization t)
    (hd : t∣originUpperDamped p q z (Nat.lcmUpto b) j) :
    OriginPath p q z b i j := by
  obtain ⟨u,n,hu,hu',hn,hn',h₁,h₂,h₃⟩ := origin_damped_cut hp hq hz hi.1 ht hh
  obtain ⟨v,m,hv⟩ := origin_upper_any hp hq hz hj.1 hj.2 ht hd
  exact ⟨t,u,v,n,m,ht,hu,hu',hn,hn',h₁,h₂,h₃,hv⟩

end A211384Rounding
#print axioms A211384Rounding.origin_path
