import A211384EdgeLinear

/-!
# A second prime at twice the previous prime minus one

When 2m−1 is prime the quotient at 2m−2 must be three. A quotient
of two would put a(4m−4) below a(2m). The next two steps sum to
three, so minimality forces 4m−3 to be prime.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
set_option maxHeartbeats 2000000

theorem follow {m N : ℕ} (hm : 13≤ m) (hp : (2*m-1).Prime)
    (ha : a (2*m)=2*a (2*m-1)+1) (hw : mult 2 (2*m-1)=3)
    (hn : 4*m-2<N) (he : ¬Earlier N) :
    mult 2 (2*m-2)=3 ∧ (4*m-3).Prime ∧
      a (4*m-3)=3*a (2*m-2)+1 ∧ 2*a (4*m-3)+7=3*a (2*m) := by
  have h₀ := (prime_nine hm hp ha hw).2.1
  have h₁ := OMA.A211384.prime_increment (2*m-1) (by omega) hp
  rw [show 2*m-1-1=2*m-2 by omega] at h₁
  have h₂ := increasing (show 2*m<2*(2*m-2) by omega)
  rw [mult_eq 2 (2*m-2)] at h₂
  have h₃ : mult 2 (2*m-2)=3 := by
    rcases h₀ with h|h
    · rw [h] at h₂;omega
    exact h
  have h₄ := increasing (show 2*(2*m-2)<4*m-3 by omega)
  have h₅ := increasing (show 4*m-3<2*(2*m-1) by omega)
  rw [mult_eq 2 (2*m-2),h₃] at h₄
  rw [mult_eq 2 (2*m-1),hw] at h₅
  have h₆ : a (4*m-3)=3*a (2*m-2)+1 := by
    by_contra! h
    apply he
    refine ⟨4*m-2,hn,by omega,?_,by omega,by omega,?_⟩
    · intro hq
      rcases (Nat.dvd_prime hq).mp (show 2∣4*m-2 by omega) with h|h <;> omega
    rw [show 4*m-2-1=4*m-3 by omega,show 4*m-2=2*(2*m-1) by omega,mult_eq,hw]
    omega
  refine ⟨h₃,?_,h₆,by omega⟩
  by_contra! h
  apply he
  refine ⟨4*m-3,by omega,by omega,h,by omega,by omega,?_⟩
  rw [show 4*m-3-1=2*(2*m-2) by omega,mult_eq,h₃,h₆]

theorem follow_least {k d : ℕ} (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (hu : Bad (k*d)) (he : d-1∣k*d-1) (hv : mult 2 d=2)
    (hs : rise k d≤2) (hl : 2*a d≤5*a (d-1)) (hn : ¬Earlier (k*d))
    (hp : (d-1).Prime) :
    mult 2 (d-2)=3 ∧ (2*d-3).Prime ∧ 2*a (2*d-3)+7=3*a d := by
  obtain ⟨_,ha,_,hw,_⟩ := double_edge hk hd hc hu he hv hs hl hn
  obtain ⟨m,h,hm,_⟩ := least_edge hk hd hc hu he hv hs hl hn
  subst d
  have h₀ := Nat.mul_le_mul_right (2*m) hk
  obtain ⟨h₁,h₂,_,h₃⟩ := follow (by omega) hp ha hw (by omega : 4*m-2<k*(2*m)) hn
  rw [show 2*(2*m)=4*m by omega]
  exact ⟨h₁,h₂,h₃⟩

#print axioms follow_least
end A211384Edge
