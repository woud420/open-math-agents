import A211384GreedyMixedSplit

/-!
# An upper bound for the last jump at an arbitrary subproduct
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem Tight.prime {n p : ℕ} (h : Tight n) (hp : p.Prime) (hd : p∣n) :
    3≤p ∧ p-1∣n-1 ∧ a p=a (p-1)+1 := by
  have hn := h.bad.1
  have hv := primeLinks_mem (show n≠0 by omega) hp hd
  have h₀ := (h.links _ hv).2.2
  have h₁ := h.sub hd
  simp only [primeLinks,pack,Nat.primeFactorsList_prime hp,List.map_cons,List.map_nil,
      base,List.prod_cons,List.prod_nil,mul_one] at h₁
  refine ⟨?_,h₀,h₁.symm⟩
  have := hp.two_le
  by_contra! h'
  have : p=2 := by omega
  subst p
  exact (by decide : a (2-1)+1≠a 2) h₁

theorem Tight.last {n x q : ℕ} (h : Tight n) (hq : q.Prime) (hd : q*x∣n) :
    a ((q-1)*x)=a (q-1)*a x := by
  have hn := h.bad.1
  have hx := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd (by omega))
  obtain ⟨hl,h₀,h₁⟩ := h.prime hq ((dvd_mul_right ..).trans hd)
  obtain ⟨c,w,hc,hw,he,_,_,_,_⟩ :=
    cross_lift hx (by omega) (show q-1<q by omega) ((dvd_mul_left ..).trans hd) h₀ h.bad
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_right (show q-1<q by omega) hx)
  rw [he,h.mul hd,h₁,mul_comm (a x)] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₂
  have h₄ := Nat.le_mul_of_pos_right (a (q-1)) hc
  rw [he,show a (q-1)*c=a (q-1) by omega,mul_comm]

theorem Tight.jump {n x q : ℕ} (h : Tight n) (hq : q.Prime) (hd : q*x∣n) (hx : 1<x) :
    a (q*x)-a (q*x-1)<a x := by
  have h₀ := (h.prime hq ((dvd_mul_right ..).trans hd)).2.2
  have h₁ := increasing (show (q-1)*x<q*x-1 by
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left x hq.pos
    omega)
  rw [h.last hq hd] at h₁
  rw [h.mul hd,h₀,add_mul,one_mul]
  have := pos x (by omega)
  omega

theorem Tight.gap {p m : ℕ} (h : Tight (p*m)) (hp : p.Prime) :
    a (p-1)∣(a m-a (m-1))-1 := by
  obtain ⟨hp₀,hd,he⟩ := h.prime hp (dvd_mul_right ..)
  have h₀ : 0<m := Nat.pos_of_mul_pos_left (lt_trans Nat.zero_lt_one h.bad.1)
  have h₁ : p-1∣m-1 := by
    have := Nat.le_mul_of_pos_left m hp.pos
    have h' := Nat.dvd_sub hd (dvd_mul_right (p-1) m)
    rwa [Nat.sub_mul,one_mul,show p*m-1-(p*m-m)=m-1 by omega] at h'
  have h₂ := term_dvd hd
  have h₃ := h.bad.2.2.2.2
  rw [h.mul (dvd_refl _),he,add_mul,one_mul] at h₃
  have h₄ := Nat.dvd_sub h₂ (dvd_mul_right (a (p-1)) (a m))
  rw [show a (p*m-1)-a (p-1)*a m=a m-1 by omega] at h₄
  rw [Nat.sub_right_comm]
  exact Nat.dvd_sub h₄ (term_dvd h₁)

#print axioms Tight.jump
#print axioms Tight.gap
end A211384Greedy
