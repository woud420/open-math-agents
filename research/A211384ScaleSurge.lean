import A211384ScaleRecord

/-!
# The interval following any earlier unit step

Write D=J(x), E=J(y) for a first exceptional pair.
If D>1 and J(u)=1 for 2≤u<y, then
  a(y)>E a(u)+DE(y−u).
The final jump contributes only E. Hence an interior index i satisfies
  (y−u−1)(J(i)−DE)>(E−1)a(u)+E(D−1).
This index lies strictly before y and obeys the same lower bound on
its proper-divisor lcm. If all indices lie below 2u and the right
hand side is large, such an i cannot be a prime power.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 800000

variable {x y n u i p k : ℕ}

theorem FirstLightPair.unit_floor (h : FirstLightPair x y)
    (hu : 2≤u) (hl : u<y) (hu' : incrementAt u=1) (hd : 1< incrementAt x) :
    incrementAt y*a u+(y-u)*(incrementAt x*incrementAt y)<a y := by
  have hx : 0<x := by have := h.left;omega
  have h₀ := Nat.mul_lt_mul_of_pos_left hl hx
  have h₁ : a x*a u< incrementAt x*incrementAt u*a (x*u) :=
    lt_of_not_ge (fun hs => h.first h₀ ⟨h.left,hu,by rw [hu',mul_one];exact hd,hs⟩)
  have h₂ := h.small
  rw [hu',mul_one,mul_comm x u,mult_eq u x,mul_comm _ (a u),←mul_assoc] at h₁
  rw [mul_comm x y,mult_eq y x,mul_comm _ (a y),←mul_assoc] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₁
  have h₄ := Nat.le_of_mul_le_mul_right h₂ (pos _ hx)
  have h₅ : mult u x+(y-u)≤mult y x := by
    have h₈ : ∀ k, mult u x+k≤mult (u+k) x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h₉ : mult (u+k) x<mult (u+k+1) x :=
          mult_increasing hx (Nat.lt_succ_self _)
        rw [←Nat.add_assoc,←Nat.add_assoc]
        omega
    simpa [Nat.add_sub_of_le hl.le] using h₈ (y-u)
  have h₆ := (Nat.mul_le_mul_left _ h₅).trans h₄
  rw [mul_add,mul_comm _ (y-u)] at h₆
  have h₇ := Nat.mul_lt_mul_of_pos_left h₃ (incrementAt_pos (show 0<y by omega))
  rw [←mul_assoc,mul_comm (incrementAt y) (incrementAt x)] at h₇
  omega

private theorem sum_limit {a₀ i m b : ℕ} (hs : a i≤a₀)
    (h : ∀ j, i<j → j≤ i+m → incrementAt j*b≤n) :
    a (i+m)*b≤a₀*b+m*n := by
  induction m with
  | zero => simpa using Nat.mul_le_mul_right b hs
  | succ m ih =>
    have h₀ := ih (fun j hj hj' => h j hj (by omega))
    have h₁ := h (i+m+1) (by omega) (by omega)
    unfold incrementAt at h₁
    rw [Nat.add_sub_cancel,Nat.sub_mul] at h₁
    rw [←Nat.add_assoc,Nat.succ_mul]
    omega

theorem FirstLightPair.unit_surge (h : FirstLightPair x y)
    (hu : 2≤u) (hl : u<y) (hu' : incrementAt u=1) (hd : 1< incrementAt x) :
    ∃ i, u< i ∧ i<y ∧
      (incrementAt y-1)*a u+incrementAt y*(incrementAt x-1)+
        (y-u-1)*(incrementAt x*incrementAt y)<(y-u-1)*incrementAt i := by
  let D := incrementAt x
  let E := incrementAt y
  let m := y-u-1
  have h₀ := h.unit_floor hu hl hu' hd
  change E*a u+(y-u)*(D*E)<a y at h₀
  rw [show y-u=m+1 by unfold m;omega,add_mul,one_mul] at h₀
  have h₁ : a (y-1)+E=a y := Nat.add_sub_of_le (increasing.monotone (by omega))
  have h₂ : (E-1)*a u+E*(D-1)+m*(D*E)<a (y-1)-a u := by
    rw [Nat.sub_mul,one_mul,Nat.mul_sub,mul_one,mul_comm E D]
    have h₃ := Nat.le_mul_of_pos_left (a u) (incrementAt_pos (show 0<y by omega))
    have h₄ : E≤D*E := Nat.le_mul_of_pos_left E (show 0<D by unfold D;omega)
    change a u≤E*a u at h₃
    omega
  change ∃ i, u< i ∧ i<y ∧ (E-1)*a u+E*(D-1)+m*(D*E)<m*incrementAt i
  by_contra! hh
  have h₃ : u+m=y-1 := by unfold m;omega
  have h₄ := sum_limit (a₀:=a u) (i:=u) (m:=m) (b:=m)
    (n:=(E-1)*a u+E*(D-1)+m*(D*E)) le_rfl
    (fun i hi hi' => by rw [mul_comm];exact hh i hi (by omega))
  rw [h₃,mul_comm (a (y-1)),mul_comm (a u),←mul_add] at h₄
  have hm : 0<m := by
    by_contra! h
    rw [show m=0 by omega,add_zero] at h₃
    rw [h₃,Nat.sub_self] at h₂
    omega
  have h₅ := Nat.le_of_mul_le_mul_left h₄ hm
  omega

theorem proper_power (hp : p.Prime) :
    M (p^(k+1)) ∣ a (p^k) := by
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨hi',hi''⟩ := Nat.mem_properDivisors.mp hi
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp hi'
  rw [hj] at hi'' ⊢
  have hj' := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hi''
  exact term_dvd (pow_dvd_pow p (by omega))

theorem FirstLightPair.unit_composite (h : FirstLightPair x y)
    (hu : 2≤u) (hl : u<y) (hu' : incrementAt u=1) (hd : 1< incrementAt x)
    (hs : (y-u-1)*a (y/2)≤(incrementAt y-1)*a u) :
    ∃ i, u< i ∧ i<y ∧ (∀ p k : ℕ, p.Prime → i≠p^(k+1)) ∧
      (incrementAt y-1)*a u+incrementAt y*(incrementAt x-1)+
        (y-u-1)*(incrementAt x*incrementAt y)<(y-u-1)*M i := by
  obtain ⟨i,hi,hi',hg⟩ := h.unit_surge hu hl hu' hd
  have h₀ := hg.trans_le (Nat.mul_le_mul_left _ (greedy i (by omega)))
  refine ⟨i,hi,hi',?_,h₀⟩
  intro p k hp hh
  have h₁ := hp.two_le
  have h₂ : p^k≤y/2 := by
    rw [hh,pow_succ] at hi'
    have := Nat.mul_le_mul_left (p^k) h₁
    omega
  have h₃ : M i≤a (y/2) := by
    rw [hh]
    exact (Nat.le_of_dvd (pos _ (pow_pos hp.pos k)) (proper_power hp)).trans
      (increasing.monotone h₂)
  have h₄ := (Nat.mul_le_mul_left _ h₃).trans hs
  omega

end A211384Global
#print axioms A211384Global.FirstLightPair.unit_floor
#print axioms A211384Global.FirstLightPair.unit_surge
#print axioms A211384Global.FirstLightPair.unit_composite
