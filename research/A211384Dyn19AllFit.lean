import A211384GlobalDeficit

/-!
# Intervals between the odd prime divisors on opposite sides of a unit step

Write d=k−l and t=q−p. Thus lt differs from dp by one. When d≥5
we can place two consecutive multiples in [p,q] with their common
multiple at most 5n/12. The small-l case rounds the stride instead
of the number of strides.
-/
namespace A211384Dyn19.Uniform
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Adjacent
open A211384GreedyTable.Fifth
set_option maxHeartbeats 4000000
variable {p q n k l m u d t U V : ℕ}

theorem step_fit (hp : 0<p) (hm : 0< m) (ht : p+m*m≤ m*t) :
    ∃ u, p≤ m*u ∧ (m+1)*u≤p+t := by
  let u := (p-1)/m+1
  have h₀ : p≤ m*u ∧ m*u≤p+m-1 := by
    have := Nat.lt_div_mul_add (a:=p-1) hm
    have := Nat.div_mul_le_self (p-1) m
    unfold u
    rw [mul_add,mul_one,mul_comm m]
    omega
  refine ⟨u,h₀.1,?_⟩
  have h₁ := Nat.mul_le_mul_left m h₀.2
  rw [Nat.mul_sub,mul_one,mul_add m p m] at h₁
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [add_mul,one_mul,mul_add m (m*u) u,mul_add m p t]
  have := Nat.le_mul_of_pos_right m hm
  omega

theorem fit_large (hp : 0<p) (hl : 60≤l) (ht : 0<t) (hv : 5*p≤l*t+1) :
    ∃ m u, p≤ m*u ∧ (m+1)*u≤p+t ∧ 12*m≤5*l := by
  let u := (t+1)/2
  have hu : 0<u := by unfold u;omega
  let m := (p-1)/u+1
  have h₀ := Nat.lt_div_mul_add (a:=p-1) hu
  have h₁ := Nat.div_mul_le_self (p-1) u
  have h₂ : p≤ m*u ∧ (m+1)*u≤p+t := by
    have : 2*u≤t+1 := by unfold u;omega
    unfold m
    simp only [add_mul,one_mul]
    omega
  have h₃ := Nat.mul_le_mul_left l (show t≤2*u by unfold u;omega)
  rw [←mul_assoc,mul_comm l 2] at h₃
  have h₄ := Nat.mul_le_mul_left 5 h₁
  rw [←mul_assoc] at h₄
  have h₅ := Nat.le_of_mul_le_mul_right
    (show 5*((p-1)/u)*u≤2*l*u by omega) hu
  exact ⟨_,_,h₂.1,h₂.2,by unfold m;omega⟩

theorem fit_small (hp : 55000≤p) (hl : 5≤l) (hl' : l≤59) (hv : 5*p≤l*t+1) :
    ∃ m u, p≤ m*u ∧ (m+1)*u≤p+t ∧ 12*m≤5*l := by
  let m := 5*l/12
  have hm : 0< m ∧ m≤24 ∧ l+1≤4*m ∧ 12*m≤5*l := by
    unfold m
    by_cases hn : l≤7
    · interval_cases l <;> decide
    omega
  have hs := Nat.mul_le_mul_right p hm.2.2.1
  have hr := Nat.mul_le_mul_left m hv
  rw [add_mul,one_mul,mul_assoc] at hs
  rw [mul_add,mul_one,mul_left_comm,mul_left_comm m l] at hr
  have ht := Nat.mul_le_mul hl' (Nat.mul_le_mul hm.2.1 hm.2.1)
  have hu : p+m*m≤ m*t := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<l)
    rw [mul_add]
    omega
  obtain ⟨u,hu,hw⟩ := step_fit (by omega) hm.1 hu
  exact ⟨_,_,hu,hw,hm.2.2.2⟩

theorem fit_five (hp : 2≤p) (hpq : p<q) (hu : Bad n)
    (hn : n-1≤k*p) (he : k*p≤l*q+1) (h : q<2*p) (hd : 5≤k-l) (hd' : k-l≤29) :
    ∃ m u, p≤ m*u ∧ (m+1)*u≤q ∧ 12*m≤5*l := by
  have hl : 0<l := by
    have := Nat.le_mul_of_pos_right k (by omega : 0<p)
    by_contra! hh
    rw [show l=0 by omega,zero_mul] at he
    omega
  have hk : k≤2*l := by
    have := Nat.mul_lt_mul_of_pos_left h hl
    rw [←mul_assoc,mul_comm l 2] at this
    exact Nat.le_of_mul_le_mul_right (by omega : k*p≤2*l*p) (by omega)
  have hv : 5*p≤l*(q-p)+1 := by
    have := Nat.mul_le_mul_right p hd
    rw [Nat.sub_mul] at this
    rw [Nat.mul_sub]
    omega
  have ht : p+(q-p)=q := by omega
  by_cases hs : 60≤l
  · simpa only [ht] using fit_large (by omega : 0<p) hs (by omega : 0<q-p) hv
  have hw : 55000≤p := by
    by_contra! hh
    have := Nat.mul_le_mul (show k≤88 by omega) hh.le
    exact bounded n (by omega) hu
  simpa only [ht] using fit_small hw (by omega) (by omega) hv

end A211384Dyn19.Uniform
#print axioms A211384Dyn19.Uniform.fit_five
