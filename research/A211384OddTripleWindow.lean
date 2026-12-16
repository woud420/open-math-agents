import A211384OddTripleFar

/-!
# Two overlapping odd intervals for widely separated prime factors
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

theorem odd_window (hp : 13≤p) (hp' : ¬2∣p) (hq : 2*p≤q+1) :
    ∃ l, 3≤l ∧ ¬2∣l ∧ ¬p∣l ∧ p*l≤2*q-3 ∧ q≤(p-2)*l := by
  let v := (2*q-3)/p
  have hv : v*p≤2*q-3 := Nat.div_mul_le_self _ _
  have hv' : 2*q-3<(v+1)*p := Nat.lt_mul_div_succ (2*q-3) (by omega : 0<p) |>.trans_eq (mul_comm ..)
  have hv₀ : 3≤v := (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr (by omega)
  let k := 2*((v-1)/2)+1
  have hk : 3≤k ∧ k≤v ∧ v+1≤k+2 ∧ ¬2∣k := by unfold k;omega
  have hk₀ : p*k≤2*q-3 := by rw [mul_comm p];exact (Nat.mul_le_mul_right _ hk.2.1).trans hv
  have hk₁ : 2*q-3<(k+2)*p := hv'.trans_le (Nat.mul_le_mul_right _ hk.2.2.1)
  have hk₂ : 2*q≤(k+2)*p+1 := by
    have := no_two (show ¬2∣k+2 by omega) hp'
    omega
  by_cases h : p∣k
  · have hk₃ := Nat.le_of_dvd (by omega : 0<k) h
    refine ⟨k-2,by omega,by omega,fun h' => ?_,
      (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans hk₀,?_⟩
    · have hh := Nat.dvd_sub h h'
      rw [show k-(k-2)=2 by omega] at hh
      have := Nat.le_of_dvd (by decide : 0<2) hh
      omega
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    apply hk₂.trans
    have hh : (k+2)*p+1+2*(2*k)+2*(p*2) ≤ 2*(p*k) := by
      nlinarith [Nat.mul_le_mul_right k hp]
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_sub, Nat.mul_sub]
    have ht := Nat.mul_le_mul_right 2 (Nat.sub_le p 2)
    omega
  refine ⟨k,hk.1,hk.2.2.2,h,hk₀,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  apply hk₂.trans
  have ht : (k+2)*p+1+2*(2*k)≤2*(p*k) := by
    nlinarith [show 0≤(p-13:ℤ) * (k-3:ℤ) by apply Int.mul_nonneg<;>omega]
  rw [Nat.sub_mul,Nat.mul_sub]
  omega

theorem odd_cover (hp : 13≤p) (hp' : ¬2∣p)
    (hl : 3≤l) (hl' : p*l≤2*q-3) (hl'' : q≤(p-2)*l) :
    ∃ x y, 0<x ∧ 0<y ∧ ¬2∣x ∧ ¬2∣y ∧ (∀ t, t.Prime → t∣x → ¬t∣y) ∧
      x*y*l<2*(p*q) ∧ q≤y*l ∧ 2*q<x*l := by
  have hq : 0<q := by have := Nat.mul_le_mul hp hl;omega
  have hl₀ : 0<l := by omega
  let v := (q-1)/l
  have hv : v*l≤q-1 := Nat.div_mul_le_self _ _
  have hv' : q-1<(v+1)*l := (Nat.lt_mul_div_succ (q-1) hl₀).trans_eq (mul_comm ..)
  have hv₀ : 6≤v := (Nat.le_div_iff_mul_le hl₀).mpr (by have := Nat.mul_le_mul_right l hp;omega)
  have hv₁ : v<p-2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=l)
    omega
  let y := 2*((v+1)/2)+1
  have hy : 7≤y ∧ y≤p-2 ∧ v+1≤y ∧ y≤v+2 ∧ ¬2∣y := by unfold y;omega
  have hy₁ : q≤y*l := (show q≤(v+1)*l by omega).trans (Nat.mul_le_mul_right _ hy.2.2.1)
  have hy₂ : y*l<q+2*l := by
    have hh := Nat.mul_le_mul_right l hy.2.2.2.1
    rw [add_mul v] at hh
    omega
  by_cases h : 2*q<(2*y-1)*l
  · refine ⟨2*y-1,y,by omega,by omega,by omega,by omega,?_,?_,hy₁,h⟩
    · intro t ht htx hty
      have hh := Nat.dvd_sub (dvd_mul_of_dvd_right hty 2) htx
      rw [show 2*y-(2*y-1)=1 by omega] at hh
      exact ht.not_dvd_one hh
    have hh : (2*y-1)*y ≤ 2*p*(y-2) := by
      rw [Nat.sub_mul,Nat.mul_sub,Nat.le_sub_iff_add_le (Nat.mul_le_mul_left (2*p) (show 2≤y by omega))]
      have hh : y+2≤p := by omega
      have h₀ : 2*y*y-1*y+y=2*y*y := by have := Nat.mul_le_mul_right y (show 1≤2*y by omega);omega
      by_cases he : 9≤y
      · nlinarith [show 0≤(p-y-2:ℤ)*(y-2:ℤ) by apply Int.mul_nonneg<;>omega]
      have hh' : y=7 := by omega
      rw [hh'];omega
    apply (Nat.mul_le_mul_right l hh).trans_lt
    rw [mul_assoc,Nat.sub_mul,←mul_assoc 2 p q]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  refine ⟨2*y+1,y,by omega,by omega,by omega,by omega,?_,?_,hy₁,?_⟩
  · intro t ht htx hty
    have hh := Nat.dvd_sub htx (dvd_mul_of_dvd_right hty 2)
    rw [show 2*y+1-2*y=1 by omega] at hh
    exact ht.not_dvd_one hh
  · have hh : (2*y+1)*y < p*(2*y-1) := by
      rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
      nlinarith [show 0≤(p-y-2:ℤ)*(y-1:ℤ) by apply Int.mul_nonneg<;>omega]
    apply (Nat.mul_lt_mul_of_pos_right hh hl₀).trans_le
    rw [mul_assoc,mul_left_comm 2 p]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [add_mul,one_mul,mul_assoc]
  omega

end A211384OddTriple

#print axioms A211384OddTriple.odd_window
#print axioms A211384OddTriple.odd_cover
