import A211384MidAPSample
import A211384TriFiveGrid
import A211384ShortSquareAll

/-!
# Growth at ratio 20/9 and the term preceding 25 times a prime
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {q m n N : ℕ}

theorem double_tenth (hm : 2^127≤ m) (hb : 20*m≤9*n) (hn : n≤N) (he : ¬Earlier N) :
    6*a m < a n := by
  by_contra! hx
  obtain ⟨u,hp,hr,hl,hu,hs⟩ := A211384AP.MidAP.sample (d:=2) (by decide) (by decide)
    hm (by omega) hx
  have h₀ := A211384AP.Three.double_gap (by norm_num at hm;omega) hp hr
    (hs 2 (by decide) le_rfl) (hu.trans_le hn) he
  have h₁ := Nat.mul_le_mul_right (a u) h₀
  rw [←mult_eq] at h₁
  have := increasing hl
  have := increasing hu
  omega

theorem fifth (hm : 200≤ m) (hb : 5*m≤n+1) (hn : n≤N) (he : ¬Earlier N) :
    36*a m < a n := by
  by_cases hx : m ≤ 2^128
  · exact (Nat.mul_le_mul_right (a m) (by decide : 36≤43)).trans_lt
      ((forty_three hm hx).trans_lt (increasing (by omega : 4*m<n)))
  let r := (20*m+8)/9
  have hs : 20*m≤9*r := by unfold r;omega
  have ht : 20*r≤9*n := by unfold r;omega
  have h₁ := double_tenth (m:=m) (by norm_num at hx ⊢;omega) hs (by omega) he
  have h₂ := double_tenth (m:=r) (by norm_num at hx ⊢;omega) ht hn he
  omega

theorem eleven (hm : 600≤ m) (hb : 11*m≤n+1) (hn : n≤N) (he : ¬Earlier N) :
    216*a m < a n := by
  by_cases hx : m ≤ 2^128
  · have := A211384Universal.Budget.effective (m:=m) (z:=n) hm hx (by omega)
    omega
  let r := (20*m+8)/9
  let s := (20*r+8)/9
  have hs : 20*m≤9*r := by unfold r;omega
  have ht : 20*r≤9*s := by unfold s;omega
  have hu : 20*s≤9*n := by unfold s r;omega
  have h₁ := double_tenth (m:=m) (by norm_num at hx ⊢;omega) hs (by omega) he
  have h₂ := double_tenth (m:=r) (by norm_num at hx ⊢;omega) ht (by omega) he
  have h₃ := double_tenth (m:=s) (by norm_num at hx ⊢;omega) hu hn he
  omega

/-- The previous term already exceeds the modulus at a product of 25 with a prime. -/
theorem below_twenty_five (hq : q.Prime) (hl : 40≤q)
    (hn : 25*q-1≤N) (he : ¬Earlier N) :
    M (25*q) < a (25*q-1) := by
  have h₀ : TwoBases 5 q 5 := by
    refine ⟨by decide,hq,by decide,fun r hr hr' => .inl ?_⟩
    exact (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp hr'
  have h₁ : M (25*q) ∣ 31*a (5*q) := by
    have hx : a (5*5)=31*a 5 := by rw [mult_eq 5 5,show mult 5 5=31 by decide +kernel]
    rw [show 25*q=5*q*5 by omega,h₀.exact_lcm,hx,show 5*q=q*5 by omega]
    exact Nat.lcm_dvd (Nat.mul_dvd_mul_left _ (term_dvd (dvd_mul_left ..))) (dvd_mul_left ..)
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (by decide : 0<31) (pos (5*q) (by omega))) h₁
  have h₃ := fifth (by omega : 200≤5*q) (by omega) hn he
  omega

/-- No 5/4 jump before a first bad term at 25q+1 divisible in value by six. -/
theorem twenty_five_limit (hu : Bad n) (hd : 6∣a n) (he : ¬Earlier n)
    (hq : q.Prime) (h : n-1=25*q) :
    4*a (n-1) < 5*a (n-2) := by
  have h₀ : 5000000 < n := lt_of_not_ge fun hh => bounded n hh hu
  have h₁ := below_twenty_five hq (by omega) (by omega) he
  rw [←h,show n-1-1=n-2 by omega] at h₁
  by_contra! hj
  have h₂ := hu.2.2.2.2
  have h₃ : 5*a (n-2)<4*a (n-1) := by
    by_contra! h₄
    have hq' : ¬2∣q := fun hh => ((Nat.dvd_prime hq).mp hh).elim (by omega) (by omega)
    have ha := even_three (show 2∣n-2 by omega)
    omega
  have h₄ := (reset_of_jump (by omega) h₂ hd h₃).1
  have h₅ := increasing (by omega : n-2<n-1)
  omega

end A211384Short.Mid
#print axioms A211384Short.Mid.double_tenth
#print axioms A211384Short.Mid.fifth
#print axioms A211384Short.Mid.eleven
#print axioms A211384Short.Mid.below_twenty_five
#print axioms A211384Short.Mid.twenty_five_limit
