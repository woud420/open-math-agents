import A211384Track20SquareHalf

/-!
# A test on every intermediate quotient without any growth hypothesis
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {j e L : ℕ}

theorem quotient_gcd (hr : r.Prime) (he : 0<e)
    (hd : L*(r^e-1)∣r^j*(r^(e*t)-1)) :
    L.gcd (r^e-1)∣t := by
  have h₀ := Nat.pow_lt_pow_right hr.one_lt he
  rw [pow_zero] at h₀
  rw [pow_mul,←geom_sum_mul_of_one_le (show 1≤r^e by omega),←mul_assoc] at hd
  have h₁ := (Nat.mul_dvd_mul_iff_right (by omega : 0<r^e-1)).mp hd
  have h₂ : (r^e-1).Coprime r := by
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    have hh := dvd_pow_self r he.ne'
    rw [show r^e=(r^e-1)+1 by omega] at hh
    exact hr.not_dvd_one ((Nat.dvd_add_right h).mp hh)
  have h₃ : (L.gcd (r^e-1)).Coprime (r^j) :=
    (h₂.of_dvd_left (Nat.gcd_dvd_right ..)).pow_right _
  have h₄ := geometric_mod hr (h₃.dvd_of_dvd_mul_left ((Nat.gcd_dvd_left ..).trans h₁))
  rwa [Nat.gcd_eq_left (Nat.gcd_dvd_right ..)] at h₄

theorem square_test (hp : p.Prime) (hp₀ : 3≤p)
    (hr : r.Prime) (hs : a (p^2)=r^k) (he : 0<e) (he' : 2∣e)
    (ha : a p=r^e) (hk : k%2=1)
    (h₀ : p-1∣x) (h₁ : x*y=p^2-1) :
    (mult y x).gcd (r^e-1) ∣ k/e := by
  have h₂ := square_jump hp hp₀ hr hs hk he he' ha
  have h₃ : r^e-1∣a x := by
    rw [←ha,OMA.A211384.prime_increment p hp₀ hp,Nat.add_sub_cancel]
    exact term_dvd h₀
  have h₄ := Nat.mul_dvd_mul_left (mult y x) h₃
  rw [←mult_eq,mul_comm y x,h₁] at h₄
  apply quotient_gcd (j:=k%e) hr he
  rw [Nat.mul_sub (r^(k%e)),mul_one,←pow_add,add_comm (k%e),Nat.div_add_mod,←hs,h₂,
    Nat.add_sub_cancel]
  exact h₄

theorem all_tests (hp : p.Prime) (hp₀ : 3≤p) (hx : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (p^2)=r^k) (hu : a (2*d)=a (2*d-1)+1) :
    ∃ e, 2∣e ∧ 0<e ∧ 2*e<k ∧ a p=r^e ∧
      (mult 2 (d-1)).gcd (r^e-1)∣k/e ∧
      (mult (p+1) (p-1)).gcd (r^e-1)∣k/e ∧
      ∀ x y, p-1∣x → x*y=p^2-1 → (mult y x).gcd (r^e-1) ∣ k/e := by
  obtain ⟨_,hk,e,_,he,he',he₀,ha,_⟩ := before_square hp hp₀ hx hr hs hu
  have h₀ {x y : ℕ} := square_test (x:=x) (y:=y) hp hp₀ hr hs he he' ha hk
  refine ⟨e,he',he,he₀,ha,h₀ (shifted_half hp hp₀ hx).1 ?_,h₀ dvd_rfl ?_,
    fun _ _ => h₀⟩
  · omega
  rw [show p^2-1=p^2-1^2 by simp,Nat.pow_two_sub_pow_two,mul_comm]

end A211384Track20
#print axioms A211384Track20.quotient_gcd
#print axioms A211384Track20.square_test
#print axioms A211384Track20.all_tests
