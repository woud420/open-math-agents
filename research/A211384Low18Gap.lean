import A211384Low18Nine
import A211384Low18Seven
import A211384MidRatio

/-!
# Excluding a fifth quotient of forty-two over a steady prime in class seven
-/
namespace A211384Low18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k H i : ℕ}


/-- The two even terms before 5t are separated by twelve. Their
common doubling quotient would be even, forcing a gap divisible by
eight instead. -/
theorem fifth_split (hm : 100≤ t) (hp : t.Prime) (ht : t%16=7)
    (hr : 2*r=5*t-1) (hf : 4≤ mult 2 r) (hs : mult 5 (t-1)=mult 5 t)
    (hq : mult 5 t=42) : mult 2 (r-1)≠mult 2 r := by
  intro heq
  have h₀ : 2*(r-1)=5*t-3 := by omega
  have h₁ := (by decide : 72∣a 16).trans (term_dvd (show 16∣5*t-3 by omega))
  have h₂ := (by decide : 3∣a 2).trans (term_dvd (show 2∣t-1 by omega))
  have h₃ := mult_eq 5 (t-1)
  rw [hs,hq] at h₃
  have h₄ := mult_eq 5 t
  rw [hq,OMA.A211384.prime_increment t (by omega) hp] at h₄
  have h₅ := increasing (show 5*(t-1)<5*t-3 by omega)
  have h₆ := increasing (show 5*t-3<5*t-1 by omega)
  have h₇ := increasing (show 5*t-1<5*t by omega)
  have h₈ : t%3=2 := by
    have : ¬3∣t := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
    by_contra! hh
    have := (by decide : 12∣a 6).trans (term_dvd (show 6∣t-1 by omega))
    omega
  have h₉ := (by decide : 12∣a 6).trans (term_dvd (show 6∣5*t-1 by omega))
  have hd : a (5*t-1) = a (5*t-3)+12 := by omega
  have hx := mult_eq 2 (r-1)
  rw [h₀,heq] at hx
  have hy := mult_eq 2 r
  rw [hr] at hy
  have hw : mult 2 r ∣ 12 := by
    apply (Nat.dvd_add_right (show mult 2 r∣a (5*t-3) by rw [hx];exact dvd_mul_right ..)).mp
    rw [←hd,hy]
    exact dvd_mul_right ..
  have hw' := Nat.le_of_dvd (by decide : 0<12) hw
  have ht₁ : 2∣mult 2 r := by
    have : ∀ i : Fin 13, 4 ≤ i.val → i.val ∣ 12 → 2 ∣ i.val := by decide
    exact this ⟨mult 2 r,by omega⟩ hf hw
  have ht₂ := (by decide : 4∣a 3).trans (term_dvd (show 3∣r by omega))
  have ht₃ : 8∣a (5*t-1) := by rw [hy];exact Nat.mul_dvd_mul ht₁ ht₂
  omega

/-- If neither short interval carries much growth, the fifth
quotients and the two doubling quotients inside it are both steady. -/
theorem fifth_cost (hm : 2^128≤ m) (hb : a (6*m) ≤ 49*a m) (he : ¬Earlier (6*m))
    (hlow : ∀ i, m≤ i → i<3*m → 4≤ mult 2 i)
    (hp : t.Prime) (hl : m<t) (hu : 5*t<6*m) (ht : t%16=7) (hr : 2*r=5*t-1) :
    a (5*(t-1))+49*a (r-1)+a m ≤ a (5*t)+49*a r := by
  have hm₀ : 200≤ m := (by decide : 200≤2^128).trans hm
  have hm₁ : m ≤ a m := increasing.id_le _
  have h₀ := increasing hl
  have h₁ := increasing hu
  have h₂ := increasing (show 5*(t-1)<5*t by omega)
  have h₃ := increasing (show r-1<r by omega)
  have h₄ := increasing.monotone (show m≤r-1 by omega)
  have h₅ := increasing (show 2*(r-1)<2*r by omega)
  have h₆ := increasing (show 5*(t-1)<2*(r-1) by omega)
  have h₇ := increasing (show 2*r<5*t by omega)
  have hv := Nat.lt_of_mul_lt_mul_right (show mult 5 t*a t<49*a t by rw [←mult_eq];omega)
  have hw := Mid.fifth (show 200≤ t by omega) (by omega : 5*t≤5*t+1) hu.le he
  rw [mult_eq 5 t] at hw
  have hw' := Nat.lt_of_mul_lt_mul_right hw
  by_contra! h
  have hs := bounded_steady (by decide) hm hp hl hu hb (by decide : 1≤5) le_rfl (by omega)
  have hd := scale_constant_dvd (by omega) hp hs
  rw [show a 5=7 by decide] at hd
  apply fifth_split (by omega) hp ht hr (hlow r (by omega) (by omega)) hs (by omega)
  have h₉ : mult 2 r ≤ 49 :=
    Nat.le_of_mul_le_mul_right (show mult 2 r*a r≤49*a r by rw [←mult_eq];omega)
      (pos _ (by omega))
  apply le_antisymm
  · by_contra! h'
    have hx := Nat.mul_le_mul_right (a (r-1)) h'
    rw [Nat.succ_mul,←mult_eq] at hx
    have hy := Nat.mul_le_mul_right (a r-a (r-1)) h₉
    rw [Nat.mul_sub,←mult_eq] at hy
    omega
  by_contra! h'
  have hx := Nat.mul_le_mul_right (a r) h'
  rw [Nat.succ_mul,←mult_eq] at hx
  have hy := Nat.mul_le_mul_left (mult 2 (r-1)) h₃.le
  rw [←mult_eq] at hy
  omega

end A211384Low18
#print axioms A211384Low18.fifth_split
#print axioms A211384Low18.fifth_cost
