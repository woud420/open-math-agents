import A211384Edge18Interior
import A211384Low18Powers

/-!
# A necessary pattern at multiples of eight below a first drop at 16q
-/
namespace A211384Low18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k H i : ℕ}


def Pattern (t r : ℕ) : Prop :=
  2*r=3*t-1 ∧ 8∣r ∧ mult 2 (r-1)=mult 2 r ∧ mult 3 (t-1)=mult 3 t ∧
    (mult 3 t=28 ∨ mult 3 t=32) ∧
    ((mult 2 r=6 ∧ a r=a (r-1)+4) ∨ (mult 2 r=12 ∧ a r=a (r-1)+2)) ∧
    (16∣r → mult 3 t=28 ∧ mult 2 r=6 ∧ t%3=2)

theorem forced_pattern (hm : 100≤t) (hf : 5≤ mult 2 r) (hp : t.Prime)
    (ht : t%16=11) (hr : 2*r=3*t-1) (hv : mult 3 t<36)
    (hs : mult 3 (t-1)=mult 3 t) (heq : mult 2 (r-1)=mult 2 r) :
    Pattern t r := by
  have hr₂ : 2*(r-1)=3*(t-1) := by omega
  have hlow : 28≤ mult 3 t :=
    le_of_not_gt (fun hu => A211384Edge18.split_half (by omega) hp ht hr hu hs heq)
  have h₀ := scale_constant_dvd (by omega) hp hs
  rw [show a 3=4 by decide] at h₀
  have h₁ := (by decide : 72∣a 16).trans (term_dvd (show 16∣3*t-1 by omega))
  have h₂ := (by decide : 12∣a 6).trans (term_dvd (show 6∣3*(t-1) by omega))
  have h₃ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₄ := increasing (show 3*t-1<3*t by omega)
  have h₅ : a (3*t) = a (3*(t-1)) + mult 3 t := by
    rw [mult_eq 3 t,mult_eq 3 (t-1),hs,OMA.A211384.prime_increment t (by omega) hp,mul_add,mul_one]
  have h₆ := mult_eq 3 (t-1)
  rw [hs] at h₆
  have h₇ : a (3*t-1) = a (3*(t-1))+12 ∨ a (3*t-1)=a (3*(t-1))+24 := by omega
  have h₈ := mult_eq 2 (r-1)
  rw [hr₂,heq] at h₈
  have h₉ := mult_eq 2 r
  rw [hr] at h₉
  have h₁₀ : mult 2 r ∣ 24 := by
    have hx : mult 2 r∣a (3*(t-1)) := by rw [h₈];exact dvd_mul_right ..
    have hy : mult 2 r∣a (3*t-1) := by rw [h₉];exact dvd_mul_right ..
    rcases h₇ with h|h <;> rw [h,Nat.dvd_add_right hx] at hy
    · exact hy.trans (by decide)
    exact hy
  have h₁₁ := Nat.le_of_dvd (by decide : 0<24) h₁₀
  have h₁₂ := (by decide : 4∣a 3).trans (term_dvd (show 3∣r-1 by omega))
  have h₁₃ := (by decide : 18∣a 8).trans (term_dvd (show 8∣r by omega))
  have h₁₄ : mult 2 r=6 ∨ mult 2 r=8 ∨ mult 2 r=12 ∨ mult 2 r=24 := by
    have : ∀ i : Fin 25, 5 ≤ i.val → i.val ∣ 24 →
      i.val=6 ∨ i.val=8 ∨ i.val=12 ∨ i.val=24 := by decide
    exact this ⟨mult 2 r,by omega⟩ hf h₁₀
  have hh : (mult 2 r=6 ∧ a r=a (r-1)+4) ∨ (mult 2 r=12 ∧ a r=a (r-1)+2) := by
    rcases h₁₄ with h|h|h|h <;> rw [h] at h₈ h₉ <;> omega
  refine ⟨hr,by omega,heq,hs,by omega,hh,?_⟩
  intro hr₀
  have hh' := (by decide : 72∣a 16).trans (term_dvd hr₀)
  have h₁₅ : mult 2 r=6 := by omega
  rw [h₁₅] at h₈ h₉
  have h₁₆ : mult 3 t=28 := by
    by_contra! h
    rw [show mult 3 t=32 by omega] at h₆
    omega
  rw [h₁₆] at h₆
  refine ⟨h₁₆,h₁₅,?_⟩
  have : ¬3∣t := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  by_contra! h
  have := (by decide : 20∣a 9).trans (term_dvd (show 9∣r-1 by omega))
  have hd := (by decide : 360∣a 32).trans (term_dvd (show 32∣3*t-1 by omega))
  omega

end A211384Low18
#print axioms A211384Low18.forced_pattern
