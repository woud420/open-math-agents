import A211384Offset19Changes

/-!
# Bounded multipliers at the common multiple of two nearby divisors
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
open A211384Bit19
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem balanced.row (hb : balanced t) (hr : 2*r=3*t-1) (hp : t.Prime)
    (ht : t%32=11) (hv : mult 3 t<56) :
    (mult 2 r=2 ∨ mult 2 r=3 ∨ mult 2 r=4 ∨ mult 2 r=6 ∨ mult 2 r=9 ∨ mult 2 r=12) ∧
    (mult 2 r).gcd (mult 3 t) ∣ 4 ∧
    (a r-a (r-1)=4 ∨ a r-a (r-1)=8 ∨ a r-a (r-1)=12 ∨ a r-a (r-1)=16 ∨
       (a r-a (r-1)=24 ∧ mult 2 r=2 ∧ mult 3 t=52)) := by
  obtain ⟨_,hs,he⟩ := hb
  rw [show (3*t-1)/2=r by omega] at he
  have h₀ := ((allowed (by omega) hp hv hs).2 ht).2.1
  have h₁ := increasing (show 3*t-1<3*t by omega)
  have h₂ := increasing (show r-1<r by omega)
  have h₃ : a (3*t) = a (3*(t-1)) + mult 3 t := by
    rw [mult_eq 3 t,mult_eq 3 (t-1),hs,OMA.A211384.prime_increment t (by omega) hp,mul_add,mul_one]
  have h₄ := mult_eq 2 r
  have h₅ := mult_eq 2 (r-1)
  rw [hr] at h₄
  rw [show 2*(r-1)=3*(t-1) by omega,he] at h₅
  have h₆ := (by decide : 4∣a 3).trans (term_dvd (show 3∣r-1 by omega))
  have h₇ := (by decide +kernel : 72∣a 16).trans (term_dvd (show 16∣r by omega))
  have h₈ := (by decide : 12∣a 6).trans (term_dvd (show 6∣3*(t-1) by omega))
  have h₉ := (by decide +kernel : 360∣a 32).trans (term_dvd (show 32∣3*t-1 by omega))
  have h₁₀ := mult_lower (show 0<r by omega) 2
  have h₁₁ := mult_eq 3 (t-1)
  rw [hs] at h₁₁
  let g := a r-a (r-1)
  have hg : 4≤g := by unfold g;omega
  have ha : mult 2 r*g+a (3*(t-1))=a (3*t-1) := by
    unfold g
    rw [h₅,h₄,←mul_add,Nat.sub_add_cancel h₂.le]
  have hz := Nat.mul_le_mul_left (mult 2 r) hg
  have hn : 12∣mult 2 r*g := by omega
  have hhi : mult 2 r≤12 := by omega
  have hx : mult 2 r=2 ∨ mult 2 r=3 ∨ mult 2 r=4 ∨ mult 2 r=6 ∨ mult 2 r=9 ∨ mult 2 r=12 := by
    by_contra! h
    rcases (show mult 2 r=5 ∨ mult 2 r=7 ∨ mult 2 r=8 ∨ mult 2 r=10 ∨ mult 2 r=11 by omega)
      with e|e|e|e|e <;> rw [e] at ha hn <;> unfold g at ha hn <;> omega
  refine ⟨hx,?_,?_⟩
  · rcases hx with e|e|e|e|e|e <;> rcases h₀ with h|h|h|h <;> rw [e,h] <;> decide
  have hg' : 4∣g := by unfold g;omega
  by_cases hgg : g≤16
  · unfold g at hgg hg hg'
    omega
  have hgg' : mult 2 r=2 := by
    by_contra! h
    have := Nat.mul_le_mul (show 3≤ mult 2 r by omega) (show 20≤g by omega)
    omega
  rw [hgg'] at ha hn
  unfold g at ha hn hg' hgg
  omega

theorem row_multiplier (hk : 2≤k) (hd : 2≤d) (hn : n=k*d) (hx : a n=M n*x) :
    x∣mult k d := by
  subst n
  have he := mult_eq k d
  rw [hx,stride_eq hk hd,mul_assoc,mul_comm (mult k d)] at he
  have := Nat.eq_of_mul_eq_mul_left (pos d (by omega)) he
  exact ⟨stride k d,by rw [←this,mul_comm]⟩

theorem balanced.multiplier (hb : balanced t) (hp : t.Prime) (ht : t%32=11) (hv : mult 3 t<56)
    (hx : a (3*(t-1))=M (3*(t-1))*x) :
    x∣4 := by
  let r := (3*t-1)/2
  have he : 2*r=3*t-1 := by unfold r;omega
  have h₀ := row_multiplier (by decide : 2≤3) (show 2≤t-1 by omega) rfl hx
  have h₁ := row_multiplier (by decide : 2≤2) (show 2≤r-1 by omega)
    (show 3*(t-1)=2*(r-1) by omega) hx
  rw [hb.2.1] at h₀
  rw [show mult 2 (r-1)=mult 2 r from hb.2.2] at h₁
  exact (Nat.dvd_gcd h₁ h₀).trans (hb.row he hp ht hv).2.1

theorem balanced.jump (hb : balanced t) (hp : t.Prime) (ht : t%32=11) (hv : mult 3 t<56) :
    a (3*(t-1))=M (3*(t-1)) ∨
      a (3*(t-1))=2*M (3*(t-1)) ∨ a (3*(t-1))=4*M (3*(t-1)) := by
  obtain ⟨x,hx⟩ := modulus_dvd (show 3≤3*(t-1) by omega)
  have hh := hb.multiplier hp ht hv hx
  have := Nat.le_of_dvd (by decide : 0<4) hh
  interval_cases x <;> omega

end A211384Offset19
#print axioms A211384Offset19.balanced.row
#print axioms A211384Offset19.balanced.multiplier
