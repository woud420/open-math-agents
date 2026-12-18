import A211384Track20WidthStrip

/-!
# Restriction of every divisor row and iteration of width reduction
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
open A211384Reflect19 A211384Direct20
variable {l V s : ℕ}

theorem width_start (h : Aligned n p q l V) (he : ¬Decrease n) :
    ExactWidth n l V (q-p) := by
  obtain ⟨_,ha,hb⟩ := h.grid_split he
  exact ⟨h.limits.2.1,h.grid_gap.1,by rw [mul_comm l];exact h.grid_gap.2,
    ha,hb,by rw [←h.cofactor.2.1];exact h.quotients.2.2.2.1⟩

theorem equal_subrow (he : ¬Decrease n) (hd : 2≤d)
    (hs : 0< s) (ho : ¬2∣s) (hx : 0<x) (ht : x*(s*d)<n)
    (hf : mult x d=mult x (s*d)) (hr : r∣x) :
    mult r d=mult r (s*d) := by
  obtain ⟨y,hy⟩ := hr
  subst x
  have hy := Nat.pos_of_mul_pos_left hx
  have hr := Nat.pos_of_mul_pos_right hx
  have h₀ : r*(s*d)<n := by
    apply lt_of_le_of_lt _ ht
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right r hy)
  have h₁ := mono_product he hr hd hs (.inr ho) (by rwa [mul_assoc])
  have h₂ := mono_product he hy (hd.trans (Nat.le_mul_of_pos_left d hr)) hs
    (.inr ho) (by convert ht using 1;ring)
  rw [mul_left_comm s] at h₂
  have fac (t : ℕ) (ht : 0<t) : mult (r*y) t=mult y (r*t)*mult r t := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ ht)
    rw [←mult_eq,mul_assoc (mult y _),←mult_eq,←mult_eq,mul_comm r y,mul_assoc]
  rw [fac _ (by omega),fac _ (Nat.mul_pos hs (by omega))] at hf
  exact le_antisymm h₁ (Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ h₂).trans_eq hf.symm)
      (hy.trans_le (mult_lower (Nat.mul_pos hr (by omega)) _)))

theorem ExactWidth.remove (f : ExactWidth n l V (s*d)) (he : ¬Decrease n)
    (hs : 0< s) (ho : ¬2∣s) (hd : 2≤d) (hf : ∀ r, r.Prime → r∣s → r∣l+1) :
    ExactWidth n l V d := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s=1
    · simpa [h] using f
    obtain ⟨r,hr,hr'⟩ := Nat.exists_prime_and_dvd h
    have hr₁ := hf r hr hr'
    obtain ⟨b,hb⟩ := hr'
    have hb₀ := Nat.pos_of_mul_pos_left (by omega : 0<r*b)
    have hb₁ : b<s := by
      rw [hb];simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hb₀
    rw [hb,mul_assoc] at f
    have hro : ¬2∣r := fun h => ho (by rw [hb];exact dvd_mul_of_dvd_left h _)
    have hbo : ¬2∣b := fun h => ho (by rw [hb];exact dvd_mul_of_dvd_right h _)
    exact ih b hb₁ (f.strip he hr₁ hro (hd.trans (Nat.le_mul_of_pos_left _ hb₀)))
      hb₀ hbo (fun u hu hu' => hf u hu (by rw [hb];exact dvd_mul_of_dvd_right hu' _))

end A211384Track20
#print axioms A211384Track20.width_start
#print axioms A211384Track20.equal_subrow
#print axioms A211384Track20.ExactWidth.remove
