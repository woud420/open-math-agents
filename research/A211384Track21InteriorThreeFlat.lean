import A211384Track21InteriorThreeCap

/-!
# An upper bound on a flat tripling row

Put F(j)=a(jt)/a(t). If Q₃(xt)=Q₃(t) for x≤18,
then F(9)²<F(10)²≤F(50)F(2)<F(54)F(2).
Cancelling F(3)³ gives Q₃(t)<Q₂(t)².
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

set_option exponentiation.threshold 3000

theorem flat_three_bound (he : ¬Decrease n) (ht : 1<t) (hn : 54*t<n)
    (hf : ∀ i : ℕ, 0< i → i≤18 → mult 3 (i*t)=mult 3 t) :
    mult 3 t < mult 2 t^2 := by
  have ht' : 0<t := by omega
  have hx (x : ℕ) (h₀ : 0< x) (h₁ : x≤18) :
      a (3*x*t)=mult 3 t*a (x*t) := by rw [mul_assoc,mult_eq 3,hf x h₀ h₁]
  have h₀ := A211384GrowthTriple.super he (by decide : 0<5) (by decide : 0<5)
    (by omega : 1<2*t) (.inl (by decide)) (by omega)
  have h₁ := increasing (show 3*3*t<5*(2*t) by omega)
  have h₂ := increasing (show 5*5*(2*t)<3*18*t by omega)
  have h₃ := (Nat.mul_le_mul h₁.le h₁.le).trans_lt
    (h₀.trans_lt (Nat.mul_lt_mul_of_pos_right h₂ (pos _ (by omega))))
  rw [hx 3 (by decide) (by decide),mult_eq 3 t,
    hx 18 (by decide) (by decide),show 18=3*6 by decide,
    hx 6 (by decide) (by decide),show 6=3*2 by decide,hx 2 (by decide) (by decide),
    mult_eq 2 t] at h₃
  apply Nat.lt_of_mul_lt_mul_right (a:=mult 3 t^3*a t^2)
  exact (show mult 3 t * (mult 3 t ^ 3 * a t ^ 2) =
    (mult 3 t * (mult 3 t * a t)) * (mult 3 t * (mult 3 t * a t)) by ring).trans_lt
    (h₃.trans_eq (show mult 3 t * (mult 3 t * (mult 3 t * (mult 2 t * a t))) *
      (mult 2 t * a t) = mult 2 t ^ 2 * (mult 3 t ^ 3 * a t ^ 2) by ring))

theorem wide_three_avoid (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤2500000) : ¬3∣l := by
  obtain ⟨hx,ho,_⟩ := wide_both h he ht
  rintro ⟨s,hl⟩
  have hs : 18≤ s := by
    by_contra! hh
    have hc := aligned_coprime h (dvd_refl l) (dvd_refl (l+1))
    have hv := h.size
    have hh₀ : l≠9 := fun h' => he (h.odd_square_decrease ho (r:=3) h')
    have hu : l=3 ∨ l=15 ∨ l=21 ∨ l=27 ∨ l=33 ∨ l=39 ∨ l=45 ∨ l=51 := by omega
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert hc <;> decide +kernel
  have hn := (Nat.mul_le_mul_right (q-p) (show 54≤l by omega)).trans_lt
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left l (Nat.succ_pos l))).trans_lt h.grid_gap.2)
  exact (wide_three_jump h he ht hl.symm (by omega)).not_ge
    (flat_three_bound he h.grid_gap.1 hn (fun i hi hu =>
      (h.exact_prefix he ho hl.symm (by omega) hi (by omega)).1)).le

end A211384Track20
#print axioms A211384Track20.flat_three_bound
#print axioms A211384Track20.wide_three_avoid
