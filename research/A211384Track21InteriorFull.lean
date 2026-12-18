import A211384Track21InteriorMixed

/-!
# All dyadic factors on the lower side of a mixed cofactor
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

variable {c : ℕ}

private theorem base_eq (hd : 0< d) (x y : ℕ) :
    mult (x*y) d=mult x (y*d)*mult y d := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ hd)
  rw [←mult_eq,mul_assoc,mul_assoc,←mult_eq,←mult_eq]

theorem mixed_constant (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : 4∣l) (hc : 2≤c) (ho : ¬2∣c) (hy : 2*y*c=l) (hx : x∣y) :
    mult 2 (x*(q-p))=mult 2 (q-p) := by
  have hd₀ := Nat.sub_pos_of_lt h.order
  have h₀ := mixed_compare h he hl hc ho hx (dvd_of_eq hy)
  have h₁ := mixed_compare h he hl hc ho (one_dvd x) ((Nat.mul_dvd_mul_right
    (Nat.mul_dvd_mul_left 2 hx) c).trans (dvd_of_eq hy))
  rw [one_mul] at h₁
  have h₂ : 2∣y := by
    have h₂' : 2∣y*c := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
      (by rw [←mul_assoc,hy];exact hl)
    exact (Nat.prime_two.dvd_mul.mp h₂').resolve_right ho
  have h₃ := general_split h he hy ho (dvd_mul_right ..) (dvd_mul_right ..)
    (show 2*(y*c)=l by rw [←mul_assoc];exact hy) (dvd_mul_of_dvd_left h₂ _) (by omega)
  have h₄ := (width_start h he).low
  have h₅ : y∣l := (dvd_mul_left y 2).trans ((dvd_mul_right ..).trans (dvd_of_eq hy))
  have h₆ : c∣l := (dvd_mul_left ..).trans (dvd_of_eq hy)
  have h₇ : mult (y*c) (q-p)=mult c (q-p)*mult y (q-p) := by
    rw [mul_comm y c,base_eq hd₀,h.odd_factor he h₆ ho h₅]
  have h₈ : mult (2*y*c) (q-p)=mult c (q-p)*(mult 2 (y*(q-p))*mult y (q-p)) := by
    rw [mul_comm _ c,base_eq hd₀,h.odd_factor he h₆ ho ((dvd_mul_right ..).trans (dvd_of_eq hy)),
      base_eq hd₀]
  rw [hy,h₄,mul_left_comm] at h₈
  rw [h₇] at h₃
  have h₉ := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (show 0<2*y*c by rw [hy];exact h.size))
  have h₁₀ := Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos ((by omega : 0< c).trans_le (mult_lower hd₀ c)) (h₉.trans_le (mult_lower hd₀ y))) (h₃.trans h₈)
  exact le_antisymm h₁ (h₁₀.trans_le h₀)

end A211384Track20
#print axioms A211384Track20.mixed_constant
