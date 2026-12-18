import A211384Aligned20Square

/-!
# Square factors of the smaller cofactor and reduction modulo three
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem square_factor (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : l=x*(r*r)) (ho : ¬2∣r) :
    V=mult x (q-p)*mult r (q-p)^2 := by
  have hr : r∣l := by rw [hl];exact dvd_mul_of_dvd_right (dvd_mul_left ..) _
  have hx := h.grid_split he
  have ht := Nat.sub_pos_of_lt h.order
  have h₀ : mult l (q-p)=mult r ((x*r)*(q-p))*mult r (x*(q-p))*mult x (q-p) := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ ht)
    rw [←mult_eq,mul_assoc _ (mult x _),←mult_eq,mul_assoc _ (mult r _),←mult_eq,
      mul_left_comm r x,←mul_assoc x r,←mult_eq,show r*(x*r*(q-p))=l*(q-p) by rw [hl];ring]
  have h₁ : x*r∣l := by rw [hl,←mul_assoc];exact dvd_mul_right ..
  have h₂ : x∣l := by rw [hl];exact dvd_mul_right ..
  rw [←hx.2.1,h₀,h.odd_factor he hr ho h₁,h.odd_factor he hr ho h₂]
  ring

theorem odd_residue (h : Aligned n p q l V) (hl : ¬2∣l) : V%3=2 := by
  have := (show 3∣a 2 by decide).trans
    ((term_dvd (show 2∣l+1 by omega)).trans h.quotients.2.2.2.2.1)
  omega

theorem square_reduction (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l) (hl : l=x*(r*r)) :
    mult x (q-p)%3=2 ∧ ¬3∣mult r (q-p) := by
  have hr : ¬2∣r := by
    intro hh
    exact ho (by rw [hl];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hh _) _)
  have h₀ := h.odd_residue ho
  rw [h.square_factor he hl hr,sq,Nat.mul_mod,Nat.mul_mod (mult r _)] at h₀
  rcases (show mult r (q-p)%3=0 ∨ mult r (q-p)%3=1 ∨ mult r (q-p)%3=2 by omega)
    with h₁|h₁|h₁ <;> rw [h₁] at h₀ <;> omega

theorem odd_square_decrease (h : Aligned n p q l V) (ho : ¬2∣l) (hl : l=r^2) :
    Decrease n := by
  by_contra he
  have hh := (h.square_reduction he ho (x:=1) (r:=r) (by rw [hl,sq,one_mul])).1
  rw [mult,one_mul,Nat.div_self (pos _ (Nat.sub_pos_of_lt h.order))] at hh
  omega

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.square_factor
#print axioms A211384Reflect19.Aligned.odd_residue
#print axioms A211384Reflect19.Aligned.square_reduction
#print axioms A211384Reflect19.Aligned.odd_square_decrease
