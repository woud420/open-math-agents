import A211384Track21InteriorOddPart

/-!
# The last doubling before ld

Unless l=2, the odd part bound forces four to divide l. Writing
l=2u then makes u+1 odd. Comparing the (u+1)-row with the u-row
forces a strict drop at the single doubling from ud to ld.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


theorem interior_four (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1) (hl : 2< l) :
    4∣l := by
  by_contra hh
  have := odd_part_bound h he ht ho (show 2*(l/2)=l by omega) (by omega)
  omega

theorem interior_last_price (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1) (hl : 2< l) (hu : 2*u=l) :
    mult 2 (l*d)*mult (u+1) d ≤ V+2 ∧
    mult 2 (u*d)*mult u d = V := by
  have h₀ := interior_four h he ht ho hl
  obtain ⟨hd,_,g,_⟩ := reduced_width h he ht ho (fun _ _ hh => hh)
  have f := width_start h he
  rw [ht] at f
  have h₁ := (interior_before_square f g).1
  have h₂ : mult (u+1) d ≤ mult (u+1) (2*l*d) := by
    apply mono_product he (by omega) g.width (by omega) (.inl (by omega))
    have hb : (u+1)*(2*l)*d≤l*(l+1)*((l+1)*d) := by
      rw [←mul_assoc _ _ d]
      apply Nat.mul_le_mul_right
      rw [←mul_assoc _ 2 l, mul_comm _ l, mul_assoc l]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    exact hb.trans_lt f.top
  have h₃ : mult 2 (l*d)*mult (u+1) (2*l*d)=V+2 := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (Nat.mul_pos (show 0< l by omega) (by omega : 0< d)))
    rw [mul_right_comm,←mult_eq,mul_comm,←mul_assoc 2 l,←mult_eq,←h₁,←mult_eq]
    congr 1
    rw [←hu];ring
  have h₄ : mult 2 (u*d)*mult u d=V := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0< d))
    rw [mul_assoc,←mult_eq,←mult_eq,←mul_assoc,hu,mult_eq l,g.low]
  exact ⟨(Nat.mul_le_mul_left _ h₂).trans_eq h₃,h₄⟩

theorem interior_last_drop (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*d) (ho : ¬2∣l+1) (hl : 2< l) :
    mult 2 (l*d)< mult 2 (l/2*d) := by
  obtain ⟨hd,_,g,_⟩ := reduced_width h he ht ho (fun _ _ hh => hh)
  obtain ⟨h₀,h₁⟩ := interior_last_price h he ht ho hl (show 2*(l/2)=l by omega)
  have h₂ := Nat.le_mul_of_pos_left d (show 0< l by omega)
  have h₃ : 2*(l*d)< n := by
    rw [mul_left_comm,←mul_assoc]
    exact (Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ (show 2≤l+1 by omega))).trans_lt g.top
  have h₄ := high_double he (by omega : 12000≤l*d) h₃
  have h₅ : mult (l/2) d + 1 ≤ mult (l/2+1) d :=
    mult_increasing (show 0< d by omega) (Nat.lt_succ_self _)
  have h₆ := (Nat.mul_le_mul_left _ h₅).trans h₀
  rw [mul_add,mul_one] at h₆
  by_contra! hh
  have := Nat.mul_le_mul_right (mult (l/2) d) hh
  omega

end A211384Track20
#print axioms A211384Track20.interior_four
#print axioms A211384Track20.interior_last_price
#print axioms A211384Track20.interior_last_drop
