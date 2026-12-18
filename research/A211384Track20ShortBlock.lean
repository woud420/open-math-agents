import A211384Track20BitJump

/-!
# No strict quotient drop in a two term geometric sum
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
variable {G L h X : ℕ}

theorem short_block (hH : 1<H) (hG : G∣H) (hB : 3≤B) (hh : 0<h)
    (he : X=(H-1)*B+1) (hl : L=G+1+h*X) (hb : L*B=G*(H+1)) :
    False := by
  have ht : H-1+1=H := Nat.sub_add_cancel (by omega)
  have h₀ : h*B*B<G := by
    by_contra! h₀
    have h₁ := Nat.mul_le_mul_left (H-1) h₀
    have h₂ := Nat.mul_le_mul_left G (by omega : 2≤B)
    rw [hl,he] at hb
    nlinarith [congrArg (G*·) ht]
  have hlt : h*B+B<h*B*B := by
    have h₁ := Nat.mul_le_mul_right B hh
    have h₂ := Nat.mul_le_mul_left (h*B) hB
    omega
  have h₁ : G∣h*B*B-(h*B+B) := by
    have h₂ : L*B+h*B*B=G*B+h*H*B*B+(h*B+B) := by
      rw [hl,he]
      nlinarith [congrArg (fun i => h*i*B*B) ht]
    have h₃ : G∣G*B+h*H*B*B :=
      dvd_add (dvd_mul_right ..)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hG _) _) _)
    have h₄ : h*B*B ≡ h*B+B [MOD G] := by
      rw [hb] at h₂
      have hx := congrArg (·%G) h₂
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_right ..),zero_add,Nat.mod_mod,
        Nat.add_mod (G*B+h*H*B*B),Nat.mod_eq_zero_of_dvd h₃,zero_add,Nat.mod_mod] at hx
      exact hx
    exact (Nat.modEq_iff_dvd' hlt.le).mp h₄.symm
  exact h₀.not_ge ((Nat.le_of_dvd (by omega) h₁).trans (Nat.sub_le ..))

end A211384Track20
#print axioms A211384Track20.short_block
