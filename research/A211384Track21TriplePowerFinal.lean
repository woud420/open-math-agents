import A211384Track21TripleSeven
import A211384Track21Range3
import A211384Track21Range5
import A211384Track21QuadFloor

/-!
# A common lower bound for first decreases at prime power bases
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


set_option exponentiation.threshold 5000
set_option maxHeartbeats 150000000

private theorem five_from_four (h : First 5 q z)
    (hb : B< mult 4 (q*z)) (hc : a (5*z)≤B*a z) : False := by
  have h₁ := increasing.monotone (show 4*(q*z)≤5*(q*z) by omega)
  rw [mult_eq,mult_eq 5] at h₁
  have hz := h.hz
  have hn := Nat.mul_le_mul h.hq.two_le hz
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega : 0<q*z))
  have h₃ := Nat.mul_lt_mul_of_pos_right ((hb.trans_le h₂).trans h.hd) (pos _ (by omega : 0<z))
  rw [←mult_eq] at h₃
  exact h₃.not_ge hc

theorem seven_five (h : First 5 7 (7^7)) : False := by
  apply five_from_four h (far_q4 h.prior (by decide) (by decide))
  apply (increasing.monotone (by decide : 5*7^7≤4118000)).trans
  rw [←readTerm_eq (by decide) (by decide) (by decide +kernel),←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem twentynine_five (h : First 5 29 (29^4)) : False := by
  exact five_from_four h (large_four h.prior (by decide) (by decide))
    (small_five (by decide) (by decide))

private theorem small_power_band (h : First p q (q^i)) (hp : p=3 ∨ p=5)
    (ht : 1<t) (he : m*t=q*q^i-1) (hl : 3*q^i≤t) (hu : 5000000≤3*t)
    (hv : t≤5000000) (hw : p=5 → 5*q^i≤t) : False := by
  rcases hp with rfl|rfl
  · exact (h.transfer_power ht he (.inl (by decide))).1.not_ge (range_3 h.hz hl hu hv).le
  exact (h.transfer_power ht he (.inl (by decide))).1.not_ge
    (range_5 h.hz (hw rfl) (by omega) hv).le

theorem First.power_final (h : First p q (q^i)) (hq : p≤q) : 1250000<q^i := by
  by_contra! hu
  obtain ⟨hp,hq',_,ht⟩ := h.small_power_residual hq hu
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact small_power_band h hp (by decide : 1<2882400)
      (by decide : 2*2882400=7*7^7-1) (by decide) (by decide) (by decide)
      (by intro he; subst p; exact (seven_five h).elim)
  · exact small_power_band h hp (by decide : 1<3218171)
      (by decide : 2*3218171=23*23^4-1) (by decide) (by decide) (by decide)
      (by intro _;decide)
  · exact small_power_band h hp (by decide : 1<2930164)
      (by decide : 7*2930164=29*29^4-1) (by decide) (by decide) (by decide)
      (by intro he; subst p; exact (twentynine_five h).elim)
  · exact small_power_band h hp (by decide : 1<4771525)
      (by decide : 6*4771525=31*31^4-1) (by decide) (by decide) (by decide)
      (by intro _;decide)
  · exact small_power_band h hp (by decide : 1<3945240)
      (by decide : 2*3945240=53*53^3-1) (by decide) (by decide) (by decide)
      (by intro _;decide)
  · exact small_power_band h hp (by decide : 1<4039120)
      (by decide : 3*4039120=59*59^3-1) (by decide) (by decide) (by decide)
      (by intro _;decide)
  · exact small_power_band h hp (by decide : 1<4615280)
      (by decide : 3*4615280=61*61^3-1) (by decide) (by decide) (by decide)
      (by intro _;decide)
  · exact small_power_band h hp (by decide : 1<4030224)
      (by decide : 5*4030224=67*67^3-1) (by decide) (by decide) (by decide)
      (by intro _;decide)
  · exact small_power_band h hp (by decide : 1<4235280)
      (by decide : 6*4235280=71*71^3-1) (by decide) (by decide) (by decide)
      (by intro _;decide)
  · exact small_power_band h hp (by decide : 1<4733040)
      (by decide : 6*4733040=73*73^3-1) (by decide) (by decide) (by decide)
      (by intro _;decide)
  · exact small_power_band h hp (by decide : 1<4868760)
      (by decide : 8*4868760=79*79^3-1) (by decide) (by decide) (by decide)
      (by intro _;decide)
  · exact small_power_band h hp (by decide : 1<4745832)
      (by decide : 10*4745832=83*83^3-1) (by decide) (by decide) (by decide)
      (by intro _; decide)
  all_goals omega

end A211384Track20
#print axioms A211384Track20.seven_five
#print axioms A211384Track20.twentynine_five
#print axioms A211384Track20.First.power_final
