import A211384Track21TripleTernary

/-!
# Every binary first decrease on a prime power has base above 1250000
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
set_option maxHeartbeats 200000000

abbrev powerChoices (q i : ℕ) : Prop :=
    (q=7 ∧ i=7) ∨
    (q=23 ∧ i=4) ∨
    (q=29 ∧ i=4) ∨
    (q=31 ∧ i=4) ∨
    (q=53 ∧ i=3) ∨
    (q=59 ∧ i=3) ∨
    (q=61 ∧ i=3) ∨
    (q=67 ∧ i=3) ∨
    (q=71 ∧ i=3) ∨
    (q=73 ∧ i=3) ∨
    (q=79 ∧ i=3) ∨
    (q=83 ∧ i=3) ∨
    (q=89 ∧ i=3) ∨
    (q=97 ∧ i=3) ∨
    (q=101 ∧ i=3) ∨
    (q=103 ∧ i=3) ∨
    (q=107 ∧ i=3)

theorem power_choices (hq : q.Prime) (hq' : 3≤q) (hi : 3≤ i)
    (hl : 105105≤q^i) (hu : q^i≤1250000) (hn : 5000000<q*q^i) :
    powerChoices q i := by
  have hq₁ : q<108 := by
    by_contra! hh
    exact (by decide : 1250000<108^3).not_ge (((Nat.pow_le_pow_left hh 3).trans
      (Nat.pow_le_pow_right hq.pos hi)).trans hu)
  have hi₁ : i<13 := by
    by_contra! hh
    exact (by decide : 1250000<3^13).not_ge (((Nat.pow_le_pow_left hq' 13).trans
      (Nat.pow_le_pow_right hq.pos hh)).trans hu)
  have hs : ∀ q : Fin 108, ∀ i : Fin 13, A211384GreedyTable.prime q.val=true →
      3≤q.val → 3≤ i.val → 105105≤q.val^i.val → q.val^i.val≤1250000 →
      5000000<q.val*q.val^i.val → powerChoices q.val i.val := by decide +kernel
  exact hs ⟨q,hq₁⟩ ⟨i,hi₁⟩ ((A211384GreedyTable.prime_iff (by omega)).mpr hq) hq' hi hl hu hn

theorem power_band (h : First 2 q (q^i)) (ht : 1<t) (he : m*t=q*q^i-1)
    (ho : ¬2∣m) (ha : 3*q^i≤t) (hb : t≤5000000) : False := by
  have hz := h.power_top.binary_floor
  exact (h.transfer_power ht he (.inr ho)).1.not_ge (strict_two_large (by omega) ha hb).le

theorem First.binary_power_all (h : First 2 q (q^i)) : 1250000<q^i := by
  have hq : 3≤q := by have := h.ho;have := h.hq.two_le;omega
  by_contra! hu
  have hi : 3≤ i := by
    by_contra! hx
    have := h.power_top.binary_floor
    have hx : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hx with rfl|rfl|rfl
    · norm_num at this
    · rw [pow_one] at h hu
      exact (h.double_all (by omega)).not_ge hu
    exact h.binary_square_final.not_ge hu
  rcases power_choices h.hq hq hi h.power_top.binary_floor hu (h.far h.hq.two_le) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hh := h.transfer_power (by decide : 1<1921600)
      (by decide : 3*1921600=7*7^7-1) (.inr (by decide))
    exact hh.1.not_ge (offset_compare (u:=1922000) (y:=3843000) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)).le
  · have hh := h.transfer_power (by decide : 1<585122)
      (by decide : 11*585122=23*23^4-1) (.inr (by decide))
    exact hh.1.not_ge (offset_compare (u:=585500) (y:=1170000) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)).le
  · exact power_band h (by decide : 1<2930164) (by decide : 7*2930164=29*29^4-1)
      (by decide) (by decide) (by decide)
  · have hh := h.transfer_power (by decide : 1<1908610)
      (by decide : 15*1908610=31*31^4-1) (.inr (by decide))
    exact hh.1.not_ge (offset_compare (u:=1909000) (y:=3817000) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)).le
  · exact power_band h (by decide : 1<2630160) (by decide : 3*2630160=53*53^3-1)
      (by decide) (by decide) (by decide)
  · exact power_band h (by decide : 1<4039120) (by decide : 3*4039120=59*59^3-1)
      (by decide) (by decide) (by decide)
  · exact power_band h (by decide : 1<4615280) (by decide : 3*4615280=61*61^3-1)
      (by decide) (by decide) (by decide)
  · exact power_band h (by decide : 1<4030224) (by decide : 5*4030224=67*67^3-1)
      (by decide) (by decide) (by decide)
  · exact power_band h (by decide : 1<3630240) (by decide : 7*3630240=71*71^3-1)
      (by decide) (by decide) (by decide)
  · exact power_band h (by decide : 1<3155360) (by decide : 9*3155360=73*73^3-1)
      (by decide) (by decide) (by decide)
  · exact power_band h (by decide : 1<2996160) (by decide : 13*2996160=79*79^3-1)
      (by decide) (by decide) (by decide)
  · exact power_band h (by decide : 1<3650640) (by decide : 13*3650640=83*83^3-1)
      (by decide) (by decide) (by decide)
  · exact power_band h (by decide : 1<4182816) (by decide : 15*4182816=89*89^3-1)
      (by decide) (by decide) (by decide)
  · exact power_band h (by decide : 1<4215680) (by decide : 21*4215680=97*97^3-1)
      (by decide) (by decide) (by decide)
  · exact power_band h (by decide : 1<4162416) (by decide : 25*4162416=101*101^3-1)
      (by decide) (by decide) (by decide)
  · have hh := h.transfer_power (by decide : 1<2885920)
      (by decide : 39*2885920=103*103^3-1) (.inr (by decide))
    exact hh.1.not_ge (offset_compare (u:=2886000) (y:=5000000) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)).le
  · exact power_band h (by decide : 1<4854800) (by decide : 27*4854800=107*107^3-1)
      (by decide) (by decide) (by decide)

end A211384Track20
#print axioms A211384Track20.power_choices
#print axioms A211384Track20.power_band
#print axioms A211384Track20.First.binary_power_all
