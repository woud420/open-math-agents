import A211384Odd20Spread
import A211384Bit19Preserve
import A211384Dual18Big

namespace A211384Odd20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}

theorem growth_close (hb : ¬BinaryLoss (2*d)) (hx : 0<x) (hg : 8≤z-x) (hz : z≤d) (hh : z≤2*x) :
    2*(z-x)^29*a x < (3*18420008^29)*a (2*z) := by
  obtain ⟨k,hk,ho,h₁,h₂,h₃⟩ := scaled hb hg (by omega)
  obtain ⟨y,hy,hy',ha,hb'⟩ := odd_between hk (by omega : 8*k≤x) (by omega : x+2*k<z)
  have h₄ := density hb hy hy' hk ho (hb'.trans_le hz) h₃
  have h₅ := Nat.mul_le_mul h₄ (increasing.monotone ha.le)
  rw [mul_assoc 3,←mult_eq 2 (k*y)] at h₅
  have h₆ := increasing (Nat.mul_lt_mul_of_pos_left hb' (by decide : 0<2))
  have h₇ := Nat.pow_lt_pow_left (show z-x<18420008*k by omega) (by decide : 29≠0)
  rw [mul_pow] at h₇
  calc
    _ < 2*(18420008^29*k^29)*a x :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h₇ (by decide)) (pos _ hx)
    _ = 18420008^29*(2*k^29*a x) := by ac_rfl
    _ ≤ 18420008^29*(3*a (2*z)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

theorem growth (hb : ¬BinaryLoss (2*d)) (hx : 0<x) (hg : 16≤z-x) (hz : z≤d) :
    2*(z-x)^29*a x < (3*36840016^29)*a (2*z) := by
  let w := max x ((z+1)/2)
  have hw : x≤w ∧ z≤2*w ∧ 8≤z-w ∧ z-x≤2*(z-w) := by
    unfold w;omega
  have h₁ := growth_close hb (hx.trans_le hw.1) hw.2.2.1 hz hw.2.1
  have h₂ := Nat.pow_le_pow_left hw.2.2.2 29
  rw [mul_pow] at h₂
  calc
    _ ≤ 2*(2^29*(z-w)^29)*a w := Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂)
      (increasing.monotone hw.1)
    _ = 2^29*(2*(z-w)^29*a w) := by ac_rfl
    _ < 2^29*(3*18420008^29*a (2*z)) := Nat.mul_lt_mul_of_pos_left h₁ (by decide)
    _ = _ := by rw [show (36840016:ℕ)=2*18420008 by decide,mul_pow];ac_rfl

theorem pair_growth (hb : ¬BinaryLoss (2*d)) (hp : p∈d.primeFactors)
    (hq : q∈d.primeFactors) (hg : 16≤d/q-d/p) :
    2*(d/q-d/p)^29 < 3*36840016^29 *
      (mult 2 (d/q)*mult 2 (d/p)*shared d p q) := by
  have hz := growth hb (row_pos hp) hg (Nat.div_le_self d q)
  have hw : a (d/q) ∣ a (2*(d/p))*shared d p q :=
    (lift_iff (pos _ (row_pos hq))).mpr (shared_dvd hp hq)
  have ht := Nat.le_of_dvd (Nat.mul_pos (pos _ (Nat.mul_pos (by decide : 0<2) (row_pos hp)))
    (shared_pos hp q)) hw
  rw [mult_eq 2 (d/p)] at ht
  rw [mult_eq 2 (d/q)] at hz
  apply Nat.lt_of_mul_lt_mul_right (a:=a (d/p))
  exact hz.trans_le ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)).trans_eq (by ac_rfl))

theorem large_growth (hb : ¬BinaryLoss (2*d)) (hd : 6250005000000<d)
    (hx : 0<x) (hu : 3*x≤2*d) : 4*d^11*a x < a (2*d) := by
  let w := 2*d/3
  have hw : x≤w ∧ d≤2*w ∧ 8≤d-w ∧ d≤3*(d-w) := by unfold w;omega
  have hg := growth_close hb (hx.trans_le hw.1) hw.2.2.1 (le_refl d) hw.2.1
  have h₁ : 4*3*18420008^29*3^29 ≤ 2*d^18 :=
    (by decide : 4*3*18420008^29*3^29 ≤ 2*6250005000000^18).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd.le _))
  have h₂ := Nat.pow_le_pow_left (show d≤3*(d-w) by omega) 29
  rw [mul_pow] at h₂
  have h₃ := Nat.mul_le_mul_right (d^11) h₁
  rw [mul_assoc 2,←pow_add] at h₃
  have h₄ := Nat.mul_le_mul_left 2 h₂
  have h₅ : 3*18420008^29*(4*d^11) ≤ 2*(d-w)^29 := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0<3^29)
    calc
      _ = 4*3*18420008^29*3^29*d^11 := by ac_rfl
      _ ≤ 2*d^29 := h₃
      _ ≤ _ := h₄.trans_eq (by ac_rfl)
  apply Nat.lt_of_mul_lt_mul_left (a:=3*18420008^29)
  rw [←mul_assoc]
  exact (Nat.mul_le_mul h₅ (increasing.monotone hw.1)).trans_lt hg

theorem row (hb : ¬BinaryLoss (2*d)) (hd : 6250005000000<d)
    (hp : p∈d.primeFactors) (hp' : 3≤p) : 4*d^11 < mult p (2*(d/p)) := by
  have h := Nat.mul_le_mul_right (d/p) hp'
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)] at h
  have hn := large_growth hb hd (Nat.mul_pos (by decide : 0<2) (row_pos hp)) (by omega)
  rw [←at_row hp (by decide : 0<2)] at hn
  exact Nat.lt_of_mul_lt_mul_right hn

theorem many_factors (h : Bounded d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) :
    ∃ q∈d.primeFactors, q≠p ∧ d^11<shared d p q^(d.primeFactors.card-1) ∧
      Nat.Coprime (shared d p q) (shared d q p) := by
  have hd := h.size
  have hp' : 3≤p := by
    have ho := h.odd
    have hl := Nat.dvd_of_mem_primeFactors hp
    have hh := (Nat.prime_of_mem_primeFactors hp).two_le
    by_contra! he
    exact ho ((show p=2 by omega) ▸ hl)
  obtain ⟨q,hq,hpq,_,hx,hy⟩ := largest (by omega) hv hw hp hp'
  exact ⟨q,hq,hpq,Nat.lt_of_mul_lt_mul_left ((row h.earlier hd hp hp').trans_le hx),hy⟩

end A211384Odd20
#print axioms A211384Odd20.growth
#print axioms A211384Odd20.pair_growth
#print axioms A211384Odd20.many_factors
