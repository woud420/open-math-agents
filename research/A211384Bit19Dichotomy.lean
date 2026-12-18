import A211384Dyn19Rough
import A211384Offset19TripleShift
import A211384Offset19Sift
import A211384Dyn19Cut

/-!
# Steady primes whenever two large cofactors are unavailable
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Offset19
theorem binary_data (hn : 8≤n) (hv : mult 2 n=2) (hw : 2< mult 2 (n-1))
    (h : ¬Simultaneous 243 n) :
    2^128<n/2 ∧ a (4*(n/2))≤56*a (n/2) ∧ (changes (n/2)).card ≤ 80 := by
  classical
  obtain ⟨q,hq,_,hm,_,hx⟩ := (A211384AP19.both hn hv hw).resolve_left h
  refine ⟨hm,?_⟩
  rcases hx with ⟨rfl,hb,_⟩|⟨rfl,hb,_⟩
  · rw [show 64*q/2=32*q by omega]
    refine ⟨?_,changes64 hq hv hw⟩
    rw [show 4*(32*q)=2*(64*q) by omega,mult_eq 2 (64*q),hv,
      show 64*q=2*(32*q) by omega,mult_eq 2 (32*q),hb]
    omega
  rw [show 128*q/2=64*q by omega]
  have hh := A211384Dyn19.plateau128 hq hv hw
  refine ⟨by rw [hh.four];omega,le_trans (A211384Dyn19.charge_total hh _ ?_) (by decide : 50≤80)⟩
  intro i hi
  obtain ⟨hh',hp,hu,hs⟩ := mem_filter.mp hi
  exact ⟨hp,(mem_Ioc.mp hh').1,hu,hs⟩

structure Sample (m t : ℕ) : Prop where
  prime : t.Prime
  lower : m<t
  upper : 3*t<4*m
  residue : t%96=11
  steady : A211384Offset19.balanced t
  feasible : Allowed t
  multiplier : a (3*(t-1))=M (3*(t-1)) ∨
      a (3*(t-1))=2*M (3*(t-1)) ∨ a (3*(t-1))=4*M (3*(t-1))

theorem from_balance (_hm : 2^128≤ m) (hu : a (4*m)≤56*a m)
    (hp : t.Prime) (hl : m<t) (hx : 3*t<4*m) (hr : t%32=11)
    (hb : A211384Offset19.balanced t) : Sample m t := by
  have h₀ := (increasing hx).trans_le hu
  rw [mult_eq] at h₀
  have h₁ := increasing hl
  have hv := Nat.lt_of_mul_lt_mul_right (show mult 3 t*a t<56*a t by omega)
  have ha := allowed (by omega) hp hv hb.2.1
  exact ⟨hp,hl,hx,(ha.2 hr).1,hb,ha,hb.jump hp hr hv⟩

theorem many_samples (hn : 8≤n) (hv : mult 2 n=2) (hw : 2< mult 2 (n-1))
    (h : ¬Simultaneous 243 n) (hk : 1000000*k*costLog (n/2)≤3*(n/2)) :
    ∃ f : Fin (k-80) ↪o ℕ, ∀ i, Sample (n/2) (f i) := by
  classical
  obtain ⟨hm,hu,hc⟩ := binary_data hn hv hw h
  obtain ⟨f,hf⟩ := supply_log hm.le hk
  let s := univ.image f
  have hs : s.card=k := (card_image_of_injective _ f.injective).trans (card_univ.trans (Fintype.card_fin _))
  have := le_card_sdiff (changes (n/2)) s
  have h₁ : k-80≤(s\changes (n/2)).card := by omega
  refine ⟨(s\changes (n/2)).orderEmbOfCardLe h₁,fun i => ?_⟩
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp ((s\changes (n/2)).orderEmbOfCardLe_mem h₁ i)
  obtain ⟨j,_,hj⟩ := mem_image.mp hi
  rw [←hj] at hi' ⊢
  obtain ⟨hp,hl,hx,hr⟩ := hf j
  refine from_balance hm.le hu hp hl hx hr ?_
  by_contra hb
  exact hi' (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hp,hx,hb⟩)

end A211384Bit19
#print axioms A211384Bit19.binary_data
#print axioms A211384Bit19.many_samples
