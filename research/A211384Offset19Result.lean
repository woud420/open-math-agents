import A211384Offset19Rough

/-!
# Joint consequences for primes inside a drop at 64 times a prime
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
open A211384Bit19
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

structure Regular (t : ℕ) : Prop where
  residue : t%96=11
  stable : balanced t
  sieve : Allowed t
  terms : ∀ d, 2*d∣t-1 → Rough (a (2*d)) (a (3*d)) (a (4*d)) (a (6*d))
  factors : ∀ d, 2*d∣t-1 → 1<d → d<8285 → d.Prime ∨ d=305
  greedy : a (3*(t-1))=M (3*(t-1)) ∨
    a (3*(t-1))=2*M (3*(t-1)) ∨ a (3*(t-1))=4*M (3*(t-1))
  shifted : (a (2*t-1)).gcd (a (3*t-1))≤2056 ∨
    (3*a (3*t-1)=4*a (2*t-1) ∧ 3*mult 3 t=4*mult 2 t ∧ mult 2 t≠24 ∧
    540∣a (2*t-1))

theorem balanced.regular (hb : balanced t) (hp : t.Prime) (ht : t%32=11)
    (hl : m<t) (hu : 3*t<4*m) (he : mult 2 (2*m-1)=3)
    (h₂ : a (2*m)=28*a m) (h₃ : a (3*m)≤48*a m) (h₄ : a (4*m)≤56*a m) :
    Regular t := by
  have ha := increasing hl
  have hv := increasing hu
  have hy : mult 3 t<56 := Nat.lt_of_mul_lt_mul_right
    (show mult 3 t*a t<56*a t by rw [←mult_eq];omega)
  have hs := allowed (by omega) hp hy hb.2.1
  exact ⟨(hs.2 ht).1,hb,hs,fun _ => hb.rough hp ht hl hu he h₃ h₄,
    fun _ => hb.no_composite hp ht hl hu he h₃ h₄,hb.jump hp ht hy,
    hb.shifted hp ht hl hu h₂ h₃ h₄⟩

theorem many64 (hq : q.Prime) (hv : mult 2 (64*q)=2) (hw : 2< mult 2 (64*q-1))
    (hk : 1000000*k*costLog (32*q)≤3*(32*q)) :
    ∃ g : Fin (k-80) ↪o ℕ, ∀ i, (g i).Prime ∧ 32*q<g i ∧ 3*g i<128*q ∧ Regular (g i) := by
  classical
  obtain ⟨hm,hg,_⟩ := row64 hq hv hw
  obtain ⟨_,hb,he,_⟩ := at64 A211384Bit19.four hq hv hw
  obtain ⟨f,hf⟩ := supply_log hm.le hk
  let s := univ.image f
  have hs : s.card=k := (card_image_of_injective _ f.injective).trans (card_univ.trans (Fintype.card_fin _))
  have ht := changes64 hq hv hw
  have h₀ := le_card_sdiff (changes (32*q)) s
  have h₁ : k-80≤(s\changes (32*q)).card := by omega
  refine ⟨(s\changes (32*q)).orderEmbOfCardLe h₁,fun i => ?_⟩
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp ((s\changes (32*q)).orderEmbOfCardLe_mem h₁ i)
  obtain ⟨j,_,hj⟩ := mem_image.mp hi
  rw [←hj] at hi' ⊢
  obtain ⟨hp,hl,hu,hr⟩ := hf j
  have h₂ : balanced (f j) := by
    by_contra h
    exact hi' (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hp,hu,h⟩)
  have h₃ : a (3*(32*q))≤48*a (32*q) := by
    rw [mult_eq]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₄ : a (4*(32*q))=56*a (32*q) := by
    rw [show 4*(32*q)=2*(64*q) by omega,mult_eq 2 (64*q),hv,hb]
    ring
  rw [show 64*q=2*(32*q) by omega] at he hb
  exact ⟨hp,hl,by omega,h₂.regular hp hr hl hu he hb h₃ h₄.le⟩

end A211384Offset19
#print axioms A211384Offset19.many64
