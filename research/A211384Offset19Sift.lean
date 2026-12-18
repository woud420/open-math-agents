import A211384Offset19Sieve

/-!
# What the prime sieve forces on the lower indices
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

theorem Allowed.avoids (ha : Allowed t) (hr : t%32=11) (hd : 2*d∣t-1) :
    ¬18∣a (2*d) ∧ ¬5∣a (6*d) ∧ ¬72∣a (6*d) := by
  have hs := term_dvd hd
  have hx := Nat.mul_dvd_mul_left 3 hd
  rw [←mul_assoc] at hx
  have hg : a (6*d)∣a (3*(t-1)) := term_dvd hx
  obtain ⟨_,_,h₁,h₂,h₃⟩ := ha.2 hr
  exact ⟨fun h => h₁ (h.trans hs),fun h => h₂ (h.trans hg),fun h => h₃ (h.trans hg)⟩

theorem Allowed.small (ha : Allowed t) (hr : t%32=11)
    (hd : 2*d∣t-1) (hu : d≤100) : d=1 ∨ d=5 ∨ d=23 ∨ d=41 ∨ d=61 := by
  obtain ⟨h₁,h₂,h₃⟩ := ha.avoids hr hd
  have hd' : 0<d := by
    have := Nat.pos_of_dvd_of_pos hd (show 0<t-1 by omega)
    omega
  have ho : ¬2∣d := by
    intro h
    have := (Nat.mul_dvd_mul_left 2 h).trans hd
    omega
  rw [←table_eq _ (by omega) (by omega)] at h₁ h₂ h₃
  have cert : ∀ j : Fin 101, 0<j.val → ¬2∣j.val → ¬18∣table5 (2*j.val) →
      ¬5∣table5 (6*j.val) → ¬72∣table5 (6*j.val) →
      j.val=1 ∨ j.val=5 ∨ j.val=23 ∨ j.val=41 ∨ j.val=61 := by decide +kernel
  exact cert ⟨d,by omega⟩ hd' ho h₁ h₂ h₃

theorem Allowed.pairs (ha : Allowed t) (hr : t%32=11)
    (hp : p.Prime) (hq : q.Prime) (h₁ : p≤q) (h₂ : q≤100) (hd : 2*(p*q)∣t-1) :
    p=5 ∧ q=61 := by
  have hl := hp.two_le
  have he := ha.small hr ((Nat.mul_dvd_mul_left 2 (dvd_mul_right p q)).trans hd) (by omega)
  have hf := ha.small hr ((Nat.mul_dvd_mul_left 2 (dvd_mul_left q p)).trans hd) h₂
  have hg : p*q≤10000 := by
    simpa using Nat.mul_le_mul (show p≤100 by omega) h₂
  obtain ⟨ha',hb',_⟩ := ha.avoids hr hd
  have hm := Nat.mul_le_mul hl hq.two_le
  rw [←table_eq _ (by omega) (by omega)] at ha' hb'
  rcases he with rfl|rfl|rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl|rfl|rfl <;>
    first | omega | exact False.elim (ha' (by decide +kernel)) |
      exact False.elim (hb' (by decide +kernel))

theorem surviving (hm : 2^128≤ m) (hx : a (4*m)≤56*a m)
    (f : Fin k ↪o ℕ) (hf : ∀ i, (f i).Prime ∧ m<f i ∧ 3*f i<4*m ∧ f i%32=11) :
    ∃ g : Fin (k+mult 3 m-55) ↪o ℕ, ∀ i, (g i).Prime ∧ m<g i ∧ 3*g i<4*m ∧
      g i%96=11 ∧ Allowed (g i) := by
  classical
  let s := univ.image f
  have hs : s.card=k := (card_image_of_injective _ f.injective).trans (card_univ.trans (Fintype.card_fin _))
  have ht := failure_count hm hx
  have h₀ := le_card_sdiff (failures m) s
  have h₁ : k+mult 3 m-55≤(s\failures m).card := by omega
  refine ⟨(s\failures m).orderEmbOfCardLe h₁,fun i => ?_⟩
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp ((s\failures m).orderEmbOfCardLe_mem h₁ i)
  obtain ⟨j,_,hj⟩ := mem_image.mp hi
  rw [←hj] at hi' ⊢
  obtain ⟨hp,hl,hu,hr⟩ := hf j
  have he : Allowed (f j) := by
    by_contra h
    exact hi' (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hp,hu,h⟩)
  exact ⟨hp,hl,hu,(he.2 hr).1,he⟩

theorem surviving64 (hq : q.Prime) (hv : mult 2 (64*q)=2) (hw : 2< mult 2 (64*q-1))
    (hk : 1000000*k*costLog (32*q)≤3*(32*q)) :
    ∃ g : Fin (k+mult 3 (32*q)-55) ↪o ℕ, ∀ i, (g i).Prime ∧ 32*q<g i ∧ 3*g i<128*q ∧
      g i%96=11 ∧ Allowed (g i) := by
  have hm := (row64 hq hv hw).1
  obtain ⟨f,hf⟩ := supply_log hm.le hk
  have hb := (at64 A211384Bit19.four hq hv hw).2.1
  have he : a (4*(32*q))=56*a (32*q) := by
    rw [show 4*(32*q)=2*(64*q) by omega,mult_eq 2 (64*q),hv,hb]
    ring
  have hh := surviving hm.le he.le f hf
  rw [show 4*(32*q)=128*q by omega] at hh
  exact hh

end A211384Offset19
#print axioms A211384Offset19.Allowed.small
#print axioms A211384Offset19.Allowed.pairs
#print axioms A211384Offset19.surviving64
