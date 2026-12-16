import A211384TriPrimeBelow
import A211384DilationSixthGlobal

/-!
# A strictly earlier fall below a reset at twenty-five times a prime
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Edge A211384Prong
set_option maxHeartbeats 3000000

variable {n p q s : ℕ}

theorem below_odd_product (hq : q.Prime) (hp : p.Prime) (hs : s=q*p)
    (hl : 8 ≤ s) (ho : ¬2∣s) (hv : mult 2 s=2) :
    ∃ t, 8≤t ∧ t < s ∧ 2 < mult 2 (t-1) ∧
      (∀ i, t ≤ i → i ≤ s → mult 2 i=2 ∧ 3∣a i ∧ ¬i.Prime) ∧
      (2^129 ≤ s → 5*s < 6*t) := by
  obtain ⟨t,ht,hu,hw,he⟩ := entry hl hv
  refine ⟨t,ht,hu.lt_of_ne ?_,hw,he,?_⟩
  · intro h
    subst t
    exact ho ((drop_two hl hv hw).2.2.2 q p hq hp hs)
  intro h
  have hl' : 2^128 ≤ 5*s/6 := by norm_num at h ⊢;omega
  obtain ⟨f,hf⟩ := A211384SixthBand.many hl'
  obtain ⟨hr,hr',hr''⟩ := hf 0
  by_contra! h₀
  exact (he _ (by omega : t ≤ f 0) (by omega)).2.2 hr

theorem five_below (hq : q.Prime) (hv : mult 2 (25*q)=2)
    (hw : 2 < mult 2 (25*q-1)) :
    M (25*q)=31*a (5*q) ∧ 3∣a (5*q) ∧ OddCross (5*q) ∧
    ((∃ t, 8≤t ∧ t<5*q ∧ 2 < mult 2 (t-1) ∧
      (∀ i, t ≤ i → i≤5*q → mult 2 i=2 ∧ 3∣a i ∧ ¬i.Prime) ∧
      (2^129 ≤ 5*q → 25*q < 6*t)) ∨
      (a (25*q)=62*a (5*q) ∧ mult 2 (25*q-1)=3 ∧
        mult 2 (5*q)=4 ∧ mult 2 (5*q-1) ≤ 5)) := by
  have h₀ := hq.two_le
  have h₁ := low_double (by omega) hv
  have h₂ : 3 ≤ q := by omega
  have h₃ : ¬2∣q := fun h => ((Nat.dvd_prime hq).mp h).elim (by omega) (by omega)
  have h₄ : 25*q=5*q*5 := by omega
  rw [h₄] at hv hw
  have h₅ := repeated_prime_drop (by decide : Nat.Prime 5) hq le_rfl h₂
    (by rw [show mult 5 5=31 by decide +kernel];decide) hv hw
  rw [←h₄,show mult 5 5=31 by decide +kernel,mul_comm q 5] at h₅
  obtain ⟨hM,h₆,_,h₇,h₈⟩ := h₅
  refine ⟨hM,h₆,h₇,?_⟩
  rcases h₈ with ⟨ha,_⟩|⟨ha,hb,hc,hd⟩
  · obtain ⟨t,ht,hu,hv',he,hf⟩ := below_odd_product hq (by decide : Nat.Prime 5)
      (show 5*q=q*5 by omega) (by omega) (by omega) ha
    exact .inl ⟨t,ht,hu,hv',he,fun h => by have := hf h;omega⟩
  exact .inr ⟨by omega,hd,ha,hb⟩

theorem five_reset_strict (hq : q.Prime) (hv : mult 2 (25*q)=2)
    (hw : 2 < mult 2 (25*q-1)) (ha : a (25*q)=M (25*q)) :
    ∃ t, 8≤t ∧ 5*t<25*q ∧ mult 2 t=2 ∧ 2 < mult 2 (t-1) := by
  obtain ⟨hM,_,_,h⟩ := five_below hq hv hw
  rcases h with ⟨t,ht,hu,hw',he,_⟩|⟨he,_⟩
  · exact ⟨t,ht,by omega,(he t le_rfl hu.le).1,hw'⟩
  have := pos _ (Nat.mul_pos (by decide : 0<5) hq.pos)
  omega

end A211384Tri
#print axioms A211384Tri.below_odd_product
#print axioms A211384Tri.five_below
#print axioms A211384Tri.five_reset_strict
