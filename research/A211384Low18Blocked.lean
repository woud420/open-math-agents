import A211384Low18Short
import A211384Low18Powers
import A211384MidRatio

/-!
# A uniform count of exceptional primes on the interval below a first loss at 16q
-/
namespace A211384Low18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k H i : ℕ}

open Finset

def Blocked (t : ℕ) : Prop :=
  (5040 ∣ a (3*t-1)) ∨
  ∃ c : ℕ, 36≤c ∧ c ∣ a (3*(t-1)) ∧ c ∣ a (3*t-1)

theorem blocked_residues (ht : t%64=43 ∨ t%96=43 ∨ t%112=43 ∨ t%140=47 ∨ t%154=89 ∨
    t%156=139 ∨ t%160=107 ∨ t%176=155 ∨ t%208=27 ∨ t%260=87) : Blocked t := by
  have big (e : ℕ) (he : e ∣ 3*t-1) (hv : 5040 ∣ a e) : Blocked t :=
    .inl (hv.trans (term_dvd he))
  have both (c d e : ℕ) (hc : 36≤c) (hd : d ∣ 3*(t-1)) (he : e ∣ 3*t-1)
      (hx : c ∣ a d) (hy : c ∣ a e) : Blocked t :=
    .inr ⟨c,hc,hx.trans (term_dvd hd),hy.trans (term_dvd he)⟩
  rcases ht with h|h|h|h|h|h|h|h|h|h
  · apply big 64 (by omega)
    rw [←table_eq 64 (by decide) (by decide)]
    decide +kernel
  · apply both 120 18 32 (by decide) (by omega) (by omega) <;>
      rw [←table_eq _ (by decide) (by decide)] <;> decide +kernel
  · apply both 72 42 16 (by decide) (by omega) (by omega) <;>
      rw [←table_eq _ (by decide) (by decide)] <;> decide +kernel
  · apply big 140 (by omega)
    rw [←table_eq 140 (by decide) (by decide)]
    decide +kernel
  · apply both 39 66 14 (by decide) (by omega) (by omega) <;>
      rw [←table_eq _ (by decide) (by decide)] <;> decide +kernel
  · apply both 120 18 52 (by decide) (by omega) (by omega) <;>
      rw [←table_eq _ (by decide) (by decide)] <;> decide +kernel
  · apply big 160 (by omega)
    rw [←table_eq 160 (by decide) (by decide)]
    decide +kernel
  · apply both 36 66 16 (by decide) (by omega) (by omega) <;>
      rw [←table_eq _ (by decide) (by decide)] <;> decide +kernel
  · apply both 72 78 16 (by decide) (by omega) (by omega) <;>
      rw [←table_eq _ (by decide) (by decide)] <;> decide +kernel
  · apply big 260 (by omega)
    rw [←table_eq 260 (by decide) (by decide)]
    decide +kernel

theorem blocked_jump (ht : 3≤t) (hp : t.Prime) (hc : Blocked t)
    (hv : mult 3 t<36) : mult 3 (t-1)≠mult 3 t := by
  intro hs
  have h₀ := scale_constant_dvd ht hp hs
  rw [show a 3=4 by decide] at h₀
  have h₁ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₂ := increasing (show 3*t-1<3*t by omega)
  have h₃ : a (3*t) = a (3*(t-1)) + mult 3 t := by
    rw [mult_eq 3 t,mult_eq 3 (t-1),hs,OMA.A211384.prime_increment t ht hp,mul_add,mul_one]
  rcases hc with h|⟨c,hc,hx,hy⟩
  · have ho := hp.eq_two_or_odd
    have hz := (by decide : 3∣a 2).trans (term_dvd (show 2∣t-1 by omega))
    have hg := mult_eq 3 (t-1)
    rw [hs] at hg
    rcases (show mult 3 t=4 ∨ mult 3 t=8 ∨ mult 3 t=12 ∨ mult 3 t=16 ∨ mult 3 t=20 ∨
      mult 3 t=24 ∨ mult 3 t=28 ∨ mult 3 t=32 by omega) with h'|h'|h'|h'|h'|h'|h'|h' <;>
      rw [h'] at hg <;> omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁) (Nat.dvd_sub hy hx)
  omega

theorem blocked_gap (hm : 2^128≤ m) (hp : t.Prime) (hc : Blocked t)
    (hl : m<t) (hu : 3*t<n) (hx : a n≤36*a m) :
    a (3*(t-1))+a m ≤ a (3*t) := by
  have h₁ := increasing hl
  have h₂ := increasing hu
  have h₃ := Nat.lt_of_mul_lt_mul_right (show mult 3 t*a t<36*a t by rw [←mult_eq];omega)
  by_contra! h
  exact blocked_jump (by norm_num at hm;omega) hp hc h₃
    (bounded_steady (by decide) hm hp hl hu hx (by decide : 1≤3) le_rfl h)

theorem blocked_bound (hm : 2^128≤ m) (hn : 3*z≤n) (hz : m≤z) (hx : a n≤36*a m)
    (S : Finset ℕ) (hS : ∀ t ∈ S, z<t ∧ t.Prime ∧ Blocked t ∧ 3*t<n) :
    a (3*z) + S.card*a m ≤ a n := by
  suffices ∀ T : Finset ℕ, T⊆S → ∀ j, z≤j → (∀ i ∈ T, i≤j) →
      a (3*z) + T.card*a m ≤ a (3*j) by
    exact (this S le_rfl (n/3) (by omega) (fun i hi => by
      have := (hS i hi).2.2.2;omega)).trans (increasing.monotone (by omega))
  intro T
  induction T using Finset.induction_on_max with
  | empty =>
    intro _ j hj _
    simpa using increasing.monotone (Nat.mul_le_mul_left 3 hj)
  | @insert i T hmax ih =>
    intro ht j _ hb
    obtain ⟨hl,hp,hr,hu⟩ := hS i (ht (mem_insert_self i T))
    have h₀ : i∉T := fun h => (hmax i h).false
    have h₁ := ih ((subset_insert i T).trans ht) (i-1) (by omega) fun l hh => by
      have := hmax l hh
      omega
    have h₂ := blocked_gap hm hp hr (hz.trans_lt hl) hu hx
    have h₃ := increasing.monotone (Nat.mul_le_mul_left 3 (hb i (mem_insert_self i T)))
    rw [card_insert_of_notMem h₀,add_mul,one_mul]
    omega

theorem blocked_sixteen (hq : q.Prime) (hl : FirstLow (16*q))
    (S : Finset ℕ) (hS : ∀ t ∈ S, 8*q<t ∧ t.Prime ∧ Blocked t ∧ 3*t<32*q) :
    S.card≤23 := by
  have hd := hl.large
  obtain ⟨_,ha,hb,_⟩ := first_sixteen hq hl
  have hm : 2^128≤8*q := by
    by_contra! hh
    have := A211384Universal.Budget.effective (m:=8*q) (z:=32*q) (by omega) hh.le (by omega)
    omega
  have h₀ := blocked_bound hm (by omega) le_rfl hb.le S hS
  have h₁ := increasing (show 16*q<3*(8*q) by omega)
  by_contra! h₂
  have := Nat.mul_le_mul_right (a (8*q)) (show 24≤S.card by omega)
  omega

theorem blocked_seven (h : A211384Six18.window 0 15000) (hq : q.Prime)
    (hl : FirstLow (16*q)) (S : Finset ℕ)
    (hS : ∀ t ∈ S, 48*q+4<5*t ∧ t.Prime ∧ Blocked t ∧ 3*t<32*q) : S.card≤7 := by
  have hd := hl.large
  have hb := (first_sixteen hq hl).2.2.1
  have hm : 2^128≤8*q := by
    by_contra! hh
    have := A211384Universal.Budget.effective (m:=8*q) (z:=32*q) (by omega) hh.le (by omega)
    omega
  let z := (48*q+4)/5
  have h₁ := short_prior h (m:=8*q) (n:=3*z) (by omega) (by unfold z;omega) hl
    (by unfold z;omega)
  have h₂ := blocked_bound hm (z:=z) (by unfold z;omega) (by unfold z;omega)
    hb.le S (by
      intro i hi
      obtain ⟨hi',hp,hr,hu⟩ := hS i hi
      exact ⟨by unfold z;omega,hp,hr,hu⟩)
  by_contra! h₃
  have := Nat.mul_le_mul_right (a (8*q)) (show 8≤S.card by omega)
  omega

end A211384Low18
#print axioms A211384Low18.blocked_sixteen
#print axioms A211384Low18.blocked_seven
