import A211384Offset19At64
import A211384Bit19LogPrimes

/-!
# A necessary sieve for a drop at 64 times a prime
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

/-- A prime whose tripling quotient can stay constant below 56. -/
def Allowed (t : ℕ) : Prop :=
  (a (3*(t-1))).gcd (a (3*t-1)) < 56 ∧
  (t%32=11 → t%96=11 ∧ (mult 3 t=28 ∨ mult 3 t=32 ∨ mult 3 t=44 ∨ mult 3 t=52) ∧
    ¬18∣a (t-1) ∧ ¬5∣a (3*(t-1)) ∧ ¬72∣a (3*(t-1)))

theorem allowed (ht : 3<t) (hp : t.Prime) (hv : mult 3 t<56)
    (hs : mult 3 (t-1)=mult 3 t) : Allowed t := by
  have h₀ := scale_constant_dvd (by omega) hp hs
  rw [show a 3=4 by decide] at h₀
  have h₁ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₂ := increasing (show 3*t-1<3*t by omega)
  have h₃ : a (3*t) = a (3*(t-1)) + mult 3 t := by
    rw [mult_eq 3 t,mult_eq 3 (t-1),hs,OMA.A211384.prime_increment t (by omega) hp,mul_add,mul_one]
  have h₄ : (a (3*(t-1))).gcd (a (3*t-1)) < 56 := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁)
      (Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))
    omega
  refine ⟨h₄,fun hr => ?_⟩
  have h₅ := (by decide +kernel : 360∣a 32).trans (term_dvd (show 32∣3*t-1 by omega))
  have h₆ := (by decide : 12∣a 6).trans (term_dvd (show 6∣3*(t-1) by omega))
  have h₇ := (by decide : 3∣a 2).trans (term_dvd (show 2∣t-1 by omega))
  have h₈ : ¬5∣a (3*(t-1)) := by omega
  have h₉ : ¬72∣a (3*(t-1)) := by omega
  have h₁₀ := mult_eq 3 (t-1)
  rw [hs] at h₁₀
  have hh : ¬3∣t := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have hl : 28≤ mult 3 t := le_of_not_gt fun h => A211384Reflect19.residue32 hp hr h hs
  refine ⟨?_,?_,?_,h₈,h₉⟩
  · by_contra! h
    have h₁₁ : t%96=43 ∨ t%96=75 := by omega
    rcases h₁₁ with e|e
    · exact h₈ ((by decide +kernel : 5∣a 18).trans (term_dvd (by omega)))
    · exact hh (by omega)
  · by_contra! h
    rcases (show mult 3 t=36 ∨ mult 3 t=40 ∨ mult 3 t=48 by omega) with e|e|e <;>
      rw [e] at h₁₀ <;> omega
  · intro h
    apply h₉
    rw [h₁₀]
    exact Nat.mul_dvd_mul h₀ h

/-- The actual number of failures among all primes, across residue classes. -/
noncomputable def failures (m : ℕ) : Finset ℕ := by
  classical
  exact (Ioc m (4*m)).filter fun t => t.Prime ∧ 3*t<4*m ∧ ¬Allowed t

theorem failure_count (hm : 2^128≤ m) (hx : a (4*m)≤56*a m) :
    mult 3 m + (failures m).card < 56 := by
  classical
  have hm' : 100≤ m := (by decide : 100≤2^128).trans hm
  have estimate (T : Finset ℕ) (ht : T⊆failures m) (j : ℕ) (hj : m≤j) (hb : ∀ i ∈ T, i≤j) :
      a (3*m) + T.card*a m ≤ a (3*j) := by
    induction T using Finset.induction_on_max generalizing j with
    | empty => simpa using increasing.monotone (Nat.mul_le_mul_left 3 hj)
    | @insert i T hmax ih =>
      have hi := ht (mem_insert_self i T)
      unfold failures at hi
      obtain ⟨⟨hl,_⟩,hp,hu,hr⟩ := (mem_filter.mp hi).imp_left mem_Ioc.mp
      have h₀ : i∉T := fun h => (hmax i h).false
      have h₁ := ih ((subset_insert i T).trans ht) (i-1) (by omega) fun l hh => by
        have := hmax l hh
        omega
      have h₂ : a (3*(i-1))+a m≤a (3*i) := by
        by_contra! h
        have hz := increasing hl
        have he := increasing hu
        have hv := Nat.lt_of_mul_lt_mul_right (show mult 3 i*a i<56*a i by rw [←mult_eq];omega)
        exact hr (allowed (by omega) hp hv
          (bounded_steady (by decide) hm hp hl hu hx (by decide : 1≤3) le_rfl h))
      have h₃ := increasing.monotone (Nat.mul_le_mul_left 3 (hb i (mem_insert_self i T)))
      rw [card_insert_of_notMem h₀,add_mul,one_mul]
      omega
  have hh := estimate _ le_rfl ((4*m-1)/3) (by omega) fun i hi => by
    unfold failures at hi
    have := (mem_filter.mp hi).2.2.1
    omega
  have h := hh.trans_lt ((increasing (show 3*((4*m-1)/3)<4*m by omega)).trans_le hx)
  rw [mult_eq 3 m,←add_mul] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem failure64 (hq : q.Prime) (hv : mult 2 (64*q)=2) (hw : 2< mult 2 (64*q-1)) :
    mult 3 (32*q) + (failures (32*q)).card < 56 ∧ (failures (32*q)).card ≤ 23 := by
  obtain ⟨_,hb,_,_,_⟩ := at64 A211384Bit19.four hq hv hw
  obtain ⟨hu,ht,_,_⟩ := row64 hq hv hw
  have he : a (4*(32*q))=56*a (32*q) := by
    rw [show 4*(32*q)=2*(64*q) by omega,mult_eq 2 (64*q),hv,hb]
    ring
  have := failure_count hu.le he.le
  omega

end A211384Offset19
#print axioms A211384Offset19.allowed
#print axioms A211384Offset19.failure64
