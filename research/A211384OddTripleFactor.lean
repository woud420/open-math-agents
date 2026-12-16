import A211384OddTripleThird

/-!
# Comparing one scale at the prime factors of any odd integer
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

variable {j i : ℕ}

variable {P : ℕ}

open Finset

structure OddPlan (s y k : ℕ) (S : Finset Entry) : Prop where
  len : S.card ≤ Nat.log 3 y
  sound : ∀ u ∈ S, u.s=s ∧ u.t.Prime ∧ ¬2∣u.t ∧ k≤u.w ∧ u.s*u.t*u.w≤ s*y*k
  bound : ∀ B d, 1≤B → 0<d → (∀ u∈S, ¬u.dip B d) →
    w d (s*k)+w d (y*k) ≤ w d (s*y*k)+w d k+Nat.log 3 y*tax B

theorem odd_plan (hs : s.Prime) (ho : ¬2∣y) (hk : 0<k) :
    ∃ S, OddPlan s y k S := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases hy : y=1
    · subst y
      exact ⟨∅,by constructor <;> simp⟩
    obtain ⟨t,ht,u,hu⟩ := Nat.exists_prime_and_dvd hy
    have hy' : 0<y := by omega
    have hu' := Nat.pos_of_mul_pos_left (show 0<t*u by omega)
    have hu₀ : u<y := by rw [hu];simpa using Nat.mul_lt_mul_of_pos_right ht.one_lt hu'
    have hu₁ : u∣y := hu ▸ dvd_mul_left ..
    obtain ⟨S,H⟩ := ih u hu₀ (fun hh => ho (hh.trans hu₁))
    have hx' : s*t*(u*k)=s*y*k := by rw [hu];ring
    have ht₀ : ¬2∣t := fun hh => ho (hh.trans (hu ▸ dvd_mul_right ..))
    have h₂ := log_step (by have := ht.two_le;omega : 3≤t) hu'
    rw [←hu] at h₂
    let e := Entry.mk s t (u*k)
    refine ⟨insert e S,?_,?_,?_⟩
    · exact (card_insert_le ..).trans ((Nat.add_le_add_right H.len 1).trans h₂)
    · intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact ⟨rfl,ht,ht₀,Nat.le_mul_of_pos_left _ hu',hx'.le⟩
      obtain ⟨h₁,h₃,h₄,h₅,h₆⟩ := H.sound _ hb
      exact ⟨h₁,h₃,h₄,h₅,
        h₆.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu₀.le))⟩
    intro B d hB hd he
    have hi := H.bound B d hB hd (fun b hb => he b (mem_insert_of_mem hb))
    have hj := le_of_not_gt (he e (mem_insert_self ..))
    have h₁ : w d (s*(u*k))+w d (t*(u*k)) ≤ w d (s*t*(u*k))+w d (u*k)+tax B := by
      unfold w
      rw [mul_assoc s (u*k),mul_assoc t (u*k),mul_assoc (s*t),mul_assoc s]
      exact bound_log hs.pos ht.pos (Nat.mul_pos (Nat.mul_pos hu' hk) hd) hB hj
    have h₃ := mul_le_mul_of_nonneg_right
      (show (Nat.log 3 u : ℝ)+1≤Nat.log 3 y by exact_mod_cast h₂)
      (show 0≤tax B by exact Real.log_nonneg (by exact_mod_cast hB))
    rw [hx',←mul_assoc t,←hu,←mul_assoc s] at h₁
    linarith only [hi,h₁,h₃]


end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.odd_plan
