import A211384Track22RecoverDelete

/-!
# Geometric separation forces a triangular exponent for the index
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def stages (k : ℕ) := k*(k+1)/2

theorem stages_succ (k : ℕ) : stages (k+1)=stages k+(k+1) := by
  unfold stages
  rw [show (k+1)*(k+1+1)=k*(k+1)+2*(k+1) by ring]
  omega

theorem apart_prod {s : Finset ℕ}
    (hl : ∀ j ∈ s, p < j) (hu : ∀ i ∈ s, ∀ j ∈ s, i < j → p*i ≤ j) :
    p^stages s.card ≤ ∏ i ∈ s, i ∧
    ∀ m : ℕ, (∀ i ∈ s, p*i ≤ m) → p ≤ m → p^(s.card+1) ≤ m := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ht : s.Nonempty
    · let t := s.max' ht
      have he : t∈s := s.max'_mem _
      have hh := Finset.erase_subset t s
      obtain ⟨hg,hd⟩ := ih (s.erase t) (Finset.erase_ssubset he)
        (fun j hj => hl _ (hh hj)) (fun i hi j hj => hu _ (hh hi) _ (hh hj))
      have hv : p^s.card ≤ t := by
        rw [←Finset.card_erase_add_one he]
        apply hd _ _ (hl t he).le
        intro i hi
        obtain ⟨hf,hi⟩ := Finset.mem_erase.mp hi
        exact hu i hi t he (lt_of_le_of_ne (Finset.le_max' s _ hi) hf)
      constructor
      · rw [←mul_prod_erase _ _ he,←card_erase_add_one he,stages_succ,
          Nat.pow_add,Nat.mul_comm t,card_erase_add_one he]
        exact Nat.mul_le_mul hg hv
      intro m hm _
      rw [Nat.pow_succ']
      exact (Nat.mul_le_mul_left p hv).trans (hm t he)
    rw [Finset.not_nonempty_iff_eq_empty.mp ht,card_empty,prod_empty]
    exact ⟨by simp [stages],fun _ _ he => by simpa using he⟩

theorem apart_floor (hc : TieLeast p (p*x)) (hx : 0 < x) (ha : Apart p x) :
    p^(stages (x.primeFactors.erase p).card+1) ≤ p*x := by
  let l := x.primeFactors.erase p
  have hl (s) (hs : s ∈ l) : Factor x s ∧ p < s := by
    obtain ⟨he,ht⟩ := Finset.mem_erase.mp hs
    obtain ⟨hp,hv,_⟩ := Nat.mem_primeFactors.mp ht
    have hg := hc.2 s ⟨prime_iff.mpr hp,hv.trans (Nat.dvd_mul_left ..)⟩
    exact ⟨⟨prime_iff.mpr hp,hv⟩,by omega⟩
  have ht := (apart_prod (s:=l) (p:=p) (fun s hs => (hl s hs).2)
    (fun s hs r hr => ha _ _ (hl r hr).1 (hl s hs).1 (hl s hs).2)).1
  rw [Nat.pow_succ']
  apply Nat.mul_le_mul_left
  exact ht.trans (Nat.le_of_dvd hx (Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.erase_subset p x.primeFactors)) (Nat.prod_primeFactors_dvd x)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.stages_succ
#print axioms A211384Rounding.LastFall.apart_prod
#print axioms A211384Rounding.LastFall.apart_floor
