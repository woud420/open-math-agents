import A211384Track22FiniteTieSupplyExtra

/-!
# Price all uncovered rows by a bound for just their new contributions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_increment_bound (hp : IsPrime p) (hx : 0<x) (hd : 0<d) (ha : a x∣d)
    (_hb : 0<b)
    (hh : ∀ i∈tieSupply p x d, tieIncrement p d i≤b) :
    modulus (p*x)≤b^(tieSupply p x d).length*d := by
  have hp' := hp.large
  have hh' : ∀ j, 0<j → j<x → j∣x → j∈tieSupply p x d ∨ a (p*j)∣d := by
    intro j hj hl hv
    by_cases h : a (p*j)∣d
    · exact .inr h
    exact .inl (tie_supply_iff.mpr ⟨hj,hl,hv,h⟩)
  have aux (l : List Nat) (hl : ∀ i∈l, 0< i ∧ i∣x ∧ tieIncrement p d i≤b)
      (ho : l.Pairwise (· > ·))
      (he : ∀ i∈l, ∀ j, 0<j → j< i → j∣i → j∈l ∨ a (p*j)∣d) :
      ∃ c, 0<c ∧ d∣c ∧ (∀ i∈l, a (p*i)∣c) ∧ c≤b^l.length*d := by
    induction l with
    | nil => exact ⟨d,hd,Nat.dvd_refl _,by simp,by simp⟩
    | cons i l ih =>
      obtain ⟨⟨hi,hv,ht⟩,hl⟩ := List.forall_mem_cons.mp hl
      obtain ⟨ho,ho'⟩ := List.pairwise_cons.mp ho
      obtain ⟨he,he'⟩ := List.forall_mem_cons.mp he
      obtain ⟨c,hc,h₁,h₂,h₃⟩ := ih hl ho' (by
        intro u hu j hj hju hv
        have := ho _ hu
        exact (he' u hu j hj hju hv).imp_left
          (fun ht=>(List.mem_cons.mp ht).resolve_left (by omega)))
      refine ⟨tieIncrement p d i*c,Nat.mul_pos (tie_increment_pos (by omega) hi) hc,
        Nat.dvd_trans h₁ (Nat.dvd_mul_left ..),List.forall_mem_cons.mpr ⟨?_,?_⟩,?_⟩
      · apply tie_increment_paid hp hi h₁ (Nat.dvd_trans (divides hv) (Nat.dvd_trans ha h₁))
        intro j hj hl hv
        exact (he _ hj hl hv).elim (fun h=>h₂ j ((List.mem_cons.mp h).resolve_left (by omega)))
          (fun h=>Nat.dvd_trans h h₁)
      · exact fun j hj=>Nat.dvd_trans (h₂ j hj) (Nat.dvd_mul_left ..)
      rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
      exact Nat.mul_le_mul ht h₃
  obtain ⟨c,hc,h₁,h₂,h₃⟩ := aux (tieSupply p x d) (fun _ hi=>
    ⟨(tie_supply_iff.mp hi).1,(tie_supply_iff.mp hi).2.2.1,hh _ hi⟩)
    (tie_supply_order ..) (fun i hi j hj ht hv=>hh' _ hj
      (Nat.lt_trans ht (tie_supply_iff.mp hi).2.1)
      (Nat.dvd_trans hv (tie_supply_iff.mp hi).2.2.1))
  exact Nat.le_trans (Nat.le_of_dvd hc (tie_fund_mod hp hx (Nat.dvd_trans ha h₁)
    (fun j hj hl hv=>(hh' j hj hl hv).elim (h₂ _) (fun ht=>Nat.dvd_trans ht h₁)))) h₃

end A211384Rounding
#print axioms A211384Rounding.tie_increment_bound
