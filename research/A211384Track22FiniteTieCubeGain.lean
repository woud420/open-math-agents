import A211384Track22FiniteTieCubeOdd

/-!
# Bounding the whole modulus by the product of reduced increments
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def tieGain (p d : Nat) (l : List Nat) := (l.map (tieIncrement p d)).prod

theorem tie_gain_cover (hp : IsPrime p) (hd : 0<d) (ha : a x∣d)
    (hl : ∀ i∈l, 0< i ∧ i<x ∧ i∣x) (ho : l.Pairwise (· > ·))
    (he : ∀ i∈l, ∀ j, 0<j → j< i → j∣i → j∈l ∨ a (p*j)∣d) :
    0<tieGain p d l*d ∧ d∣tieGain p d l*d ∧ ∀ i∈l, a (p*i)∣tieGain p d l*d := by
  have hp' := hp.large
  induction l with
  | nil => simp [tieGain,hd]
  | cons i l ih =>
    obtain ⟨⟨hi,_,hv⟩,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ho,ho'⟩ := List.pairwise_cons.mp ho
    obtain ⟨he,he'⟩ := List.forall_mem_cons.mp he
    obtain ⟨hc,h₁,h₂⟩ := ih hl ho' (by
      intro u hu j hj hju hv
      have := ho _ hu
      exact (he' u hu j hj hju hv).imp_left
        (fun ht=>(List.mem_cons.mp ht).resolve_left (by omega)))
    rw [show tieGain p d (i::l)=tieIncrement p d i*tieGain p d l from rfl,Nat.mul_assoc]
    refine ⟨Nat.mul_pos (tie_increment_pos (by omega) hi) hc,
      Nat.dvd_trans h₁ (Nat.dvd_mul_left ..),List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · apply tie_increment_paid hp hi h₁ (Nat.dvd_trans (divides hv) (Nat.dvd_trans ha h₁))
      intro j hj hl hv
      exact (he _ hj hl hv).elim (fun h=>h₂ j ((List.mem_cons.mp h).resolve_left (by omega)))
        (fun h=>Nat.dvd_trans h h₁)
    exact fun j hj=>Nat.dvd_trans (h₂ j hj) (Nat.dvd_mul_left ..)

theorem tie_gain_supply (hp : IsPrime p) (hx : 0<x) (hd : 0<d) (ha : a x∣d) :
    modulus (p*x)≤tieGain p d (tieSupply p x d)*d := by
  have he : ∀ j, 0<j → j<x → j∣x → j∈tieSupply p x d ∨ a (p*j)∣d := by
    intro j hj hh hv
    by_cases h : a (p*j)∣d
    · exact .inr h
    exact .inl (tie_supply_iff.mpr ⟨hj,hh,hv,h⟩)
  obtain ⟨hc,h₁,h₂⟩ := tie_gain_cover hp hd ha (l:=tieSupply p x d)
    (fun _ hi=>by obtain ⟨hi,hj,hv,_⟩ := tie_supply_iff.mp hi;exact ⟨hi,hj,hv⟩)
    (tie_supply_order ..) (by
      intro i hi j hj hji hjd
      obtain ⟨_,ht,hv,_⟩ := tie_supply_iff.mp hi
      exact he _ hj (Nat.lt_trans hji ht) (Nat.dvd_trans hjd hv))
  apply Nat.le_of_dvd hc
  apply tie_fund_mod hp hx (Nat.dvd_trans ha h₁)
  intro j hj hh hv
  exact (he j hj hh hv).elim (h₂ j) (fun ht=>Nat.dvd_trans ht h₁)

end A211384Rounding
#print axioms A211384Rounding.tie_gain_cover
#print axioms A211384Rounding.tie_gain_supply
