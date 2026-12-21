import A211384Track22FiniteGreedyOriginWideLoadScale

/-!
# Uniform cost of a single forbidden endpoint across all deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem Prior.origin_load_many (h : Prior n) (hp : IsPrime p) (hz : 1<z) (hn : z≤n)
    (hu : 0<u) (hd : u∣p*p*z) (hr : ∀ r∈K,1<r ∧ r∣z ∧ 2*p+1≤r*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hh : ∀ r∈K,u∣p*p*z/r) (hm : 2*(m+1)<K.card) :
    residual (a u) (a z)^m≤a (z-1)^2 := by
  obtain ⟨d,hd'⟩ := Finset.card_pos.mp (by omega : 0<K.card)
  have h₁ := origin_load_erase (by omega : 0<z) (fun r h=>⟨(hr _ h).1,(hr _ h).2.1⟩) he hd'
  have h₂ {r : Nat} (hr : r∈K.erase d) : r∈K := Finset.mem_of_mem_erase hr
  have h₃ := fun (r : Nat) (hr : r∈K.erase d) (s : Nat) (hs : s∈K.erase d)=>
    he _ (h₂ hr) _ (h₂ hs)
  have h₄ := origin_load_prod h₃ (fun _ h=>(hr _ (h₂ h)).2.1)
  have h₅ := origin_load_meet hu hd (fun _ h=>Nat.dvd_mul_left_of_dvd (hr _ (h₂ h)).2.1 _)
    h₃ (fun _ h=>hh _ (h₂ h))
  rw [Nat.mul_div_assoc _ h₄] at h₅
  exact h.origin_load_twin hp h₁ hz hn (origin_load_scale (fun _ h=>(hr _ (h₂ h)).2.2)
    (by rw [Finset.card_erase_of_mem hd'];omega) h₄) h₅ hu (Nat.div_dvd_of_dvd h₄)

theorem Prior.origin_load_cost (h : Prior n) (hp : IsPrime p) (hz : 1<z) (hn : z≤n)
    (hu : 0<u) (hl : u<z) (hd : u∣p*p*z) (hr : ∀ r∈K,1<r ∧ r∣z ∧ 2*p+1≤r*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hh : ∀ r∈K,u∣p*p*z/r) :
    residual (a u) (a z)^K.card≤a (z-1)^12 := by
  have h₁ := positive (by omega : 0<z-1)
  by_cases hm : K.card≤4
  · have h₂ := le_trans (Nat.le_of_dvd (positive hu) (residual_dvd _ (a z)))
      (term_mono (show u≤z-1 by omega))
    exact le_trans (Nat.pow_le_pow_left h₂ _) (Nat.pow_le_pow_right h₁ (by omega))
  let m := (K.card-3)/2
  have h₂ := h.origin_load_many hp hz hn hu hd hr he hh
    (show 2*(m+1)<K.card by unfold m;omega)
  have h₃ := Nat.pow_le_pow_left h₂ 6
  rw [←Nat.pow_mul,←Nat.pow_mul] at h₃
  exact le_trans (Nat.pow_le_pow_right (Nat.pos_of_dvd_of_pos (residual_dvd _ (a z))
    (positive hu)) (by unfold m;omega)) h₃

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_load_many
#print axioms A211384Rounding.Prior.origin_load_cost
