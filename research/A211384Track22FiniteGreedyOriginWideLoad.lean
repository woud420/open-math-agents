import A211384Track22FiniteGreedyOriginWideRowsDescent

/-!
# Bounds on a common index appearing in many different deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K T : Finset Nat}

theorem origin_load_prod (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hd : ∀ r∈K,r∣n) :
    (∏ r∈K,r)∣n := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert r K hr ih =>
    rw [Finset.prod_insert hr]
    have h₁ := Finset.mem_insert_self r K
    have h₂ {s} (hs : s∈K) : s∈insert r K := Finset.mem_insert_of_mem hs
    have hh := Nat.Coprime.prod_right (t:=K) (s:=fun s=>s)
      (fun s hs=>he r h₁ s (h₂ hs) (by rintro rfl;contradiction))
    exact hh.mul_dvd_of_dvd_of_dvd (hd _ h₁) (ih
      (fun _ hs _ ht hh=>he _ (h₂ hs) _ (h₂ ht) hh) (fun _ hs=>hd _ (h₂ hs)))

theorem origin_load_meet (_hu : 0<u) (hd : u∣n) (hr : ∀ r∈K,r∣n)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hh : ∀ r∈K,u∣n/r) :
    u∣n/(∏ r∈K,r) := by
  have ht : ∀ r∈K,r∣n/u := by
    intro r h
    rw [Nat.dvd_div_iff_mul_dvd hd,Nat.mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd (hr _ h)).mp (hh _ h)
  rw [Nat.dvd_div_iff_mul_dvd (origin_load_prod he hr),Nat.mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd hd).mp (origin_load_prod he ht)

theorem origin_load_erase (hz : 0<z) (hr : ∀ r∈K,1<r ∧ r∣z)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s) (hd : d∈K) :
    1<z/(∏ r∈K.erase d,r) := by
  have h₁ := origin_load_prod he (fun _ h=>(hr _ h).2)
  rw [←Finset.prod_erase_mul _ _ hd] at h₁
  have h₂ := Nat.pos_of_mul_pos_right (Nat.pos_of_dvd_of_pos h₁ hz)
  exact lt_of_lt_of_le (hr _ hd).1 ((Nat.le_div_iff_mul_le h₂).mpr (by
    rw [Nat.mul_comm];exact Nat.le_of_dvd hz h₁))

end A211384Rounding
#print axioms A211384Rounding.origin_load_prod
#print axioms A211384Rounding.origin_load_meet
#print axioms A211384Rounding.origin_load_erase
