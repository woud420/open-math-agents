import A211384GreedyMixedChain

/-!
# A short surplus forces equality in every ordering and at each subproduct
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem lower_split {n : ℕ} (hu : Bad n) {l : Links} (hs : Linked n l)
    (hd : index l∣n) {r s : Links} (he : l=r++s) :
    base r*a (index s)≤a (index l) := by
  subst l
  induction r with
  | nil => simp [base]
  | cons w r ih =>
    rw [List.cons_append,index_tail] at hd ⊢
    have ht := (dvd_mul_left (index (r++s)) w.1).trans hd
    obtain ⟨he,hl,hb⟩ := hs w (by simp)
    have h₀ := quotient_floor hu (Nat.pos_of_dvd_of_pos ht (by have := hu.1;omega)) he ht hb hl
    rw [base_tail,mul_assoc,mult_eq]
    exact Nat.mul_le_mul (by omega) (ih (fun v hv => hs v (by simp [hv])) ht)

theorem base_pos (l : Links) : 0<base l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons w l ih => rw [base_tail];exact Nat.mul_pos (Nat.succ_pos _) ih

theorem split_index (r s : Links) : index (r++s)=index r*index s := by
  simp only [index,List.map_append,List.prod_append]

theorem tight_subset {n : ℕ} (hu : Bad n) {l : Links} (hs : Linked n l)
    (hd : index l∣n) (h : base l=a (index l)) {r s : Links} (he : l.Perm (r++s)) :
    base s=a (index s) := by
  have hi : index l=index (r++s) := (he.map Prod.fst).prod_eq
  have hb : base l=base r*base s := by
    have he' : base l=base (r++s) := (he.map (fun w : ℕ × ℕ => a w.2+1)).prod_eq
    rw [he',base,List.map_append,List.prod_append];rfl
  have hd' : index (r++s)∣n := hi ▸ hd
  have hs' : Linked n (r++s) := fun w hw => hs w (he.mem_iff.mpr hw)
  have h₀ := lower_split hu hs' hd' (r:=r) (s:=s) rfl
  rw [←hi,←h,hb] at h₀
  have h₁ : index s∣n := (dvd_mul_left (index s) (index r)).trans (by rwa [←split_index])
  exact Nat.le_antisymm (mixed_bound hu (fun w hw => hs' w (by simp [hw])) h₁)
    (Nat.le_of_mul_le_mul_left h₀ (base_pos r))

theorem mixed_unit {n : ℕ} (hu : Bad n) {l : Links} (hs : Linked n l)
    (hd : index l∣n) (h : base l=a (index l)) {w : ℕ × ℕ} (hw : w∈l) :
    w.1=w.2+1 ∧ a w.1=a w.2+1 := by
  obtain ⟨r,s,h'⟩ := List.append_of_mem hw
  have he : l.Perm ((r++s)++[w]) := by
    rw [h',List.append_assoc]
    apply List.Perm.append_left
    simpa only [List.append_nil] using (List.perm_middle (a:=w) (l₁:=s) (l₂:=[])).symm
  have h₀ := tight_subset hu hs hd h he
  simp only [index,base,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h₀
  obtain ⟨_,hl,_⟩ := hs w hw
  have h₁ : w.1=w.2+1 := by
    by_contra! hn
    have := increasing (show w.2<w.2+1 by omega)
    have := increasing (show w.2+1<w.1 by omega)
    omega
  exact ⟨h₁,h₀.symm⟩

#print axioms tight_subset
#print axioms mixed_unit
end A211384Greedy
