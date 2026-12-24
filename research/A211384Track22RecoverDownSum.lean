import A211384Track22RecoverDownCap

/-!
# Charging only the selected decreases after rescaling every other fall
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem down_unpaid {S : Finset ℕ} (hx : x ≤ i) (hs : i+1 ∉ S)
    (hb : Q p i ≤ 2*Q p (i+1)) : downLevel S p x i ≤ downLevel S p x (i+1) := by
  unfold downLevel
  rw [down_scale_step hx]
  split
  · rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hb
  rename_i he
  exact Nat.mul_le_mul_left _ (by by_contra! hh;exact he ⟨hh,hs⟩)

theorem down_cost {S : Finset ℕ} (hx : x ≤ y)
    (hb : ∀ i ∈ downSet p x y \ S, Q p (i-1) ≤ 2*Q p i) :
    Q p x ≤ min (Q p x) (downLevel S p x y) + ∑ i ∈ Ioc x y ∩ S, downFee S p x i := by
  induction y,hx using Nat.le_induction with
  | base => simp [downLevel,downScale,downSet]
  | succ y hy ih =>
    have hh := ih (fun i hi => hb i (by
      rw [mem_sdiff,downSet_mem] at hi ⊢
      exact ⟨⟨hi.1.1,by omega,hi.1.2.2⟩,hi.2⟩))
    by_cases hs : y+1 ∈ S
    · have he : Ioc x (y+1) ∩ S = insert (y+1) (Ioc x y ∩ S) := by
        ext j
        simp only [mem_inter,mem_insert,mem_Ioc]
        by_cases hj : j=y+1
        · subst j;simp [hs,hy]
        simp only [hj,false_or]
        exact and_congr_left (fun _ => by omega)
      rw [he,sum_insert (by simp),downFee,Nat.add_sub_cancel]
      omega
    have he : Ioc x (y+1) ∩ S = Ioc x y ∩ S := by
      ext j
      simp only [mem_inter,mem_Ioc]
      exact and_congr_left (fun hj => by have : j ≠ y+1 := fun e => hs (e ▸ hj);omega)
    have hv := down_unpaid hy hs (p:=p) (by
      by_contra! hi
      have hv := hb (y+1) (by rw [mem_sdiff,downSet_mem,Nat.add_sub_cancel];exact ⟨⟨by omega,le_rfl,by omega⟩,hs⟩)
      rw [Nat.add_sub_cancel] at hv
      omega)
    rw [he]
    omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.down_unpaid
#print axioms A211384Rounding.LastFall.down_cost
