import A211384Track22RecoverLogAnchor

/-!
# Many distinct denominators after canceling the exponents of a pivot
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {P : Finset ℕ} {v w : ℕ → ℕ} {T : Finset (ℕ → ℕ)}
variable {H E R X Y F : ℕ}

def powerProd (P : Finset ℕ) (H : ℕ) (v : ℕ → ℕ) :=
  ∏ p ∈ P, p^(H*v p)

theorem power_cancel (P : Finset ℕ) (H : ℕ) (v w : ℕ → ℕ) :
    powerProd P H v = powerProd P H (v-w) * powerProd P H (fun p => min (v p) (w p)) := by
  rw [powerProd,powerProd,powerProd,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [←Nat.pow_add,←Nat.mul_add,Pi.sub_apply,Nat.sub_add_min_cancel]

theorem StepPool.powerBound (hp : StepPool P Y b) (hv : supportedExp P E v) (H : ℕ) :
    0 < powerProd P H v ∧ powerProd P H v ∣ stepProd (H*E) P ∧
      powerProd P H v ≤ b^(H*E*#P) ∧ stepSmooth b (powerProd P H v) := by
  have hd : powerProd P H v ∣ stepProd (H*E) P := by
    apply prod_dvd_prod_of_dvd
    exact fun i hi => pow_dvd_pow i (Nat.mul_le_mul_left H (hv.1 i hi))
  have hh := hp.bound (Subset.refl P) (H*E)
  exact ⟨prod_pos fun i hi => Nat.pow_pos (hp.good _ hi).1.pos,hd,
    (Nat.le_of_dvd hh.1 hd).trans hh.2,fun p h ht =>
      hp.smooth (Subset.refl P) (H*E) p h (ht.trans hd)⟩

theorem power_cancel_close (hp : StepPool P Y b)
    (h : F*powerProd P H v ≤ F*powerProd P H w+powerProd P H w) :
    F*powerProd P H (v-w) ≤ F*powerProd P H (w-v)+powerProd P H (w-v) := by
  have ht : 0 < powerProd P H (fun p => min (v p) (w p)) :=
    prod_pos fun i hi => Nat.pow_pos (hp.good _ hi).1.pos
  apply Nat.le_of_mul_le_mul_right _ ht
  rw [power_cancel P H v w,power_cancel P H w v,
    show (fun p => min (w p) (v p))=(fun p => min (v p) (w p)) by funext p;rw [min_comm]] at h
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  exact h

theorem power_diff_large (ht : R^2 < #T) (v : ℕ → ℕ) :
    ∃ S : Finset (ℕ → ℕ), R < #S ∧
      ∀ x ∈ S, ∃ w ∈ T, x=v-w ∨ x=w-v := by
  classical
  let S := (T.image (fun w => v-w)) ∪ (T.image (fun w => w-v))
  refine ⟨S,?_,?_⟩
  · have hs : #T ≤ #(S ×ˢ S) := by
      apply card_le_card_of_injOn (fun w => (v-w,w-v))
      · exact fun w hw => mem_product.mpr
          ⟨mem_union_left _ (mem_image_of_mem _ hw),mem_union_right _ (mem_image_of_mem _ hw)⟩
      intro x _ y _ he
      obtain ⟨ha,hb⟩ := Prod.mk.inj he
      funext p
      have h₁ := congrFun ha p
      have h₂ := congrFun hb p
      simp only [Pi.sub_apply] at h₁ h₂
      omega
    rw [card_product,←Nat.pow_two] at hs
    exact lt_of_not_ge fun h => ht.not_ge (hs.trans (Nat.pow_le_pow_left h _))
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact ⟨w,hw,Or.inl rfl⟩
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  exact ⟨w,hw,Or.inr rfl⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.power_cancel
#print axioms A211384Rounding.LastFall.StepPool.powerBound
#print axioms A211384Rounding.LastFall.power_cancel_close
#print axioms A211384Rounding.LastFall.power_diff_large
