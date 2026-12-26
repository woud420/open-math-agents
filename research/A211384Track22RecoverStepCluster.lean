import A211384Track22RecoverStepAnchor

/-!
# Many products in a short multiplicative interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {F H R : ℕ} {α β : Type}

theorem step_fiber [DecidableEq β] {S : Finset α} {T : Finset β} (f : α → β)
    (hf : ∀ i ∈ S, f i ∈ T) (hb : #T*R < #S) :
    ∃ U : Finset α, U ⊆ S ∧ R < #U ∧ ∀ i ∈ U, ∀ j ∈ U, f i=f j := by
  have he : ∃ y ∈ T, R < #(S.filter fun x => f x=y) := by
    by_contra! hx
    have hh := sum_le_sum hx
    have hu := sum_fiberwise_of_maps_to hf (fun _ => 1)
    simp only [sum_const,smul_eq_mul,Nat.mul_one] at hu
    rw [hu,sum_const,smul_eq_mul] at hh
    omega
  obtain ⟨y,_,hy⟩ := he
  exact ⟨_,filter_subset _ _,hy,fun _ hi _ hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm⟩

def stepBin (F x : ℕ) := (Nat.log 2 x, F*x/2^Nat.log 2 x)

theorem step_bin (hx : 0 < x) (hh : x < 2^H) :
    stepBin F x ∈ range H ×ˢ range (2*F+1) := by
  apply mem_product.mpr
  refine ⟨mem_range.mpr (Nat.log_lt_of_lt_pow hx.ne' hh),mem_range.mpr ?_⟩
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  rw [Nat.pow_succ'] at he
  have hh' := Nat.mul_le_mul_left F he.le
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hh'
  rw [Nat.add_mul,Nat.one_mul]
  have := Nat.two_pow_pos (Nat.log 2 x)
  omega

theorem step_bin_width (hy : 0 < y) (he : stepBin F x=stepBin F y) :
    F*x ≤ F*y + y := by
  unfold stepBin at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨hh,hg⟩ := he
  have hu := Nat.lt_div_mul_add (a:=F*x) (Nat.two_pow_pos (Nat.log 2 x))
  rw [hg,hh] at hu
  exact hu.le.trans (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.pow_log_le_self _ hy.ne'))

theorem step_cluster {S : Finset α} (f : α → ℕ)
    (hf : ∀ i ∈ S, 0 < f i ∧ f i < 2^H) (hb : H*(2*F+1)*R < #S) :
    ∃ U : Finset α, U ⊆ S ∧ R < #U ∧ ∀ i ∈ U, ∀ j ∈ U, F*f i ≤ F*f j+f j := by
  obtain ⟨U,hu,hr,he⟩ := step_fiber (fun i => stepBin F (f i))
    (fun i hi => step_bin (F:=F) (hf i hi).1 (hf i hi).2)
    (by rw [card_product,card_range,card_range];exact hb)
  exact ⟨U,hu,hr,fun i hi j hj => step_bin_width (hf j (hu hj)).1 (he i hi j hj)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_fiber
#print axioms A211384Rounding.LastFall.step_bin
#print axioms A211384Rounding.LastFall.step_bin_width
#print axioms A211384Rounding.LastFall.step_cluster
