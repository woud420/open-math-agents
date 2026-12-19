import A211384Track22OffsetLSize

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

variable {M p : ℕ} {P S T : SetP}

def J (S : SetP) (p : ℕ) (x : ℝ) :=
  if p ∈ S then (1 - p*x)/(p-1 : ℝ) else 1

def D (S : SetP) (n : ℕ) := ∏ p ∈ S, J S p (bit p n)

theorem D_on (h : S ⊆ P) (n : ℕ) : D S n = ∏ p ∈ P, J S p (bit p n) := by
  exact prod_subset h (fun p _ hp => by simp [J,hp])

theorem avg_pair (hp : p.Prime) (S T : SetP) :
    avg p (fun x => J S p x * J T p x) =
    if p ∈ S then (if p ∈ T then ((p:ℝ)-1)⁻¹ else 0)
    else if p ∈ T then 0 else 1 := by
  have h₀ : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
  have h₁ : 0<(p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  unfold avg J
  split_ifs <;> field_simp <;> ring

theorem err_pair (hp : p.Prime) (S T : SetP) :
    costA p (fun x => J S p x * J T p x) ≤
    (if p ∈ S then ((p:ℝ)+1)/(p-1) else 1) *
    (if p ∈ T then ((p:ℝ)+1)/(p-1) else 1) := by
  have h₁ : 0<(p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have h₂ : 1≤(p:ℝ)-1 := by linarith [show (2:ℝ)≤p by exact_mod_cast hp.two_le]
  have hx : (1 : ℝ) / (p-1) ≤ 1 := (div_le_one h₁).mpr h₂
  have hy : 0 ≤ (1 : ℝ) / (p-1) := by positivity
  have hh : (1-(p:ℝ))/(p-1) = -1 := by field_simp; ring
  have ha := mul_self_le_mul_self hy hx
  rw [one_mul] at ha
  have hb : ((p:ℝ)+1)/(p-1) = 1+2*(1/(p-1)) := by field_simp; ring
  simp only [costA,J,mul_zero,sub_zero,mul_one,hh,hb]
  split_ifs <;> simp only [one_mul,mul_one,neg_mul_neg,abs_one,abs_zero,sub_self,add_zero,
      abs_of_nonneg hy,abs_of_nonneg (mul_nonneg hy hy),abs_of_nonneg (sub_nonneg.mpr ha),
      abs_of_nonpos (show -1-(1:ℝ)/(p-1) ≤ 0 by linarith)] <;> nlinarith

theorem Good.avg_prod (h : Good M P) (hS : S ⊆ P) (hT : T ⊆ P) :
    (∏ p ∈ P, avg p (fun x => J S p x * J T p x)) =
      if S=T then mass S else 0 := by
  by_cases he : S=T
  · subst T
    rw [if_pos rfl]
    calc
      _ = ∏ p ∈ P, if p ∈ S then ((p:ℝ)-1)⁻¹ else 1 := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [avg_pair (h p hp).1]
        split <;> simp_all only
      _ = mass S := by
        rw [←Finset.prod_filter, Finset.filter_mem_eq_inter, inter_eq_right.mpr hS]
        rfl
  rw [if_neg he]
  have hu : ∃ p, (p∈S ∧ p∉T) ∨ (p∉S ∧ p∈T) := by
    by_contra hh
    apply he
    ext p
    push Not at hh
    specialize hh p
    by_cases hp : p∈S <;> by_cases ht : p∈T <;> simp_all
  obtain ⟨p,hp⟩ := hu
  have hi : p∈P := hp.elim (fun hs => hS hs.1) (fun ht => hT ht.2)
  apply Finset.prod_eq_zero hi
  rw [avg_pair (h p hi).1]
  rcases hp with ⟨hh,hh'⟩|⟨hh,hh'⟩ <;> simp [hh,hh']


end
end OffsetSieve
