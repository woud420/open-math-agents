import A211384Track22RecoverScaleChoose

/-!
# Lower and upper counts for one and two prescribed strips
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {A B C J : ℕ}

def stripIndicator (A b J u x : ℕ) := if strip A b J u x then 1 else 0

theorem strip_period_sum (hb : 0 < b) (hc : b.Coprime A) (J u m : ℕ) :
    ∑ x ∈ range (m*b), stripIndicator A b J u x = m*(b/J) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.succ_mul]
    apply congrArg (m*(b/J) + ·)
    let f := fun i => if i < b/J then 1 else 0
    have hh := step_perm (A:=u+A*(m*b)) hb hc f
    unfold stripIndicator strip
    simp only [Nat.mul_add A,Nat.add_assoc] at hh ⊢
    refine hh.trans ?_
    unfold f
    rw [←card_filter]
    have ht : (range b).filter (fun i => i < b/J) = range (b/J) := by
      ext i
      simp only [mem_filter,mem_range]
      exact and_iff_right_of_imp (fun h => h.trans_le (Nat.div_le_self ..))
    rw [ht,card_range]

theorem strip_count (hb : 0 < b) (hc : b.Coprime A) (J u B : ℕ) :
    B/b*(b/J) ≤ ∑ x ∈ range B, stripIndicator A b J u x := by
  rw [←strip_period_sum hb hc]
  exact sum_le_sum_of_subset (range_mono (Nat.div_mul_le_self _ _))

theorem strip_inject (hc : b.Coprime A)
    (hh : (u+A*x)%b = (u+A*y)%b) : x ≡ y [MOD b] :=
  Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl u) (show u+A*x ≡ u+A*y [MOD b] from hh))

theorem strip_count_two (hc : b.Coprime A)
    (he : d.Coprime C) (hg : b.Coprime d) (J u v B : ℕ) :
    (∑ x ∈ range B, stripIndicator A b J u x * stripIndicator C d J v x) ≤
      (B/(b*d)+1)*(b/J*(d/J)) := by
  let f := fun x => (x/(b*d),(u+A*x)%b,(v+C*x)%d)
  let S := (range B).filter fun x => strip A b J u x ∧ strip C d J v x
  have h : (∑ x ∈ range B, stripIndicator A b J u x * stripIndicator C d J v x) = #S := by
    unfold S
    rw [card_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold stripIndicator
    by_cases hh : strip A b J u i <;> simp [hh]
  rw [h]
  let T := range (B/(b*d)+1) ×ˢ (range (b/J) ×ˢ range (d/J))
  refine le_trans (show #S ≤ #T from ?_) (by simp [T])
  apply card_le_card_of_injOn f
  · intro i hi
    obtain ⟨hh,hx,hy⟩ := mem_filter.mp hi
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp hh).le)),
      mem_product.mpr ⟨mem_range.mpr hx,mem_range.mpr hy⟩⟩
  intro i _ j _ hh
  change (i/(b*d),(u+A*i)%b,(v+C*i)%d) = (j/(b*d),(u+A*j)%b,(v+C*j)%d) at hh
  simp only [Prod.mk.injEq] at hh
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul hg).mp
    ⟨strip_inject hc hh.2.1,strip_inject he hh.2.2⟩
  rw [←Nat.mod_add_div i (b*d),←Nat.mod_add_div j (b*d),hh.1,show i%(b*d)=j%(b*d) from hm]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.strip_period_sum
#print axioms A211384Rounding.LastFall.strip_count
#print axioms A211384Rounding.LastFall.strip_inject
#print axioms A211384Rounding.LastFall.strip_count_two
