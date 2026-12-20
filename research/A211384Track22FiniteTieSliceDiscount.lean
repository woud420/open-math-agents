import A211384Track22FiniteTieSliceOwner

/-!
# Discounting the cost by one factor on every proper divisor chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieDiscount (p x b i : Nat) :=
  residual (tieAt p x i) (b^(i.log2+1))

def tieLayer (p x b d : Nat) :=
  tieJoin (tieDiscount p x b)
    ((List.range (d+1)).filter (fun i=>decide (0< i ∧ i∣d)))

variable {l : List Nat}

def TieLayerCover (p x b : Nat) (l : List Nat) :=
  ∀ i, 0< i → i<x → i∣x → tieDiscount p x b i∣tieJoin (tieLayer p x b) l

structure TieLayers (p x b : Nat) (l : List Nat) : Prop where
  sorted : l.Pairwise (· > ·)
  deleted : ∀ d∈l, Removed p x d
  ready : TieLayerCover p x b l
  least : ∀ m : List Nat, m.Pairwise (· > ·) →
    (∀ d∈m, Removed p x d) → TieLayerCover p x b m → l.length≤m.length

theorem tie_layer_spec (hd : 0<d) :
    tieLayer p x b d∣y ↔ ∀ i, 0< i → i∣d → tieDiscount p x b i∣y := by
  rw [tieLayer,tie_join_dvd]
  constructor
  · intro h i hi hv
    exact h i (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_dvd hd hv)),by simp [hi,hv]⟩)
  intro h i hi
  obtain ⟨hi,he⟩ := of_decide_eq_true (List.mem_filter.mp hi).2
  exact h i hi he

theorem tie_layer_term (hd : 0<d) (hi : 0< i) (hv : i∣d) :
    tieDiscount p x b i∣tieLayer p x b d :=
  (tie_layer_spec hd).mp (Nat.dvd_refl _) i hi hv

theorem tie_layer_dvd (hp : 0<p) (hd : 0<d) :
    tieLayer p x b d∣tieAt p x d := by
  apply (tie_layer_spec hd).mpr
  intro i hi hv
  exact Nat.dvd_trans (residual_dvd ..) (tie_at_mono hp hi hv)

theorem tie_at_pos (hp : 0<p) (hi : 0< i) : 0<tieAt p x i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos hp hi))

theorem tie_layer_pos (hp : 0<p) (hd : 0<d) : 0<tieLayer p x b d :=
  Nat.pos_of_dvd_of_pos (tie_layer_dvd hp hd) (tie_at_pos hp hd)

theorem tie_layers_exists (hp : IsPrime p) (hx : 0<x) (b : Nat) :
    ∃ l, TieLayers p x b l := by
  have hp' := hp.large
  let R := fun i => ∃ l : List Nat, l.length=i ∧ l.Pairwise (· > ·) ∧
    (∀ d∈l, Removed p x d) ∧ TieLayerCover p x b l
  obtain ⟨l,ho,hl⟩ := span_removals (p:=p) hx
  have he : ∃ i, R i := by
    refine ⟨_,l,rfl,ho,fun _ hd=>(hl _).mp hd,?_⟩
    intro i hi he hd
    obtain ⟨r,d,hr,he,hd⟩ := prime_deletion he hd
    by_cases hv : r=p
    · subst r
      apply Nat.dvd_trans (residual_dvd ..)
      apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hi))).mpr
      exact Nat.dvd_trans (divides (by rw [he];exact Nat.mul_dvd_mul_left _ hd))
        (Nat.dvd_mul_left ..)
    exact Nat.dvd_trans (tie_layer_term (Nat.pos_of_mul_pos_left (by omega : 0<r*d)) hi hd)
      ((tie_join_dvd _).mp (Nat.dvd_refl _) d ((hl d).mpr ⟨r,hr,hv,he⟩))
  obtain ⟨_,⟨m,rfl,h₁,h₂,h₃⟩,h₄⟩ := least_of_exists he
  exact ⟨m,h₁,h₂,h₃,fun w hw hv hc=>Nat.le_of_not_lt (fun hh=>
    h₄ _ hh ⟨w,rfl,hw,hv,hc⟩)⟩

end A211384Rounding
#print axioms A211384Rounding.tie_layer_spec
#print axioms A211384Rounding.tie_layer_term
#print axioms A211384Rounding.tie_layer_dvd
#print axioms A211384Rounding.tie_at_pos
#print axioms A211384Rounding.tie_layer_pos
#print axioms A211384Rounding.tie_layers_exists
