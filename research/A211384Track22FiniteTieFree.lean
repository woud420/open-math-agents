import A211384Track22FiniteTieTrim

/-!
# Paying the shared divisor just once
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}


def TieFreeCover (p x b c : Nat) (l : List Nat) :=
  ∀ i, 0< i → i<x → i∣x → tieDiscount p x b i∣Nat.lcm c (tieJoin (tieLayer p x b) l)

structure TieFree (p x b c : Nat) (l : List Nat) : Prop where
  sorted : l.Pairwise (· > ·)
  deleted : ∀ d∈l, Removed p x d
  ready : TieFreeCover p x b c l
  least : ∀ m : List Nat, m.Pairwise (· > ·) →
    (∀ d∈m, Removed p x d) → TieFreeCover p x b c m → l.length≤m.length

theorem tie_free_exists (hp : IsPrime p) (hx : 0<x) (b c : Nat) :
    ∃ l, TieFree p x b c l := by
  let R := fun i => ∃ l : List Nat, l.length=i ∧ l.Pairwise (· > ·) ∧
    (∀ d∈l, Removed p x d) ∧ TieFreeCover p x b c l
  obtain ⟨l,hl⟩ := tie_layers_exists hp hx b
  have he : ∃ i, R i :=
    ⟨_,l,rfl,hl.sorted,hl.deleted,fun i hi he hd=>
      Nat.dvd_trans (hl.ready i hi he hd) (Nat.dvd_lcm_right ..)⟩
  obtain ⟨_,⟨m,rfl,h₁,h₂,h₃⟩,h₄⟩ := least_of_exists he
  exact ⟨m,h₁,h₂,h₃,fun w hw hv hc=>Nat.le_of_not_lt (fun hh=>
    h₄ _ hh ⟨w,rfl,hw,hv,hc⟩)⟩



theorem TieFree.first (h : TieFree p x b c l) (hp : 0<p) (hx : 0<x) (hd : d∈l) :
    ∃ i, 0< i ∧ i∣d ∧ (∀ j∈l, j≠d → ¬i∣j) ∧
      ¬tieAt p x i∣b^(i.log2+1)*Nat.lcm c (tieExcept (tieLayer p x b) l d) ∧
      ∀ j, 0<j → j< i → j∣i → tieAt p x j∣b^i.log2*Nat.lcm c (tieExcept (tieLayer p x b) l d) := by
  let m := l.filter (· != d)
  have hh : ¬TieFreeCover p x b c m := fun he=>
    Nat.not_lt_of_le (h.least _ (h.sorted.filter _)
      (fun _ hi=>h.deleted _ (List.mem_filter.mp hi).1) he) (tie_filter_short hd)
  have hv : ¬tieLayer p x b d∣Nat.lcm c (tieJoin (tieLayer p x b) m) := by
    intro hv
    apply hh
    intro i hi he hd
    apply Nat.dvd_trans (h.ready i hi he hd)
    apply Nat.lcm_dvd (Nat.dvd_lcm_left ..)
    apply (tie_join_dvd _).mpr
    intro j hj
    by_cases he : j=d
    · rwa [he]
    refine Nat.dvd_trans ?_ (Nat.dvd_lcm_right ..)
    exact (tie_join_dvd _).mp (Nat.dvd_refl _) j (List.mem_filter.mpr ⟨hj,by simp [he]⟩)
  rw [tie_layer_spec (Nat.pos_of_dvd_of_pos (h.deleted d hd).dvd hx)] at hv
  push Not at hv
  obtain ⟨i,⟨hi,he,hn⟩,hs⟩ := least_of_exists hv
  have h₁ : ∀ j∈l, j≠d → ¬i∣j := by
    intro j hj he' ht
    apply hn
    apply Nat.dvd_trans (tie_layer_term (Nat.pos_of_dvd_of_pos (h.deleted j hj).dvd hx) hi ht)
    refine Nat.dvd_trans ?_ (Nat.dvd_lcm_right ..)
    exact (tie_join_dvd _).mp (Nat.dvd_refl _) j (List.mem_filter.mpr ⟨hj,by simp [he']⟩)
  refine ⟨i,hi,he,h₁,?_,?_⟩
  · intro ht
    rw [Nat.mul_comm] at ht
    exact hn ((residual_spec (tie_at_pos hp hi)).mpr ht)
  intro j hj hl hd
  have hg : tieDiscount p x b j∣Nat.lcm c (tieExcept (tieLayer p x b) l d) :=
    Classical.byContradiction (fun hg=>hs j hl ⟨hj,Nat.dvd_trans hd he,hg⟩)
  have ht := (residual_spec (tie_at_pos hp hj)).mp hg
  rw [Nat.mul_comm]
  exact Nat.dvd_trans ht (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow b (tie_log_drop hj hl hd)))

end A211384Rounding
#print axioms A211384Rounding.tie_free_exists
#print axioms A211384Rounding.TieFree.first
