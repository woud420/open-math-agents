import A211384Track22RecoverScaleOrder

/-!
# Bounding all interruptions in a long sequence of scale changes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset Real
variable {D E F N : ℕ} {μ : ℝ}

structure ScaleBudget (D N w r : ℕ) : Prop where
  pos : 0 < D
  cost : 0 < r
  smooth : ∀ t, t.Prime → t ∣ D → t ≤ 3
  width : 18*D*N ≤ w
  control : ScaleCap 3 r w

theorem ScaleBudget.fee (h : ScaleBudget D N w r) (he : 0 < E) (hu : E ≤ 3)
    (hl : 1 ≤ μ) :
    #(interruptions μ D N E w) ≤ 3*markExp w r := by
  exact (interruptions_card hl).trans ((change_count h.control h.cost
    (fun _ _ hd => (Nat.le_of_dvd he hd).trans hu) he).trans
      (Nat.mul_le_mul_right _ ((Nat.card_divisors_le_self E).trans hu)))

theorem ScaleBudget.initial (h : ScaleBudget D N w r) :
    #(changeSet D w) ≤ D*markExp w r :=
  (change_count h.control h.cost h.smooth h.pos).trans
    (Nat.mul_le_mul_right _ (Nat.card_divisors_le_self D))

theorem ScaleBudget.travel (h : ScaleBudget D N w r)
    (he : 2 ≤ E) (hf : 2 ≤ F) (he' : E ≤ 3) (hf' : F ≤ 3) (hh : E*F=6)
    (hl : 1 ≤ μ) (hu : μ ≤ 6) (ht : log μ = i*log E-j*log F)
    (hx : i+j=l) :
    ∃ S : Finset ℕ, #S ≤ (D+3*l)*markExp w r ∧
      ∀ p, 3 ≤ p → p ≤ N → p ∉ S → scaleStable μ D l p := by
  induction l generalizing i j μ with
  | zero =>
    rw [show i=0 by omega,show j=0 by omega,Nat.cast_zero,zero_mul,zero_mul,sub_zero] at ht
    have hs : μ=1 := by rw [←exp_log (show 0 < μ by linarith),ht,exp_zero]
    rw [hs]
    refine ⟨changeSet D w,by simpa using h.initial,?_⟩
    intro p hp hn hg
    have hw := h.width
    have hv := Nat.mul_le_mul_left D hn
    rw [Nat.mul_assoc] at hw
    exact scale_start hp (by omega) hg h.pos
  | succ l ih =>
    rcases scale_prev he hf hh hl hu ht (by omega) with
      ⟨ν,ha,hb,hc,hi,hv⟩ | ⟨ha,hb,hj,hv⟩
    · obtain ⟨S,hs,hs'⟩ := ih ha hb hv (by omega)
      have hm := h.fee (by omega : 0 < E) he' ha
      refine ⟨S ∪ interruptions ν D N E w,?_,?_⟩
      · exact (card_union_le ..).trans ((Nat.add_le_add hs hm).trans_eq (by ring))
      intro p hp hn hg
      have hh' := not_or.mp (mt mem_union.mpr hg)
      rw [hc]
      exact (hs' p hp hn hh'.1).up ha hb hp hn h.pos (by omega) he' h.width hh'.2
    obtain ⟨S,hs,hs'⟩ := ih ha hb hv (by omega)
    have hm := h.fee (by omega : 0 < F) hf' hl
    refine ⟨S ∪ interruptions μ D N F w,?_,?_⟩
    · exact (card_union_le ..).trans ((Nat.add_le_add hs hm).trans_eq (by ring))
    intro p hp hn hg
    have hh' := not_or.mp (mt mem_union.mpr hg)
    exact (hs' p hp hn hh'.1).down hl hu hp hn h.pos (by omega) hf' h.width hh'.2

theorem ScaleWord.travel (ht : ScaleWord k μ) (h : ScaleBudget D N w r) :
    ∃ l ≤ scaleLength k, ∃ S : Finset ℕ, #S ≤ (D+3*l)*markExp w r ∧
      ∀ p, 3 ≤ p → p ≤ N → p ∉ S → scaleStable μ D l p := by
  obtain ⟨E,F,i,j,he,hb,hc⟩ := ht.word
  refine ⟨_,hb,h.travel (by omega : 2 ≤ E) (by omega : 2 ≤ F)
    (by omega) (by omega) ?_ ht.lower ht.upper hc rfl⟩
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.ScaleBudget.fee
#print axioms A211384Rounding.LastFall.ScaleBudget.initial
#print axioms A211384Rounding.LastFall.ScaleBudget.travel
#print axioms A211384Rounding.LastFall.ScaleWord.travel
