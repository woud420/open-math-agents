import A211384Track22FiniteGreedyOriginWideLoadPiece

/-!
# Uniform column charge including endpoints beyond z
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K L T : Finset Nat}

theorem OriginRowFrame.column (o : OriginRowFrame p z v i L) (h : Peak p p z)
    (hr : ∀ r∈K,1<r ∧ r∣z ∧ 2*p+1≤r*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hL : L=K.image (fun r=>p*p*z/r)) (u : Nat) :
    (∏ r∈L,if u∣r then originLoadPiece z u else 1)≤a (z-1)^12 := by
  have hz := h.base
  have hp := h.pair.left.large
  have hy := A211384Rounding.positive (by omega : 0<z-1)
  rw [←Finset.prod_filter (fun r=>u∣r) (fun _=>originLoadPiece z u),Finset.prod_const]
  rcases (L.filter (fun r=>u∣r)).eq_empty_or_nonempty with hh|⟨d,hd⟩
  · rw [hh,Finset.card_empty,Nat.pow_zero]
    exact Nat.pow_pos hy
  obtain ⟨hd,h₁⟩ := Finset.mem_filter.mp hd
  obtain ⟨hd',_,h₂⟩ := o.row d hd
  have hu := Nat.pos_of_dvd_of_pos h₁ hd'
  by_cases hl : u<z
  · let J := K.filter (fun r=>u∣p*p*z/r)
    have hc : (L.filter (fun r=>u∣r)).card≤J.card := by
      apply le_trans _ (Finset.card_image_le (s:=J) (f:=fun r=>p*p*z/r))
      apply Finset.card_le_card
      intro r h
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
      rw [hL] at h₁
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h₁
      exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,h₂⟩,rfl⟩
    apply le_trans (Nat.pow_le_pow_right (origin_load_piece_pos hz _) hc)
    rw [originLoadPiece,if_pos ⟨hu,hl⟩]
    have h₃ {r : Nat} (hr : r∈J) : r∈K := (Finset.mem_filter.mp hr).1
    exact h.before.origin_load_cost h.pair.left hz (Nat.le_mul_of_pos_left _ (by positivity))
      hu hl (Nat.dvd_trans h₁ h₂) (fun _ hs=>hr _ (h₃ hs))
      (fun _ hs _ ht=>he _ (h₃ hs) _ (h₃ ht)) (fun _ hs=>(Finset.mem_filter.mp hs).2)
  have h₃ := o.large u
  simp only [Nat.le_of_not_gt hl,true_and] at h₃
  rw [originLoadPiece,if_neg (by omega),←Nat.pow_mul]
  exact Nat.pow_le_pow_right hy (by omega)

end A211384Rounding
#print axioms A211384Rounding.OriginRowFrame.column
