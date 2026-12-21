import A211384Track22FiniteGreedyOriginWideRowsRange

/-!
# Descent unless many earlier multipliers share large prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem Peak.origin_row_quarter (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hp : 4913≤p)
    (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p<4*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hk : 0<k) (ha : 96*(k*k)≤p) (hl : 4*k≤K.card+1)
    (hb : 4*(Nat.lcmUpto b^((p*p*z).log2+1))^3≤a (z-1)) :
    ∃ T,OriginRowPack (p*p*z) b k T :=
  h.origin_row_range (u:=17) (i:=2*k) hz hs hf hh (by decide) (by decide) (by decide)
    hp (by omega) hr he (by omega) (by nlinarith only [ha]) hl (by omega) hb

theorem Peak.origin_row_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (hp : 4913≤p)
    (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p<4*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hk : 0<k) (ha : 96*(k*k)≤p) (hl : 4*k≤K.card+1)
    (hb : 4*(Nat.lcmUpto b^((p*p*z).log2+1))^3≤a (z-1))
    (hv : ∀ T : Finset Nat,(∀ x∈T,x∣p*p*z ∧ x<p*p*z ∧ OriginSharedForeign (p*p*z) x b) →
      T.card<2*k) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨T,hT⟩ := h.origin_row_quarter hz hs hf hh hp hr he hk ha hl hb
  apply Nat.not_le_of_gt (hv T ?_) hT.card.ge
  intro x hx
  obtain ⟨_,hx,hx',h₁⟩ := hT.members hx
  exact ⟨hx',hx,h₁⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_row_quarter
#print axioms A211384Rounding.Peak.origin_row_descent
