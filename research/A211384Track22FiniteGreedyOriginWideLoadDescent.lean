import A211384Track22FiniteGreedyOriginWideLoadLinear

/-!
# Unrestricted linear growth in the number of earlier collisions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem Peak.origin_load_linear (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hu : 3≤u) (ho : ¬2∣u) (hg : v*v≤u) (hp : u*u*u≤p) (ha : 4704≤p)
    (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p<v*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hk : 0<k) (hl : 4*k≤K.card+1)
    (hb : 4*(Nat.lcmUpto b^((p*p*z).log2+1))^3≤a (z-1)) :
    ∃ T,OriginRowPack (p*p*z) b k T := by
  obtain ⟨o,hz'⟩ := origin_row_setup (by omega : 0<z) hu ho hg hp (by omega : 3≤K.card) hr he
  obtain ⟨hL,f⟩ := o.image (i:=14) h hz' (by decide) ha
  apply f.linear (K:=K) h hz hs hf hh _ he rfl (by omega) hb
  intro r h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hr _ h
  refine ⟨h₁,h₃,?_⟩
  have h₅ := Nat.mul_lt_mul_of_lt_of_lt h₄ h₄
  rw [Nat.mul_mul_mul_comm] at h₅
  have h₆ := Nat.mul_le_mul_right (r*r) hg
  have h₇ := Nat.mul_le_mul_right u (Nat.mul_le_mul_right u (show 2≤u by omega))
  have h₈ := Nat.le_mul_of_pos_left u (by omega : 0<u)
  have h₉ : 2*u≤p := by rw [Nat.mul_assoc] at h₇;omega
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt
    (by rw [←Nat.mul_assoc,Nat.mul_comm u 2];exact Nat.mul_le_mul_right _ h₉ : u*(2*p)≤p*p)
    (lt_of_lt_of_le h₅ h₆))

theorem Peak.origin_load_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (hp : 4913≤p)
    (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p<4*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hk : 0<k) (hl : 4*k≤K.card+1)
    (hb : 4*(Nat.lcmUpto b^((p*p*z).log2+1))^3≤a (z-1))
    (hv : ∀ T : Finset Nat,(∀ x∈T,x∣p*p*z ∧ x<p*p*z ∧ OriginSharedForeign (p*p*z) x b) →
      T.card<2*k) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨T,hT⟩ := h.origin_load_linear (u:=17) hz hs hf hh (by decide)
    (by decide) (by decide) hp (by omega) hr he hk hl hb
  apply Nat.not_le_of_gt (hv T ?_) hT.card.ge
  intro x hx
  obtain ⟨_,hx,hx',h₁⟩ := hT.members hx
  exact ⟨hx',hx,h₁⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_load_linear
#print axioms A211384Rounding.Peak.origin_load_descent
