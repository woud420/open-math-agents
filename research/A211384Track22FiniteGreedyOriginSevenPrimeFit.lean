import A211384Track22FiniteGreedyOriginSevenTripleFit

/-!
# Assigning the first two pairs and the last triple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginPackLast (u s : Nat) :=
  (u=19 → s=11) ∧ (u=23 → s≤13) ∧ (u=29 → s≤19) ∧
  (u=31 → s≤23) ∧ (u=37 → s≤29) ∧ (u=41 → s≤31) ∧
  (u=43 → s≤37) ∧ (u=47 → s≤41)

theorem origin_pack_first (hr : 7<r) (hs : r<s) (hl : r≤50) (ho : ¬2∣r)
    (hh : 7*r≤6*s) : OriginPackPair 7 s r :=
  ⟨r,6,by omega,by decide,hl,by decide,.inl ho,by rw [Nat.mul_comm],hh,by decide,hs⟩

theorem origin_pack_second (hr : 11≤r) (ht : r<t) (hl : t≤49) :
    OriginPackPair r t t := by
  refine ⟨t-1,7,by omega,by decide,by omega,by decide,.inr (by decide),?_,
    le_rfl,by omega,by omega⟩
  exact le_trans (by omega : 7*t≤(t-1)*11) (Nat.mul_le_mul_left _ hr)

theorem origin_pack_ge11 (hv : originPackSevenPrimes v) (hh : 7<v) : 11≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_ge13 (hv : originPackSevenPrimes v) (hh : 11<v) : 13≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_ge17 (hv : originPackSevenPrimes v) (hh : 13<v) : 17≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_ge19 (hv : originPackSevenPrimes v) (hh : 17<v) : 19≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_ge23 (hv : originPackSevenPrimes v) (hh : 19<v) : 23≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_ge29 (hv : originPackSevenPrimes v) (hh : 23<v) : 29≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_ge31 (hv : originPackSevenPrimes v) (hh : 29<v) : 31≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_ge37 (hv : originPackSevenPrimes v) (hh : 31<v) : 37≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_ge41 (hv : originPackSevenPrimes v) (hh : 37<v) : 41≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_ge43 (hv : originPackSevenPrimes v) (hh : 41<v) : 43≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_ge47 (hv : originPackSevenPrimes v) (hh : 43<v) : 47≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_ge53 (hv : originPackSevenPrimes v) (hh : 47<v) : 53≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_ge59 (hv : originPackSevenPrimes v) (hh : 53<v) : 59≤v := by
  unfold originPackSevenPrimes at hv
  omega

theorem origin_pack_last (hu : originPackSevenPrimes u) (hv : originPackSevenPrimes v)
    (hw : originPackSevenPrimes w) (hp : 19≤u) (hl : u≤49) (hh : u<v) (hf : v<w)
    (hs : 11≤s) (ho : ¬2∣s) (ht : OriginPackLast u s) :
    OriginPackTriple u (min v 59) (min w 59) u s := by
  apply origin_pack_three_fit hs ho
  have h₀ : u=19 ∨ u=23 ∨ u=29 ∨ u=31 ∨ u=37 ∨ u=41 ∨ u=43 ∨ u=47 := by
    unfold originPackSevenPrimes at hu
    omega
  rcases h₀ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h₁ := origin_pack_ge23 hv hh
    have h₂ := origin_pack_ge29 hw (by omega)
    left;exact ⟨rfl,ht.1 rfl,by omega,by omega⟩
  · have h₁ := origin_pack_ge29 hv hh
    have h₂ := origin_pack_ge31 hw (by omega)
    right;left;exact ⟨rfl,ht.2.1 rfl,by omega,by omega⟩
  · have h₁ := origin_pack_ge31 hv hh
    have h₂ := origin_pack_ge37 hw (by omega)
    right;right;left;exact ⟨rfl,ht.2.2.1 rfl,by omega,by omega⟩
  · have h₁ := origin_pack_ge37 hv hh
    have h₂ := origin_pack_ge41 hw (by omega)
    right;right;right;left;exact ⟨rfl,ht.2.2.2.1 rfl,by omega,by omega⟩
  · have h₁ := origin_pack_ge41 hv hh
    have h₂ := origin_pack_ge43 hw (by omega)
    right;right;right;right;left;exact ⟨rfl,ht.2.2.2.2.1 rfl,by omega,by omega⟩
  · have h₁ := origin_pack_ge43 hv hh
    have h₂ := origin_pack_ge47 hw (by omega)
    right;right;right;right;right;left;exact ⟨rfl,ht.2.2.2.2.2.1 rfl,by omega,by omega⟩
  · have h₁ := origin_pack_ge47 hv hh
    have h₂ := origin_pack_ge53 hw (by omega)
    right;right;right;right;right;right;left;exact ⟨rfl,ht.2.2.2.2.2.2.1 rfl,by omega,by omega⟩
  · have h₁ := origin_pack_ge53 hv hh
    have h₂ := origin_pack_ge59 hw (by omega)
    right;right;right;right;right;right;right;exact ⟨rfl,ht.2.2.2.2.2.2.2 rfl,by omega,by omega⟩

theorem origin_pack_special (ht : t=23 ∨ t=29 ∨ t=31 ∨ t=37 ∨ t=41) :
    OriginPackPair 17 19 t := by
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact ⟨10,9,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨12,11,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,12,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨16,15,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact ⟨17,16,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem origin_pack_special_two (ht : t=37 ∨ t=41 ∨ t=43) :
    OriginPackPair 29 31 t := by
  rcases ht with rfl|rfl|rfl
  · exact ⟨9,9,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨10,11,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact ⟨11,10,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

end A211384Rounding
#print axioms A211384Rounding.origin_pack_first
#print axioms A211384Rounding.origin_pack_second
#print axioms A211384Rounding.origin_pack_last
#print axioms A211384Rounding.origin_pack_special
#print axioms A211384Rounding.origin_pack_special_two
