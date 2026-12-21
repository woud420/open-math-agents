import A211384Track22FiniteGreedyOriginWideRowsSurvive

/-!
# Any short list of forbidden endpoints misses another collision
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L T : Finset Nat}

def OriginRowLink (n b x y : Nat) :=
  0<x ∧ x<n ∧ x∣n ∧ 0<y ∧ y<n ∧ y∣n ∧ ¬x∣y ∧ ¬y∣x ∧
  ∃ t w,IsPrime t ∧ 0<w ∧ b<t^w ∧ t^w∣multiplier x ∧ t^w∣multiplier y

theorem OriginRowApart.more (o : OriginRowApart b T r s) (hr : 0<r ∧ r<n ∧ r∣n)
    (hs : 0<s ∧ s<n ∧ s∣n) :
    ∃ x y,x∉T ∧ y∉T ∧ OriginRowLink n b x y := by
  obtain ⟨x,y,t,w,hx,hxr,hxs,hxt,hy,hys,hyr,hyt,h₁⟩ := o
  exact ⟨x,y,hxt,hyt,hx,lt_of_le_of_lt (Nat.le_of_dvd hr.1 hxr) hr.2.1,
    Nat.dvd_trans hxr hr.2.2,hy,lt_of_le_of_lt (Nat.le_of_dvd hs.1 hys) hs.2.1,
    Nat.dvd_trans hys hs.2.2,fun h=>hxs (Nat.dvd_trans h hys),
    fun h=>hyr (Nat.dvd_trans h hxr),t,w,h₁⟩

theorem OriginRowFrame.more (o : OriginRowFrame p z u i L) (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hl : 2*T.card+2<L.card) (ht : T.card≤ i)
    (hb : 4*(Nat.lcmUpto b^((p*p*z).log2+1))^3≤a (z-1)) :
    ∃ x y,x∉T ∧ y∉T ∧ OriginRowLink (p*p*z) b x y := by
  have hc : 4*originRowCost (p*p*z) z b T^3≤a (z-1)^(3*i+1) := by
    apply le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left
      (origin_row_cost_bound (by omega : 1<z) (p*p*z) b T) 3))
    rw [Nat.mul_pow,Nat.mul_left_comm,Nat.pow_succ _ (3*i),←Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (A211384Rounding.positive (by omega))
      (by omega)) hb
  obtain ⟨r,hr,s,hv,t,hw,hrs,hrt,hst,h₁,h₂,h₃⟩ := o.clear hl
  rcases o.force h hz hs hf hh hr hv hw hrs hrt hst h₁ h₂ h₃ hc with ha|ha|ha
  · exact ha.more (o.row r hr) (o.row s hv)
  · exact ha.more (o.row r hr) (o.row t hw)
  exact ha.more (o.row s hv) (o.row t hw)

end A211384Rounding
#print axioms A211384Rounding.OriginRowApart.more
#print axioms A211384Rounding.OriginRowFrame.more
