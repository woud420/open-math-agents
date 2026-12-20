import A211384Track22FiniteSpanProjectEdges

/-!
# The remaining deletions after a pair form a chain
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

theorem SpanFriend.cross (h : SpanFriend z t u) (fp : Factor z p) (ht : t≠p) :
    t*r≠u*p := by
  intro he
  have hd := (h.1.coprime h.2.1 h.2.2.2.2.1).dvd_of_dvd_mul_left (show t∣u*p from ⟨r,he.symm⟩)
  exact ht ((fp.prime.factors _ hd).resolve_left (by have := h.2.2.1;omega))

theorem SpanCeiling.cut (h : SpanCeiling z 3) (h₁ : SpanFriend z p r)
    (h₂ : SpanFriend z p s) (he : r≠s) (h₃ : SpanFriend z t u)
    (ht : t≠p) (hr : t≠r) (hs : t≠s) (hu : u≠p) : False := by
  have ft := h₃.1
  have ht' := h₃.2.2.1
  exact h.third (span_packet_pair ft h₁.1 ht' h₁.2.2.1 ht)
    (h₁.lift ft ht' hr) (h₂.lift ft ht' hs) (h₃.lift_right h₁.1 h₁.2.2.1 hu.symm)
    (fun e=>he (Nat.mul_left_cancel (by omega : 0<t) e))
    (h₃.cross h₁.1 ht) (h₃.cross h₁.1 ht)

theorem SpanCeiling.pair (h : SpanCeiling z 2) (h₁ : SpanFriend z p r)
    (h₂ : SpanFriend z t u) (ht : t≠p) (hr : t≠r) (hu : u≠p) : False := by
  have ft := h₂.1
  have ht' := h₂.2.2.1
  exact h.second (span_packet_pair ft h₁.1 ht' h₁.2.2.1 ht)
    (h₁.lift ft ht' hr) (h₂.lift_right h₁.1 h₁.2.2.1 hu.symm)
    (h₂.cross h₁.1 ht)

def SpanStar (z p r s : Nat) := SpanFriend z p r ∧ SpanFriend z p s ∧ r≠s

theorem SpanStar.edges (h : SpanStar z p r s) (hc : SpanCeiling z 3)
    (h₁ : SpanFriend z t u) (ht : t≠p) (hr : t≠r) (hu : u≠p) (hv : u≠r) :
    False := by
  by_cases hs : t=s
  · apply hc.cut h.1 h.2.1 h.2.2 h₁.symm hu hv _ ht
    exact hs ▸ h₁.2.2.2.2.1.symm
  exact hc.cut h.1 h.2.1 h.2.2 h₁ ht hr hs hu

theorem SpanStar.choose (h : SpanStar z p r s) :
    ∃ t u, SpanStar z p t u ∧ ¬(p=3 ∧ t=5 ∨ p=5 ∧ t=3) := by
  by_cases he : p=3 ∧ r=5 ∨ p=5 ∧ r=3
  · exact ⟨s,r,⟨h.2.1,h.1,h.2.2.symm⟩,by have := h.2.2;omega⟩
  exact ⟨r,s,h,he⟩

end A211384Rounding
#print axioms A211384Rounding.SpanFriend.cross
#print axioms A211384Rounding.SpanCeiling.cut
#print axioms A211384Rounding.SpanCeiling.pair
#print axioms A211384Rounding.SpanStar.edges
#print axioms A211384Rounding.SpanStar.choose
