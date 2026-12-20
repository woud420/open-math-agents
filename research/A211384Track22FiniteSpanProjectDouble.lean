import A211384Track22FiniteSpanProjectCluster

/-!
# Doubling the contribution of each remaining prime in a cluster
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z i : Nat} {l e : Finset Nat}

theorem SpanPacket.cross (h : SpanPacket z e) (hr : r∈e) (hs : s∈e)
    (hh : r≠s) (_hu : u∈e) (ht : t∈e) (hv : t≠r) : r*u≠s*t := by
  intro he
  have fr := (h.1 _ hr).1
  have fs := (h.1 _ hs).1
  have ft := (h.1 _ ht).1
  have hd := (fr.coprime fs hh).dvd_of_dvd_mul_left (show r∣s*t from ⟨u,he.symm⟩)
  exact hv ((ft.prime.factors _ hd).resolve_left (by have := fr.prime.large;omega)).symm

theorem SpanPacket.near (h : SpanPacket z e) (hr : r∈e) (hs : s∈e)
    (hu : u∈e) (hh : u≠r) (hv : u≠s) :
    SpanOddDiv z (r*u) ∧ r*u≠r*s ∧ r*u<2*(r*s) ∧ r*s<2*(r*u) := by
  obtain ⟨fr,hr'⟩ := h.1 _ hr
  obtain ⟨fu,hu'⟩ := h.1 _ hu
  refine ⟨span_packet_pair fr fu hr' hu' hh.symm,fun he=>hv (Nat.mul_left_cancel (by omega : 0<r) he),?_,?_⟩
  · rw [Nat.mul_left_comm 2 r]
    exact Nat.mul_lt_mul_of_pos_left (h.2 _ hu _ hs) (by omega)
  rw [Nat.mul_left_comm 2 r]
  exact Nat.mul_lt_mul_of_pos_left (h.2 _ hs _ hu) (by omega)

theorem SpanDrop.double (h : SpanDrop q z (a (z-1))) (hq : 8*z≤q)
    (hl : SpanSheet z l) (he : a (2*z)=modulus (2*z))
    (hw : SpanWidth l k) (hk : 0<k)
    (hc : SpanPacket z e) (hr : r∈e) (hs : s∈e) (hh : r≠s) :
    2*e.card<k+4 := by
  let m := (e.erase r).erase s
  have ht : ∀ u∈m,u∈e ∧ u≠r ∧ u≠s := by
    intro u hu
    obtain ⟨hu,h₀⟩ := Finset.mem_erase.mp hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp h₀
    exact ⟨h₂,h₁,hu⟩
  have hc' : m.card+2=e.card := by
    have h₀ : s∈e.erase r := Finset.mem_erase.mpr ⟨hh.symm,hs⟩
    rw [show m.card+2=m.card+1+1 by omega,Finset.card_erase_add_one h₀,Finset.card_erase_add_one hr]
  let J := m.image (r*·)
  let L := m.image (s*·)
  have hd : Disjoint J L := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨t,ht',h₀⟩ := Finset.mem_image.mp hj
    exact hc.cross hr hs hh (ht _ hu).1 (ht _ ht').1 (ht _ ht').2.1 h₀.symm
  obtain ⟨fr,hr'⟩ := hc.1 _ hr
  obtain ⟨fs,hs'⟩ := hc.1 _ hs
  have hm : (J∪L).card=m.card+m.card := by
    rw [Finset.card_union_of_disjoint hd]
    unfold J L
    rw [Finset.card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel (by omega : 0<r)),
      Finset.card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel (by omega : 0<s))]
  have ha : (J∪L).card<k := by
    apply h.neighbors hq hl he hw hk (span_packet_pair fr fs hr' hs' hh)
    intro u hu
    rcases Finset.mem_union.mp hu with hu|hu
    · obtain ⟨u,hum,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨h₀,h₁,h₂⟩ := ht _ hum
      exact hc.near hr hs h₀ h₁ h₂
    rw [Nat.mul_comm r s]
    obtain ⟨u,hum,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨h₀,h₁,h₂⟩ := ht _ hum
    exact hc.near hs hr h₀ h₂ h₁
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanPacket.cross
#print axioms A211384Rounding.SpanPacket.near
#print axioms A211384Rounding.SpanDrop.double
