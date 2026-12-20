import A211384Track22FiniteNearProduct

/-!
# The near modulus is at least 9897613
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem near_test_bound (he : nearTest x=true) (hx : 0<x)
    (hd : x∣d) (hp : 0<d) (hm : d≤9897612) :
    (d+1)%1155≠0 ∧ (d+2)%1155≠0 ∧ (d+1)%1365≠0 ∧ (d+2)%1365≠0 := by
  obtain ⟨i,rfl⟩ := hd
  have hi := Nat.pos_of_mul_pos_left hp
  have hl := (Nat.le_div_iff_mul_le hx).mpr (by rwa [Nat.mul_comm] : i*x≤9897612)
  exact (of_decide_eq_true (List.all_eq_true.mp he i
    (List.mem_range.mpr (by omega)))).resolve_left (by omega)

theorem SpanNear.limit (h : SpanNear x v b d) (hc : SpanHalf x v)
    (hv : 0<v) (he : FiveOdd d) : 9897613≤d ∧ 19795230≤210*x := by
  have h₀ := h.1
  obtain ⟨p,r,s,t,u,fp,fr,fs,ft,fu,hl,hr,hs,ht,hu⟩ := he.ordered
  have h₁ := h.ordered hc hv fp fr fs hl hr hs
  have h₂ := fp.corner_five fr fs ft fu hr hs ht hu
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc] at h₂
  have h₃ : 0<d := by unfold SpanHalf at hc;omega
  have h₄ := Nat.le_of_dvd h₃ h₂
  have h₅ : 9897613≤d := by
    by_contra! hh
    have hn := near_product fp.prime fr.prime fs.prime ft.prime fu.prime h₁.1 h₁.2.1
      hr hs ht hu (by omega)
    have hp := fp.prime.large
    have h₆ := near_test_bound hn (by repeat' first | apply Nat.mul_pos | omega) h₂ h₃ (by omega)
    unfold SpanHalf at hc
    omega
  unfold SpanHalf at hc
  omega

end A211384Rounding
#print axioms A211384Rounding.near_test_bound
#print axioms A211384Rounding.SpanNear.limit
