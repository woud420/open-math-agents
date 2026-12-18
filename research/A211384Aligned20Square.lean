import A211384Aligned20Factors

/-!
# Local square tests from the smaller cofactor
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem row_upper (h : Aligned n p q l V) (he : ¬Cross l (l+1) (q-p))
    (hr : r∣l) : mult r (l*(q-p)) ≤ mult r (q-p) := by
  have h₀ := h.monotone (Nat.le_of_dvd h.size hr) (i:=p-1) (j:=q-1)
    le_rfl (by have := h.order;omega) (by omega)
  rw [h.cofactor.1,h.cofactor.2.1,h.rectangle he hr dvd_rfl] at h₀
  exact h₀

theorem square_test (h : Aligned n p q l V) (he : ¬Cross l (l+1) (q-p))
    (hr : r∣l) (hx : l=x*y) (hg : mult r (q-p) < mult r (x*(q-p))) :
    ∃ s u, Nat.Prime s ∧ s*u∣y ∧
      mult r (s*(x*(q-p)*u)) < mult r (x*(q-p)*u) := by
  have h₀ := (h.row_upper he hr).trans_lt hg
  rw [hx,mul_comm x,mul_assoc,mul_comm y] at h₀
  have hy := Nat.pos_of_mul_pos_left (show 0<x*y by rw [←hx];exact h.size)
  obtain ⟨s,u,hs,hu,h₁⟩ := local_drop hy h₀
  exact ⟨s,u,hs,hu,by rwa [mul_comm s]⟩

theorem odd_square (h : Aligned n p q l V) (he : ¬Cross l (l+1) (q-p))
    (hl : l=r*y) (hr : r.Prime) :
    (∃ s u, Nat.Prime s ∧ s*u∣l ∧ mult r (s*((q-p)*u)) < mult r ((q-p)*u)) ∨
      mult r (r*(q-p))=mult r (q-p) := by
  rcases lt_trichotomy (mult r (r*(q-p))) (mult r (q-p)) with hh|hh|hh
  · exact .inl ⟨r,1,hr,by rw [mul_one,hl];exact dvd_mul_right ..,by simpa using hh⟩
  · exact .inr hh
  obtain ⟨s,u,hs,hu,h₀⟩ := h.square_test he ⟨y,hl⟩ hl hh
  refine .inl ⟨s,r*u,hs,?_,?_⟩
  · rw [hl,mul_left_comm];exact Nat.mul_dvd_mul_left r hu
  rw [show (q-p)*(r*u)=r*(q-p)*u by ring];exact h₀

theorem binary_exception (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : l=x*y) (hx : 2∣x) (hy : ¬2∣y) :
    mult 2 (x*(q-p)) ≤ mult 2 (q-p) := by
  by_contra! hh
  have hr : 2∣l := by rw [hl];exact dvd_mul_of_dvd_left hx _
  obtain ⟨s,u,hs,hu,h₀⟩ := h.square_test (mt h.cross_decrease he) hr hl hh
  have hu₀ := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hu
    (Nat.pos_of_mul_pos_left (by rw [←hl];exact h.size : 0<x*y)))
  have hx₀ := Nat.pos_of_mul_pos_right (by rw [←hl];exact h.size : 0<x*y)
  have hz := h.grid_gap.1.trans (Nat.le_mul_of_pos_left _ hx₀)
  refine he ⟨2,s,x*(q-p)*u,Nat.prime_two,hs,.inr ?_,hz.trans (Nat.le_mul_of_pos_right _ hu₀),?_,h₀⟩
  · rintro rfl;exact hy ((dvd_mul_right ..).trans hu)
  rw [show 2*s*(x*(q-p)*u)=2*(x*(s*u))*(q-p) by ring]
  have h₁ : x*(s*u) ≤ l := by
    rw [hl];exact Nat.mul_le_mul_left x (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by rw [←hl];exact h.size : 0<x*y)) hu)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by have := h.size;omega) h₁)).trans_lt h.grid_gap.2

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.row_upper
#print axioms A211384Reflect19.Aligned.square_test
#print axioms A211384Reflect19.Aligned.odd_square
#print axioms A211384Reflect19.Aligned.binary_exception
