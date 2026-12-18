import A211384Aligned21Reverse
import A211384GreedyWindow

/-!
# A simultaneous greedy budget for every row in the last interval
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem reverse_cost (h : Aligned n p q l V) (hr : r≤l+1)
    (h₀ : (l+1)*(p-1)≤r*x) (h₁ : x<y) (h₂ : r*y≤n) :
    let T := a (r*y)-a (r*x)
    let H := mult r y
    let D := H*(a y-a x)
    T≤V+1 ∧ T≤D ∧ D≤H*A211384Greedy.cost x (y-x) ∧
      (D=T ∨ T+a x≤D) ∧
      (mult r y=mult r x ↔ D≤V+1) := by
  intro T H D
  have hp := h.odd
  have hx : p-1≤x := by
    by_contra! hh
    have := (Nat.mul_le_mul_right x hr).trans_lt (Nat.mul_lt_mul_of_pos_left hh
      (show 0<l+1 by omega))
    omega
  have hh := h.reverse_row hr h₀ h₁.le h₂
  have h₃ := increasing.monotone h₀
  have h₄ := increasing.monotone h₂
  have h₅ := increasing.monotone hx
  have h₆ := increasing.monotone (Nat.mul_le_mul_left r h₁.le)
  have h₇ := increasing h₁
  obtain ⟨h₈,h₉⟩ := h.unit_width
  have h₁₀ := cost_bound (by omega : 2≤x) (y-x)
  rw [Nat.add_sub_of_le h₁.le] at h₁₀
  have h₁₁ : D≤H*A211384Greedy.cost x (y-x) := Nat.mul_le_mul_left H (by omega)
  have h₁₂ : T≤V+1 := by unfold T;omega
  have h₁₃ : T+mult r x*a x=H*a y := by
    rw [←mult_eq,show H=mult r y by rfl,←mult_eq]
    unfold T;omega
  have h₁₄ : D+H*a x=H*a y := by
    unfold D;rw [←mul_add,Nat.sub_add_cancel h₇.le]
  rcases hh.eq_or_lt with hz|hz
  · have h₁₅ : mult r x=H := hz.symm
    rw [h₁₅] at h₁₃
    exact ⟨h₁₂,by omega,h₁₁,.inl (by omega),iff_of_true hz (by omega)⟩
  have hz' : H< mult r x := hz
  have h₁₅ := Nat.mul_le_mul_right (a x) hz'
  rw [Nat.succ_mul] at h₁₅
  exact ⟨h₁₂,by omega,h₁₁,.inr (by omega),iff_of_false hz.ne (by omega)⟩

theorem reverse_criterion (h : Aligned n p q l V) (hl : r*s=l+1)
    (hw : mult r (s*p)*A211384Greedy.cost (s*(p-1)) s ≤ a (s*(p-1))) :
    mult s (p-1)=mult s p ∧ a s∣ mult s p ∧
    ∀ i, s*(p-1)≤ i → i ≤ s*p → mult r i=mult r (s*p) := by
  have hp := h.odd
  have hs := Nat.pos_of_mul_pos_left (by rw [hl];omega : 0<r*s)
  have hr₀ := Nat.pos_of_mul_pos_right (by rw [hl];omega : 0<r*s)
  have hr := Nat.le_of_dvd (by omega : 0<l+1) (show r∣l+1 from ⟨s,hl.symm⟩)
  have h₀ : (l+1)*(p-1)≤r*(s*(p-1)) := by rw [←mul_assoc,hl]
  have h₁ := Nat.mul_lt_mul_of_pos_left (show p-1<p by omega) hs
  have h₂ : r*(s*p)≤n := by rw [←mul_assoc,hl,←h.first]
  have h₃ := h.reverse_cost hr h₀ h₁ h₂
  dsimp only at h₃
  have h₄ : s*p-s*(p-1)=s := by
    rw [Nat.mul_sub,mul_one];have := Nat.le_mul_of_pos_right s h.left.pos;omega
  rw [h₄] at h₃
  have h₅ := increasing (Nat.mul_lt_mul_of_pos_left h₁ hr₀)
  have h₆ : mult r (s*p)=mult r (s*(p-1)) := h₃.2.2.2.2.mpr (by
    obtain ⟨ha,hb,hc,h₇,_⟩ := h₃
    omega)
  have h₇ := h.reverse_factor hl
  have h₈ := h₇.2.1.eq_or_lt.resolve_right (fun hh => (h₇.2.2.mpr hh).ne h₆)
  refine ⟨h₈,scale_constant_dvd h.odd h.left h₈,?_⟩
  intro i hi hj
  have h₉ := h.reverse_row hr h₀ hi ((Nat.mul_le_mul_left r hj).trans h₂)
  have h₁₀ := h.reverse_row hr (h₀.trans (Nat.mul_le_mul_left r hi)) hj h₂
  omega

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.reverse_cost
#print axioms A211384Reflect19.Aligned.reverse_criterion
