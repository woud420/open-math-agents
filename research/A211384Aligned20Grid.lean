import A211384Reflect19Through101
import A211384GrowthTripleProducts

/-!
# An exact mixed quotient at the common predecessor
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

structure Grid (l t V B : ℕ) : Prop where
  factor : 0<B
  left : mult l t=V*B
  right : mult (l+1) t=(V+1)*B
  across : mult l ((l+1)*t)=V
  back : mult (l+1) (l*t)=V+1

theorem grid (h : Aligned n p q l V) :
    ∃ B, Grid l (q-p) V B ∧ a q-a p=a (q-p)*B := by
  obtain ⟨h₀,h₁,_⟩ := h.cofactor
  obtain ⟨_,_,h₂,h₃,_⟩ := h.quotients
  obtain ⟨_,_,hf⟩ := h.fall
  obtain ⟨B,hB⟩ := hf.charge
  have h₄ := increasing h.order
  have h₅ := h.width.1
  have h₆ := OMA.A211384.prime_increment _ h.odd h.left
  have h₇ := OMA.A211384.prime_increment _ (h.odd.trans h.order.le) h.right
  have h₈ := pos _ (Nat.sub_pos_of_lt h.order)
  have h₉ : (V+1)*(a q-a p)=a (q-1) := by rw [add_mul,one_mul,h₅];omega
  refine ⟨B,⟨Nat.pos_of_mul_pos_left (show 0<a (q-p)*B by omega),?_,?_,by rwa [←h₁],by rwa [←h₀]⟩,hB⟩
  · apply Nat.eq_of_mul_eq_mul_right h₈
    rw [←mult_eq,←h₀,←h₅,hB,mul_assoc,mul_comm B]
  apply Nat.eq_of_mul_eq_mul_right h₈
  rw [←mult_eq,←h₁,←h₉,hB,mul_assoc,mul_comm B]

theorem grid_gap (h : Aligned n p q l V) : 2≤q-p ∧ (l+1)*l*(q-p)<n := by
  have h₀ := h.left.eq_two_or_odd.resolve_left (by have := h.odd;omega)
  have h₁ := h.right.eq_two_or_odd.resolve_left (by have := h.order;have := h.odd;omega)
  have h₂ := h.order
  have h₃ := h.odd
  refine ⟨by omega,?_⟩
  rw [mul_assoc,←h.cofactor.1,h.first]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

theorem grid_split (h : Aligned n p q l V) (he : ¬Decrease n) :
    a q-a p=a (q-p) ∧ mult l (q-p)=V ∧ mult (l+1) (q-p)=V+1 := by
  obtain ⟨B,f,hB⟩ := h.grid
  have hs : ¬2∣l+1 ∨ ¬2∣l := by omega
  have h₀ := mono_product he (by omega : 0<l+1) h.grid_gap.1 h.size hs h.grid_gap.2
  rw [f.right,f.back] at h₀
  have h₁ := Nat.le_of_mul_le_mul_left (show (V+1)*B≤(V+1)*1 by omega) (by omega)
  have h₂ := f.factor
  have h₃ := f.left
  have h₄ := f.right
  rw [show B=1 by omega,mul_one] at hB h₃ h₄
  exact ⟨hB,h₃,h₄⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.grid
#print axioms A211384Reflect19.Aligned.grid_gap
#print axioms A211384Reflect19.Aligned.grid_split
