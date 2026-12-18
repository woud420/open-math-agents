import A211384Track21InteriorBinary

/-!
# A dyadic obstruction at all sufficiently large aligned gaps
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


private theorem even_split (ho : ¬2∣l+1) :
    ∃ x y, ¬2∣x ∧ 4∣y ∧ ((2*x=l ∧ y=l+2) ∨ (2*x=l+2 ∧ y=l)) := by
  rcases (show 4∣l ∨ 4∣l+2 by omega) with h|h
  · exact ⟨(l+2)/2,l,by omega,h,.inr ⟨by omega,rfl⟩⟩
  exact ⟨l/2,l+2,by omega,h,.inl ⟨by omega,rfl⟩⟩

theorem interior_dyadic (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l+1) (ht : q-p=(l+1)*d) :
    ∃ y : ℕ, (y=l ∨ y=l+2) ∧ 4∣y ∧ mult 2 (y*d)< mult 2 d ∧
      ∃ j : ℕ, 2^(j+1)∣y ∧ mult 2 (2*(2^j*d))< mult 2 (2^j*d) := by
  obtain ⟨hd,hb,g,_⟩ := reduced_width h he ht ho (fun _ _ hu => hu)
  have f := width_start h he
  rw [ht] at f
  have hl := g.height
  have hv := (show 0< l by omega).trans_le ((mult_lower (show 0< d by omega) l).trans_eq g.low)
  have h₀ := (interior_before_square f g).2
  have h₁ := even_spacing g ho (by omega)
  have h₂ : mult (l*(l+2)) d< mult l d*mult (l+2) d := by
    rw [g.low,h₀]
    exact Nat.mul_lt_mul_of_pos_left h₁ hv
  obtain ⟨x,y,hx,hy,hs⟩ := even_split ho
  have hy₀ : 0< y := by omega
  have h₃ : 2*x*y*d< n := by
    have h₃ : 2*x*y=l*(l+2) := by
      rcases hs with h|h
      · rw [h.1,h.2]
      rw [h.1,h.2,mul_comm]
    rw [h₃]
    have := Nat.mul_le_mul_left l (show l+2≤(l+1)*(l+1) by nlinarith)
    rw [←mul_assoc] at this
    exact (Nat.mul_le_mul_right d this).trans_lt (by rw [mul_assoc _ (l+1)];exact f.top)
  have h₄ := forced_binary_drop he g.width hx hy₀ h₃ (by
    rcases hs with h|h
    · rwa [h.1,h.2]
    rw [h.1,h.2,mul_comm (l+2),mul_comm (mult (l+2) _)]
    exact h₂)
  have h₅ : 2*y*d< n := (Nat.mul_le_mul_right d (Nat.mul_le_mul_right y
      (Nat.le_mul_of_pos_right 2 (show 0< x by omega)))).trans_lt h₃
  exact ⟨y,by omega,hy,h₄,dyadic_drop he g.width hy₀ h₅ h₄⟩

end A211384Track20
#print axioms A211384Track20.interior_dyadic
