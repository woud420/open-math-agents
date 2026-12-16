import A211384MidDiff

/-!
# Coprime windows for the two comparisons
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

variable {P Q T S : ℕ}
theorem Select.coprime (h : Select P T x) (h' : Select Q S y) (hc : P.Coprime Q) :
    x.Coprime y := by
  obtain ⟨i,hi⟩ := h.2.2
  obtain ⟨j,hj⟩ := h'.2.2
  exact (((hc.pow_left i).pow_right j).of_dvd_left hi).of_dvd_right hj

theorem Select.odd (h : Select P T x) (hc : ¬2∣P) : ¬2∣x := by
  obtain ⟨i,hi⟩ := h.2.2
  exact fun h => hc (Nat.prime_two.dvd_of_dvd_pow (h.trans hi))

theorem boxes (hs : ¬ThirdLoss (2*(p*q*r))) (hp : 18238≤p) (hq : p≤q) (hr : p≤r)
    (h : k=2 ∧ P=1416 ∧ Q=707 ∨ k=3 ∧ P=1733 ∧ Q=578) :
    ∃ x y z, Window p q r k x y z ∧ A211384GrowthTriple.Balanced x y z ∧
      (k=2 → 2*y≤3*r) ∧ y≤2*r := by
  obtain ⟨x,hx⟩ := select_1 (T:=P*p) (by rcases h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> omega)
  obtain ⟨y,hy⟩ := select_2 (T:=P*r) (by rcases h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> omega)
  obtain ⟨z,hz⟩ := select_3 (T:=Q*q) (by rcases h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> omega)
  have h₁ := hx.odd (by decide +kernel)
  have h₂ := hy.odd (by decide +kernel)
  have h₃ := hz.odd (by decide +kernel)
  have hx₀ := hx.1
  have hy₀ := hy.1
  have hz₀ := hz.1
  have hx₁ := hx.2.1
  have hy₁ := hy.2.1
  have hz₁ := hz.2.1
  have hb : 1<x ∧ 1<y ∧ 1<z ∧ x≤k*p ∧ z≤q ∧ (k=2 → 2*y≤3*r) ∧ y≤2*r := by
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  obtain ⟨h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hb
  have hl : x*y*z<2*(p*q*r) := by
    have h₀ := Nat.mul_le_mul (Nat.mul_le_mul hx₁ hy₁) hz₁
    have h₁₁ := Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)) (by omega : 0<r)
    rcases h with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> nlinarith only [h₀,h₁₁]
  have h₁₁ := third_balance hs (by omega : 0<x) (by omega : 0<y) (by omega : 0<z)
    (hx.coprime hy (by decide +kernel)) (hx.coprime hz (by decide +kernel))
    (hy.coprime hz (by decide +kernel)) hx.2.2 hy.2.2 hz.2.2 h₁ h₂ h₃ hl
  refine ⟨x,y,z,⟨h₄,h₅,h₆,h₁,h₂,h₇,h₈,?_,?_,?_,hl⟩,h₁₁,h₉,h₁₀⟩
  · have h₁₂ := Nat.mul_le_mul hx₀ hy₀
    rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> nlinarith only [h₁₂,Nat.zero_le (p*r)]
  · have h₁₂ := Nat.mul_le_mul hx₀ hz₀
    rcases h with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> nlinarith only [h₁₂,Nat.zero_le (p*q)]
  · have h₁₂ := Nat.mul_le_mul hy₀ hz₀
    rcases h with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> nlinarith only [h₁₂,Nat.zero_le (r*q)]

end A211384Short.Mid
#print axioms A211384Short.Mid.Select.coprime
#print axioms A211384Short.Mid.Select.odd
#print axioms A211384Short.Mid.boxes
