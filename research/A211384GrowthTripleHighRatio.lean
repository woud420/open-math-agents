import A211384GrowthTripleHighSize

/-!
# Two intervals can already cover a tripling when the first prime exceeds three
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}
variable {c G C a₁ b₁ a₂ b₂ : ℕ}

def ratio (p : ℕ) := if p<28 then 100 else if p<41 then 66 else 53
def X (p : ℕ) := 2*((7*p+3)/8)+1
def Y (p : ℕ) := 2*((12*p+7)/14)+1

theorem ratio_ok (hp : p.Prime) (hh : 5≤p) :
    X p*(ratio p+4) ≤ 2*p*ratio p ∧ Y p*(ratio p+7) ≤ 2*p*ratio p := by
  by_cases h : p<120
  · have hb : ∀ i : Fin 120, i.val.Prime → 5 ≤ i.val →
        X i.val*(ratio i.val+4) ≤ 2*i.val*ratio i.val ∧
        Y i.val*(ratio i.val+7) ≤ 2*i.val*ratio i.val := by decide +kernel
    exact hb ⟨p,h⟩ hp hh
  rw [ratio,if_neg (by omega),if_neg (by omega),X,Y]
  omega

theorem ratio_scale (hp : 0<p) (hr : 0<r) (h : p<q) (hs : 2839≤p*q)
    (hn : 2500000<p*q*r) :
    ∃ k, 0<k ∧ ratio p*k<q ∧ 48000≤p*(4*k)*r := by
  have h₁ : 53≤ratio p ∧ ratio p≤100 ∧ ratio p < q := by
    unfold ratio
    split_ifs with h₀ h₀
    · have h₂ : 100<q := by
        by_contra! hu
        have := Nat.mul_le_mul h₀.le hu
        omega
      omega
    · have h₂ : 66<q := by
        by_contra! hu
        have := Nat.mul_le_mul h₀.le hu
        omega
      omega
    have h₂ : 53<q := by
      by_contra! hu
      have := Nat.mul_le_mul (show p≤53 by omega) hu
      omega
    omega
  by_cases h : 12000≤p*r
  · exact ⟨1,by decide,by omega,by nlinarith⟩
  let k := 12000/(p*r)+1
  have h₀ := Nat.mul_pos hp hr
  have h₅ := Nat.div_mul_le_self 12000 (p*r)
  have h₂ := Nat.mod_add_div 12000 (p*r)
  rw [mul_comm (p*r)] at h₂
  have h₃ := Nat.mod_lt 12000 h₀
  have h₄ : 12000 ≤ k*(p*r) ∧ k*(p*r) ≤ 24000 := by
    unfold k
    rw [add_mul,one_mul]
    omega
  refine ⟨k,Nat.succ_pos _,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=p*r)
    rw [mul_assoc]
    rw [show q*(p*r)=p*q*r by ring]
    have := Nat.mul_le_mul h₁.2.1 h₄.2
    omega
  rw [show p*(4*k)*r = 4*(k*(p*r)) by ring]
  omega

end A211384GrowthTriple
#print axioms A211384GrowthTriple.ratio_ok
#print axioms A211384GrowthTriple.ratio_scale
