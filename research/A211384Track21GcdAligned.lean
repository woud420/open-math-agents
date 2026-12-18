import A211384Track21GcdExact
import A211384Aligned20Cross

/-!
# All prime pairs at the common predecessor have coprime final quotients
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem scale_factor (x y : ℕ) (ht : 0<t) :
    mult (x*y) t = mult x (y*t)*mult y t := by
  apply Nat.eq_of_mul_eq_mul_right (pos _ ht)
  rw [mul_assoc,←mult_eq,←mult_eq,←mult_eq,mul_assoc]

theorem grid_top (hl₀ : 0<l) (f : Aligned.Grid l t V B) (ht : 0<t)
    (hl : r*x=l) (hk : s*y=l+1) :
    mult r (s*(x*(y*t)))*mult x ((l+1)*t)=V ∧
    mult s (r*(x*(y*t)))*mult y (l*t)=V+1 := by
  constructor
  · rw [show s*(x*(y*t))=x*((l+1)*t) by rw [←hk];ring,
      ←scale_factor r x (Nat.mul_pos (Nat.succ_pos _) ht),hl,f.across]
  rw [show r*(x*(y*t))=y*(l*t) by rw [←hl];ring,
    ←scale_factor s y (Nat.mul_pos hl₀ ht),hk,f.back]

theorem grid_top_one (hl₀ : 0<l) (f : Aligned.Grid l t V B) (ht : 0<t)
    (hl : r*x=l) (hk : s*y=l+1) :
    upperG r s (x*(y*t))=1 := by
  obtain ⟨hv,hw⟩ := grid_top hl₀ f ht hl hk
  have h₀ : upperG r s (x*(y*t))∣V := by
    rw [←hv]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
  have h₁ : upperG r s (x*(y*t))∣V+1 := by
    rw [←hw]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h₀).mp h₁)

theorem grid_top_exact (hl₀ : 0<l) (f : Aligned.Grid l t V B) (ht : 0<t)
    (hr : r.Prime) (hs : s.Prime) (hl : r*x=l) (hk : s*y=l+1) :
    a (l*(l+1)*t)=M (l*(l+1)*t) ∧ pairCarry r s (x*(y*t))=1 ∧
    a (l*(l+1)*t)=pairBase r s (x*(y*t)) := by
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hy := Nat.pos_of_mul_pos_left (by omega : 0<s*y)
  have hz := Nat.mul_pos hx (Nat.mul_pos hy ht)
  have hu := grid_top_one hl₀ f ht hl hk
  have hc := upperG_decomposition hr hs hz
  rw [hu] at hc
  have h₀ : pairCarry r s (x*(y*t))=1 := Nat.eq_one_of_dvd_one ⟨_,hc⟩
  have h₁ := upperG_eq hr.pos hs.pos hz
  rw [hu,one_mul] at h₁
  rw [show l*(l+1)*t=r*s*(x*(y*t)) by rw [←hk,←hl];ring,pair_modulus hr hs hz,h₀,mul_one,h₁]
  exact ⟨rfl,rfl,rfl⟩

end A211384Track20
#print axioms A211384Track20.grid_top_one
#print axioms A211384Track20.grid_top_exact
