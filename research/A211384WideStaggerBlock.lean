import A211384WideStagger
import A211384WideTangent

/-!
# A second comparison inside a short half-index interval

The equal-slope case bounds the entire span, so we can test that
interval at the doubled rough cofactor as well.
-/

namespace A211384Wide
open Finset A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 5000

def QuarterCost (u Z W : ℕ) : Prop :=
  a (u-1)≤W ∨ a (2*u)≤(a u+1)*W ∨ a (u-1)^2<a (2*u)*Z

theorem inside {u Z W : ℕ} (hu : 3≤u)
    (h₀ : a (2*u)≤a (2*u-2)+W)
    (h₁ : u.properDivisors.lcm a ≤ Z) : QuarterCost u Z W := by
  have h₂ : 2*(u-1)=2*u-2 := by omega
  rw [←h₂] at h₀
  exact (quotient_cost (t:=u) (i:=u-1) (k:=2) (by decide)
    (by omega) (by omega) le_rfl le_rfl le_rfl h₀).imp_right
    (Or.imp_right (fun h => h.trans_le (Nat.mul_le_mul_left _ h₁)))

theorem rough_bound {p u : ℕ} (hp : 2^1330≤p) (hu : 0<u) (hu' : u≤p^2)
    (h : roughBelow p u) :
    ∃ y, 0<y ∧ y^1400<p^2799 ∧ u.properDivisors.lcm a ≤ a y^2800 := by
  have h₀ (q : ℕ) (hq : q∈u.primeFactors) : p/8<q^1326 := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact lt_of_not_ge (fun he => h q hpr he hd)
  obtain ⟨y,hy,hy',h₁⟩ := rough_tail hp hu hu' (subset_refl _) h₀
  have h₂ : 0<∏ q∈u.primeFactors,a (u/q) := by
    apply prod_pos
    intro q hq
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact pos _ (Nat.div_pos (Nat.le_of_dvd hu hd) hpr.pos)
  have h₃ := Nat.le_of_dvd h₂ (lcm_dvd_of_cofactors (fun q hq => dvd_prod_of_mem _ hq) hu)
  exact ⟨y,hy,hy',h₃.trans h₁⟩

theorem stagger_block {p : ℕ} (hp : 2^1330≤p) :
    ∃ u v y : ℕ, 0<v ∧ 2*u=3*v+1 ∧ lower p≤2*u-2 ∧ 2*u+1≤half p ∧
      0<y ∧ y^1400<p^2799 ∧
      a (2*u-1) ≤ a (2*u-2)+a v*a y^2800 ∧
      a (2*u+1) ≤ a (2*u)+a y^2800 ∧
      a (2*u+1)-a (2*u-2) ≤ 3*a u*a y^2800 ∧ u.properDivisors.lcm a ≤ a y^2800 := by
  obtain ⟨h₀,_,_,_,h₁⟩ := bounds (show 100≤p by omega)
  obtain ⟨u,v,hv,he,hl,hh,hr,hr₁,hr₂⟩ := stagger_site hp
  obtain ⟨r,hr₀,hr',h₂⟩ := prime_rough_jump hp Nat.prime_three hv (by omega) (by omega) hr₁
  obtain ⟨s,hs,hs',h₃⟩ := outer_jump hp (show 3≤2*u+1 by omega) (by omega) hr₂
  obtain ⟨q,hq,hq',h₄⟩ := prime_rough_jump hp Nat.prime_two (by omega) (by omega) (by omega) hr
  obtain ⟨t,ht,ht',h₅⟩ := rough_bound hp (by omega) (by omega) hr
  let y := max (max r s) (max q t)
  have hy : 0<y := by unfold y; omega
  have hy' : y^1400<p^2799 := by
    have h' : y=r ∨ y=s ∨ y=q ∨ y=t := by unfold y; omega
    rcases h' with h|h|h|h
    · exact (congrArg (·^1400) h).trans_lt hr'
    · exact (congrArg (·^1400) h).trans_lt hs'
    · exact (congrArg (·^1400) h).trans_lt hq'
    exact (congrArg (·^1400) h).trans_lt ht'
  have hZ (s : ℕ) (h : s≤y) : a s^2800≤a y^2800 :=
    Nat.pow_le_pow_left (SuperGrowth.increasing.monotone h) _
  have h₆ := h₂.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hZ r (by unfold y;omega))) _)
  have h₇ := h₃.trans (Nat.add_le_add_left (hZ s (by unfold y;omega)) _)
  have h₈ := h₄.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hZ q (by unfold y;omega))) _)
  have h₉ := h₅.trans (hZ t (by unfold y;omega))
  rw [show 3*v=2*u-1 by omega,Nat.sub_sub,show (1:ℕ)+1=2 by rfl] at h₆
  rw [Nat.add_sub_cancel] at h₇
  refine ⟨u,v,y,hv,he,hl,hh,hy,hy',h₆,h₇,?_,h₉⟩
  have h₁₀ := Nat.le_mul_of_pos_left (a y^2800) (pos u (by omega))
  have h₁₁ := Nat.mul_le_mul_right (a y^2800) (SuperGrowth.increasing.monotone (show v≤u by omega))
  rw [mul_assoc 3]
  omega

#print axioms stagger_block
end A211384Wide
