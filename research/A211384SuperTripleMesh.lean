import A211384SuperTripleCard

/-!
# Two meshes of smooth numbers on a triple interval
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Seven

def LeftMesh (p : ℕ) :=
  ∃ A x, Smooth A ∧ Smooth x ∧ ¬2∣x ∧ p<A ∧ 10*A<7*x ∧ 5*x≤9*p

def RightMesh (q : ℕ) :=
  ∃ y v, Smooth y ∧ Smooth v ∧ q<5*y ∧ q<7*v ∧ 9*(5*y)<10*q ∧ 9*(7*v)<10*q

theorem left_step (h : LeftMesh (p/3)) : LeftMesh p := by
  obtain ⟨A,x,ha,hx,ho,hl,hr,hu⟩ := h
  exact ⟨3*A,3*x,smooth_mul three ha,smooth_mul three hx,by omega,by omega,by omega,by omega⟩

theorem right_step (h : RightMesh (q/3)) : RightMesh q := by
  obtain ⟨y,v,hy,hv,hl,hr,hu,hw⟩ := h
  exact ⟨3*y,3*v,smooth_mul three hy,smooth_mul three hv,by omega,by omega,by omega,by omega⟩

def lm : List (ℕ × ℕ) :=
  [(256,375),(280,405),(300,441),(360,525),(392,567),(432,625),(450,675),
   (504,729),(512,735),(600,875),(648,945),(720,1029),(784,1125)]

def rm : List (ℕ × ℕ) :=
  [(56,40),(60,42),(64,45),(64,49),(70,50),(75,54),(81,56),(84,60),
   (90,64),(98,70),(108,75),(112,81),(120,84),(128,90),(135,98),(147,105),(162,112)]

theorem left_mesh (hp : 253≤p) : LeftMesh p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases h : 759≤p
    · exact left_step (ih (p/3) (by omega) (by omega))
    have h₀ : ∀ i : Fin 759, 253≤ i.val → ∃ u ∈ lm,
        supported u.1 ∧ supported u.2 ∧ ¬2∣u.2 ∧ i.val<u.1 ∧
        10*u.1<7*u.2 ∧ 5*u.2≤9*i.val := by decide +kernel
    obtain ⟨⟨A,x⟩,_,ha,hx,ho,hl,hr,hu⟩ := h₀ ⟨p,by omega⟩ hp
    exact ⟨A,x,smooth ha,smooth hx,ho,hl,hr,hu⟩

theorem right_mesh (hq : 253≤q) : RightMesh q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases h : 759≤q
    · exact right_step (ih (q/3) (by omega) (by omega))
    have h₀ : ∀ i : Fin 759, 253≤ i.val → ∃ u ∈ rm,
        supported u.1 ∧ supported u.2 ∧ i.val<5*u.1 ∧ i.val<7*u.2 ∧
        9*(5*u.1)<10*i.val ∧ 9*(7*u.2)<10*i.val := by decide +kernel
    obtain ⟨⟨y,v⟩,_,hy,hv,hl,hr,hu,hw⟩ := h₀ ⟨q,by omega⟩ hq
    exact ⟨y,v,smooth hy,smooth hv,hl,hr,hu,hw⟩

end Seven

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Seven.left_mesh
#print axioms SuperGrowth.Triple.Seven.right_mesh
