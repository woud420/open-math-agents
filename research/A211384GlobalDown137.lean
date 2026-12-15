import A211384GlobalOdd131

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxRecDepth 48000
set_option maxHeartbeats 50000000

def S137 : List ℕ :=
  [137,1781,2603,3151,8083,13837,14111,15481,816383,1397537,1453433]

def P137 : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
    101,103,107,109,113,127,131,137]

def D137 : List ℕ :=
  [3,11,71,83,107,131,247,299,437,685,767,959,1121,1313,1339,1357,1469,1919,
    1957,2329,2369,2599,3973,4247,5069,5617,5891,6077,6439,7261,8357,9179,10001,
    10403,10823,11413,11639,12193,12769,13289,14933,17399,18769,23153,49457,72473,
    294139,318251,476897,601859,913379,1030301,1092727]

private theorem prime137 : ∀ i : Fin 138, i.val.Prime → ¬2∣i.val → i.val∈P137 := by decide +kernel
private theorem cls137 : closed P137 S137 D137=true := by decide +kernel
private theorem cut137 : checks 1 6 D137=true := by decide +kernel
private theorem bound137 : (S137.all fun x => x≤1453433)=true := by decide +kernel

theorem down137 {m : ℕ} (hl : 5000000≤m) (ho : ¬2∣m) (hs : Smooth 137 m)
    (hg : (a m).Coprime 6) : Smooth 131 m := by
  intro p hp hd
  have he := hs p hp hd
  have h : p≤131 ∨ p=137 := by
    have h₀ : ∀ i : Fin 138, i.val.Prime → i.val≤131 ∨ i.val=137 := by decide +kernel
    exact h₀ ⟨p,by omega⟩ hp
  refine h.resolve_right ?_
  rintro rfl
  obtain ⟨t,ht⟩ := hd
  have hv : t∣m := by rw [ht];exact dvd_mul_left ..
  have h₁ := smooth_bound prime137 cls137 cut137 bound137 (by decide : 137∈S137)
    (by omega : 0<t) (fun h => ho (h.trans hv)) (hs.of_dvd hv)
    (by rwa [one_mul,←ht])
  omega

#print axioms down137

end A211384GreedyTable.Fifth
