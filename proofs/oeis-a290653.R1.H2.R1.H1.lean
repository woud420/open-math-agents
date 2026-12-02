import OMAReductions.R_oeis_a290653_R1_H2_R1

/-!
# Small perfect equilateral triangle dissections

For a nontrivial dissection, each outer vertex belongs to its own corner tile.
Each such tile is a positive homothetic copy of the original triangle. Their
barycentric inequalities leave an uncovered point when only three tiles are
available. Perfectness forces distinct corner scales and leaves gaps on at
least two outer sides. One additional triangle cannot fill both gaps.
The polygon left by the corner tiles has at least five extreme points, while
a convex union of two triangles has at most four.
With three remaining tiles, five extreme points force a triangular ear. The other two tiles
share a whole side, and attaching the ear gives two translated tiles.
-/

open Set OMA.S_oeis_a290653
namespace TriangleLower

private theorem affine_weighted (f : Plane →ᵃ[ℝ] ℝ) (x y : Plane) {a b : ℝ}
    (h : a + b = 1) : f (a • x + b • y) = a * f x + b * f y := by
  have he := f.apply_lineMap x y b
  simpa [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] using he

/-- A supporting line meeting the generators only at a specified point meets their hull there too. -/
theorem supporting_point (f : Plane →ᵃ[ℝ] ℝ) (w : Fin 3 → Plane) (p : Plane)
    (h : ∀ i, 0 ≤ f (w i) ∧ (f (w i) = 0 → w i = p)) :
    ∀ x ∈ convexHull ℝ (range w), f x = 0 → x = p := by
  let C : Set Plane := {x | 0 ≤ f x ∧ (f x = 0 → x = p)}
  have hc : Convex ℝ C := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy a b ha hb hab
    change 0 ≤ f x ∧ _ at hx
    change 0 ≤ f y ∧ _ at hy
    change 0 ≤ f (a • x + b • y) ∧ _
    have he := affine_weighted f x y hab
    refine ⟨by rw [he]; exact add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1), ?_⟩
    intro hz
    have hx0 : f x = 0 := by
      by_contra! nh
      have hp := mul_pos ha (lt_of_le_of_ne hx.1 (Ne.symm nh))
      nlinarith [mul_nonneg hb.le hy.1]
    have hy0 : f y = 0 := by
      by_contra! nh
      have hp := mul_pos hb (lt_of_le_of_ne hy.1 (Ne.symm nh))
      nlinarith [mul_nonneg ha.le hx.1]
    rw [hx.2 hx0, hy.2 hy0, ← add_smul, hab, one_smul]
  have hh : convexHull ℝ (range w) ⊆ C := convexHull_min (by rintro _ ⟨i,rfl⟩; exact h i) hc
  exact fun x hx => (hh hx).2

/-- Two distinct points of contact with a supporting line force two generating vertices onto it. -/
theorem two_generators_on_face (f : Plane →ᵃ[ℝ] ℝ) (w : Fin 3 → Plane)
    (h : ∀ i, 0 ≤ f (w i)) {x y : Plane} (hx : x ∈ convexHull ℝ (range w))
    (hy : y ∈ convexHull ℝ (range w)) (hfx : f x = 0) (hfy : f y = 0) (hxy : x ≠ y) :
    ∃ i j, i ≠ j ∧ f (w i) = 0 ∧ f (w j) = 0 := by
  by_contra! hs
  by_cases he : ∃ i, f (w i) = 0
  · obtain ⟨i, hi⟩ := he
    have hun (j) (hj : f (w j) = 0) : w j = w i := by
      by_contra! hne
      exact hs i j (fun heq => hne (heq ▸ rfl)) hi hj
    have hh := supporting_point f w (w i) (fun j => ⟨h j, hun j⟩)
    exact hxy ((hh x hx hfx).trans (hh y hy hfy).symm)
  · have hh := supporting_point f w (w 0) (fun j => ⟨h j, fun hj => (he ⟨j,hj⟩).elim⟩)
    exact hxy ((hh x hx hfx).trans (hh y hy hfy).symm)

/-- Two nontrivial side-contacts with a triangle force a vertex at the intersection of their lines. -/
theorem common_vertex_of_two_contacts (w : Fin 3 → Plane) (f g : Plane →ᵃ[ℝ] ℝ)
    (hf : ∀ i, 0 ≤ f (w i)) (hg : ∀ i, 0 ≤ g (w i))
    (cf : ∃ x ∈ convexHull ℝ (range w), ∃ y ∈ convexHull ℝ (range w),
      f x = 0 ∧ f y = 0 ∧ x ≠ y)
    (cg : ∃ x ∈ convexHull ℝ (range w), ∃ y ∈ convexHull ℝ (range w),
      g x = 0 ∧ g y = 0 ∧ x ≠ y) :
    ∃ i : Fin 3, f (w i) = 0 ∧ g (w i) = 0 := by
  obtain ⟨x,hx,y,hy,hfx,hfy,hxy⟩ := cf
  obtain ⟨x',hx',y',hy',hgx,hgy,hxy'⟩ := cg
  obtain ⟨i,j,hij,hi,hj⟩ := two_generators_on_face f w hf hx hy hfx hfy hxy
  obtain ⟨u,v,huv,hu,hv⟩ := two_generators_on_face g w hg hx' hy' hgx hgy hxy'
  have h : i = u ∨ i = v ∨ j = u ∨ j = v := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨i,hi,hu⟩
  · exact ⟨i,hi,hv⟩
  · exact ⟨j,hj,hu⟩
  · exact ⟨j,hj,hv⟩
end TriangleLower

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

private theorem coord_hom (b : AffineBasis (Fin 3) ℝ Plane) (i j : Fin 3) (r : ℝ) (p : Plane) :
    b.coord j (homothety (b i) r p) =
      (1-r) * (if j = i then 1 else 0) + r * b.coord j p := by
  rw [homothety_eq_lineMap, apply_lineMap, lineMap_apply_ring, b.coord_apply]

theorem corner_lower (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3)
    {t : ℝ} (ht : 0 ≤ t) {p : Plane}
    (hp : p ∈ homothety (b i) t '' convexHull ℝ (range b)) :
    1 - t ≤ b.coord i p := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [b.convexHull_eq_nonneg_coord] at hx
  simpa [coord_hom] using (le_add_of_nonneg_right (mul_nonneg ht (hx i)) :
    1 - t ≤ 1 - t + t * b.coord i x)

theorem corner_interior (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3)
    {t : ℝ} (ht : 0 < t) {p : Plane}
    (hp : ∀ j, (if j = i then 1 - t else 0) < b.coord j p) :
    p ∈ interior (homothety (b i) t '' convexHull ℝ (range b)) := by
  apply (homothety_isOpenMap (b i) t ht.ne').image_interior_subset
  refine ⟨homothety (b i) t⁻¹ p, ?_, ?_⟩
  · rw [b.interior_convexHull]
    intro j
    rw [coord_hom]
    have h := hp j
    by_cases hj : j = i
    · simp [hj] at h ⊢
      rw [inv_mul_eq_div]
      apply (mul_lt_mul_iff_of_pos_right ht).mp
      field_simp
      linarith
    · simpa [hj, ht] using mul_pos (inv_pos.mpr ht) (by simpa [hj] using h)
  · simp [← homothety_mul_apply, ht.ne']

theorem corner_pair (b : AffineBasis (Fin 3) ℝ Plane) (i j : Fin 3) (_hij : i ≠ j)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (ha' : a ≤ 1) (hc' : c ≤ 1)
    (hd : Disjoint (interior (homothety (b i) a '' convexHull ℝ (range b)))
      (interior (homothety (b j) c '' convexHull ℝ (range b)))) : a + c ≤ 1 := by
  by_contra! hn
  let g := (a+c-1)/3
  have hg : 0 < g := by dsimp [g]; linarith
  let w (k : Fin 3) := g + (if k = i then 1-a else 0) + (if k = j then 1-c else 0)
  have hw : ∑ k, w k = 1 := by
    simp [w, Finset.sum_add_distrib, g]
    ring
  let p := Finset.univ.affineCombination ℝ b w
  have eqw (k : Fin 3) : b.coord k p = w k :=
    b.coord_apply_combination_of_mem (Finset.mem_univ _) hw
  apply (Set.disjoint_left.mp hd) (a := p)
  · apply corner_interior b i ha
    intro k
    rw [eqw]
    dsimp [w]
    split_ifs <;> linarith
  · apply corner_interior b j hc
    intro k
    rw [eqw]
    dsimp [w]
    split_ifs <;> linarith

/-- The three corner homotheties of a nondegenerate planar triangle cannot form a dissection. -/
theorem three_corners_impossible (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i ≤ 1)
    (cov : convexHull ℝ (range b) ⊆ ⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint
      (interior (homothety (b i) (t i) '' convexHull ℝ (range b)))
      (interior (homothety (b j) (t j) '' convexHull ℝ (range b)))) : False := by
  have pair (i j : Fin 3) (h : i ≠ j) : t i + t j ≤ 1 :=
    corner_pair b i j h (ht i) (ht j) (h1 i) (h1 j) (dis i j h)
  have ab := pair 0 1 (by decide)
  have bc := pair 1 2 (by decide)
  have ca := pair 2 0 (by decide)
  let total := ∑ k, (1 - t k)
  have htotal : 1 < total := by dsimp [total]; rw [Fin.sum_univ_three]; linarith
  have small (i : Fin 3) : t i < 1 := by
    fin_cases i <;> dsimp <;> linarith [ht 0, ht 1, ht 2]
  let w (k : Fin 3) := (1-t k) / total
  have hw : ∑ k, w k = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self (by linarith : total ≠ 0)
  let p := Finset.univ.affineCombination ℝ b w
  have eqw (k : Fin 3) : b.coord k p = w k :=
    b.coord_apply_combination_of_mem (Finset.mem_univ _) hw
  have hp : p ∈ convexHull ℝ (range b) := by
    rw [b.convexHull_eq_nonneg_coord]
    intro k
    rw [eqw]
    exact div_nonneg (by linarith [small k]) (by linarith)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cov hp)
  have hl := corner_lower b i (ht i).le hi
  rw [eqw] at hl
  exact (not_le_of_gt (div_lt_self (by linarith [small i]) htotal)) hl

end TriLower

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- Along an incompletely covered side, the fourth tile has a nontrivial interval of contact. -/
private theorem fourth_contact (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (K : Set Plane)
    (cov : convexHull ℝ (range b) ⊆ (⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b)) ∪ K)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hgap : t j + t k < 1) :
    ∃ x ∈ K, ∃ y ∈ K, b.coord i x = 0 ∧ b.coord i y = 0 ∧ x ≠ y := by
  let p (s : ℝ) := lineMap (b j) (b k) s
  have c (n : Fin 3) (s : ℝ) : b.coord n (p s) =
      (1-s) * (if n = j then 1 else 0) + s * (if n = k then 1 else 0) := by
    simp [p, apply_lineMap, lineMap_apply_ring, b.coord_apply]
  have hs (s : ℝ) (hl : t j < s) (hr : s < 1-t k) : p s ∈ K := by
    have nh (n : Fin 3) : b.coord n (p s) < 1 - t n := by
      rw [c]
      by_cases hj : n = j
      · subst n
        simp [hjk]
        linarith
      by_cases hk : n = k
      · subst n
        simp [Ne.symm hjk]
        linarith
      simpa [hj,hk] using (sub_pos.mpr (h1 n))
    have hx : p s ∈ convexHull ℝ (range b) := by
      rw [b.convexHull_eq_nonneg_coord]
      intro n
      rw [c]
      have hs0 := ht j
      have hs1 := ht k
      split_ifs <;> linarith
    rcases cov hx with hin | hin
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hin
      exact ((nh n).not_ge (corner_lower b n (ht n).le hn)).elim
    · exact hin
  let l := (2*t j + (1-t k))/3
  let r := (t j + 2*(1-t k))/3
  have hl : t j < l := by dsimp [l]; linarith
  have hlr : l < r := by dsimp [l,r]; linarith
  have hr : r < 1-t k := by dsimp [r]; linarith
  refine ⟨p l, hs _ hl (hlr.trans hr), p r, hs _ (hl.trans hlr) hr, ?_, ?_, ?_⟩
  · simp [c, hij, hik]
  · simp [c, hij, hik]
  · intro h
    have he := congrArg (b.coord k) h
    simp [c, Ne.symm hjk] at he
    linarith

/-- A point with two vanishing barycentric coordinates is one of the three vertices. -/
theorem vertex_of_two_zeros (b : AffineBasis (Fin 3) ℝ Plane) (p : Plane)
    {i j : Fin 3} (hij : i ≠ j) (hi : b.coord i p = 0) (hj : b.coord j p = 0) :
    ∃ k, p = b k := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  have hn (n : Fin 3) (hnk : n ≠ k) : b.coord n p = 0 := by
    have h : n = i ∨ n = j := by omega
    rcases h with rfl | rfl
    · exact hi
    · exact hj
  have hs := b.sum_coord_apply_eq_one p
  rw [Finset.sum_eq_single k (fun n _ h => hn n h) (by simp)] at hs
  refine ⟨k, b.ext_elem ?_⟩
  intro n
  rw [b.coord_apply]
  by_cases h : n = k
  · simpa [h] using hs
  · simpa [h] using hn n h

/-- A fourth triangle cannot cover both boundary gaps of three unequal corner triangles. -/
theorem four_corners_impossible (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i ≤ 1) (hinj : Function.Injective t)
    (w : Fin 3 → Plane) (hsub : convexHull ℝ (range w) ⊆ convexHull ℝ (range b))
    (hmiss : ∀ i, b i ∉ convexHull ℝ (range w))
    (cov : convexHull ℝ (range b) ⊆ (⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b))
      ∪ convexHull ℝ (range w))
    (dis : ∀ i j, i ≠ j → Disjoint
      (interior (homothety (b i) (t i) '' convexHull ℝ (range b)))
      (interior (homothety (b j) (t j) '' convexHull ℝ (range b)))) : False := by
  have pair (i j : Fin 3) (h : i ≠ j) : t i + t j ≤ 1 :=
    corner_pair b i j h (ht i) (ht j) (h1 i) (h1 j) (dis i j h)
  have ab := pair 0 1 (by decide)
  have bc := pair 1 2 (by decide)
  have ca := pair 2 0 (by decide)
  have small (i : Fin 3) : t i < 1 := by
    fin_cases i <;> dsimp <;> linarith [ht 0, ht 1, ht 2]
  let contact (i : Fin 3) := ∃ x ∈ convexHull ℝ (range w), ∃ y ∈ convexHull ℝ (range w),
    b.coord i x = 0 ∧ b.coord i y = 0 ∧ x ≠ y
  have wg (i : Fin 3) : w i ∈ convexHull ℝ (range w) :=
    subset_convexHull ℝ _ (mem_range_self i)
  have nn (i j : Fin 3) : 0 ≤ b.coord i (w j) := by
    have hh := hsub (wg j)
    rw [b.convexHull_eq_nonneg_coord] at hh
    exact hh i
  have impossible {i j : Fin 3} (h : i ≠ j) (c : contact i) (d : contact j) : False := by
    obtain ⟨n,hn,hn'⟩ := TriangleLower.common_vertex_of_two_contacts w _ _ (nn i) (nn j) c d
    obtain ⟨k,hk⟩ := vertex_of_two_zeros b _ h hn hn'
    exact hmiss k (hk ▸ wg n)
  have gaps {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (h : t j + t k < 1) : contact i :=
    fourth_contact b t ht small _ cov hij hik hjk h
  have g0 := gaps (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
  have g1 := gaps (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide)
  have g2 := gaps (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)
  have ne01 := hinj.ne (show (0 : Fin 3) ≠ 1 by decide)
  have ne12 := hinj.ne (show (1 : Fin 3) ≠ 2 by decide)
  have ne20 := hinj.ne (show (2 : Fin 3) ≠ 0 by decide)
  by_cases g : t 0 + t 1 < 1
  · by_cases g' : t 1 + t 2 < 1
    · exact impossible (by decide : (2 : Fin 3) ≠ 0) (g2 g) (g0 g')
    · apply impossible (by decide : (2 : Fin 3) ≠ 1) (g2 g) (g1 ?_)
      by_contra! h; exact ne01 (by linarith)
  · have g' : t 1 + t 2 < 1 := by by_contra! h; exact ne20 (by linarith)
    have g'' : t 2 + t 0 < 1 := by by_contra! h; exact ne12 (by linarith)
    exact impossible (by decide : (0 : Fin 3) ≠ 1) (g0 g') (g1 g'')

end TriLower

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

def triangleBasis {A B C : Plane} (h : AffineIndependent ℝ ![A,B,C]) : AffineBasis (Fin 3) ℝ Plane :=
  ⟨![A,B,C], h, h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])⟩

@[simp] theorem triangleBasis_apply {A B C : Plane} (h : AffineIndependent ℝ ![A,B,C]) (i : Fin 3) :
    triangleBasis h i = ![A,B,C] i := rfl

@[simp] theorem triangleBasis_range {A B C : Plane} (h : AffineIndependent ℝ ![A,B,C]) :
    range (triangleBasis h) = {A,B,C} := by
  change range ![A,B,C] = _
  simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]

theorem corner_image (A B C : Plane) (t : ℝ) :
    homothety A t '' convexHull ℝ {A,B,C} = convexHull ℝ {A,A+t • (B-A),A+t • (C-A)} := by
  rw [AffineMap.image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton, AffineMap.homothety_apply_same]
  congr 1
  change {A, t • (B-A) + A, t • (C-A) + A} = _
  simp only [add_comm A]

end TriLower

open OMA.S_oeis_a290653
namespace TriLower

/-- Barycentric coordinates relative to the first vertex. -/
theorem mem_triangle {A B C X : Plane} :
    X ∈ convexHull ℝ {A, B, C} ↔ ∃ x y : ℝ,
      0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ X = A + (x • (B-A) + y • (C-A)) := by
  let F : Set Plane := {p | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧
    p = A + (x • (B-A) + y • (C-A))}
  constructor
  · apply convexHull_min (t := F)
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0,0,by norm_num,by norm_num,by norm_num,by simp⟩
      · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by simp⟩
      · exact ⟨0,1,by norm_num,by norm_num,by norm_num,by simp⟩
    · intro p hp q hq s t hs ht hst
      obtain ⟨x,y,hx,hy,hxy,rfl⟩ := hp
      obtain ⟨z,w,hz,hw,hzw,rfl⟩ := hq
      refine ⟨s*x+t*z,s*y+t*w,by positivity,by positivity,?_,?_⟩
      · linarith [mul_le_mul_of_nonneg_left hxy hs, mul_le_mul_of_nonneg_left hzw ht]
      · rw [show t = 1-s by linarith]
        module
  · rintro ⟨x,y,hx,hy,hxy,rfl⟩
    apply mem_convexHull_of_exists_fintype ![1-x-y, x, y] ![A, B, C]
    · intro i
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp
    · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.sum_univ_zero, add_zero]
      module

end TriLower

open OMA.S_oeis_a290653
open scoped RealInnerProductSpace
namespace TriLower

/-- Two equally long rays that make 60 degrees inside a 60-degree sector
must be its two boundary rays. In oblique coordinates the norm form is x²+xy+y². -/
private theorem boundary_rays {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hp : 0 < x^2 + x*y + y^2)
    (hn : z^2 + z*w + w^2 = x^2 + x*y + y^2)
    (hi : 2*x*z+x*w+y*z+2*y*w = x^2+x*y+y^2) :
    (y = 0 ∧ z = 0 ∧ w = x) ∨ (x = 0 ∧ w = 0 ∧ z = y) := by
  let Q := x^2 + x*y + y^2
  have h : 3*Q*(w+x)*(w-x-y) = 0 := by
    dsimp [Q]
    linear_combination (2*x+y)^2 * hn -
      ((2*x+y)*z+(x-y)*w+(x^2+x*y+y^2)) * hi
  have hQ : 0 < Q := hp
  rcases mul_eq_zero.mp h with hm | hm
  · have h' : w+x = 0 := (mul_eq_zero.mp hm).resolve_left (by positivity)
    have X : x = 0 := by linarith
    have W : w = 0 := by linarith
    subst x; subst w
    exact Or.inr ⟨rfl,rfl,by nlinarith⟩
  · have W : w = x+y := by linarith
    rw [W] at hi
    have hsum : (2*x+y)*(z+y) = 0 := by linarith only [hi]
    have hpos : 0 < 2*x+y := by
      by_contra! hneg
      have X : x = 0 := by linarith
      have Y : y = 0 := by linarith
      simp [X,Y] at hp
    have ZY : z+y=0 := (mul_eq_zero.mp hsum).resolve_left (ne_of_gt hpos)
    exact Or.inl ⟨by linarith,by linarith,by linarith⟩

private theorem gram {A B C : Plane} {L : ℝ}
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L) :
    inner ℝ (B-A) (B-A) = L^2 ∧ inner ℝ (C-A) (C-A) = L^2 ∧ 2*inner ℝ (B-A) (C-A) = L^2 := by
  have hb : inner ℝ (B-A) (B-A) = L^2 := by rw [real_inner_self_eq_norm_sq, ← dist_eq_norm,
    dist_comm B A, hAB]
  have hc : inner ℝ (C-A) (C-A) = L^2 := by rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hCA]
  have hbc : inner ℝ ((B-A)-(C-A)) ((B-A)-(C-A)) = L^2 := by
    rw [show (B-A)-(C-A) = B-C by abel, real_inner_self_eq_norm_sq, ← dist_eq_norm,hBC]
  generalize B-A = U at hb hbc ⊢
  generalize C-A = V at hc hbc ⊢
  have rev : inner ℝ V U = inner ℝ U V := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, hb, hc, rev] at hbc
  exact ⟨hb,hc,by linarith⟩

theorem incident_shape {A B C P R : Plane} {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hAP : dist A P = s) (hPR : dist P R = s) (hRA : dist R A = s)
    (hP : P ∈ convexHull ℝ {A,B,C}) (hR : R ∈ convexHull ℝ {A,B,C}) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      convexHull ℝ {A,P,R} = convexHull ℝ {A,A+t • (B-A),A+t • (C-A)} := by
  obtain ⟨x,y,hx,hy,hxy,eqP⟩ := mem_triangle.mp hP
  obtain ⟨z,w,hz,hw,hzw,eqR⟩ := mem_triangle.mp hR
  obtain ⟨hb,hc,hbc⟩ := gram hAB hBC hCA
  obtain ⟨hp,hr,hpr⟩ := gram hAP hPR hRA
  have hP' : P-A = x • (B-A) + y • (C-A) := by rw [eqP]; abel
  have hR' : R-A = z • (B-A) + w • (C-A) := by rw [eqR]; abel
  have hbc' : inner ℝ (B-A) (C-A) = L^2 / 2 := by linarith
  have hcb' : inner ℝ (C-A) (B-A) = L^2 / 2 := (real_inner_comm _ _).trans hbc'
  simp only [hP',hR',inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hb,hc,hcb',hbc'] at hp hr hpr
  have hxn : (x^2+x*y+y^2)*L^2 = s^2 := by linarith only [hp]
  have hzn : (z^2+z*w+w^2)*L^2 = s^2 := by linarith only [hr]
  have hdot : (2*x*z+x*w+y*z+2*y*w)*L^2 = s^2 := by linarith only [hpr]
  have hpos : 0 < x^2+x*y+y^2 := by
    exact pos_of_mul_pos_left (hxn.symm ▸ sq_pos_of_pos hs) (sq_nonneg L)
  rcases boundary_rays hx hy hz hw hpos
      ((mul_right_cancel₀ (by positivity : L^2 ≠ 0)) (hzn.trans hxn.symm))
      ((mul_right_cancel₀ (by positivity : L^2 ≠ 0)) (hdot.trans hxn.symm)) with h | h
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨w, by nlinarith only [hw,hpos], by linarith, by simp [eqP,eqR]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨z, by nlinarith only [hz,hpos], by linarith, by
      simp only [eqP,eqR,zero_smul,zero_add,add_zero]
      congr 1
      ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto⟩

end TriLower

open Set Metric OMA.S_oeis_a290653

namespace TriLower

theorem dist_le_side {L : ℝ} {A B C x y : Plane} (hL : 0 ≤ L)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hx : x ∈ convexHull ℝ {A, B, C}) (hy : y ∈ convexHull ℝ {A, B, C}) :
    dist x y ≤ L := by
  obtain ⟨u,hu,v,hv,h⟩ := convexHull_exists_dist_ge2 hx hy
  apply h.trans
  simp only [mem_insert_iff, mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact hAB.le | exact hBC.le | exact hCA.le | simpa [dist_comm] using hAB.le |
      simpa [dist_comm] using hBC.le | simpa [dist_comm] using hCA.le | simpa using hL

private theorem endpoint_in_generators {L : ℝ} {x y : Plane} {U : Set Plane}
    (hL : L ≠ 0) (h : convexHull ℝ U ⊆ closedBall y L) (hx : x ∈ convexHull ℝ U)
    (hd : dist x y = L) : x ∈ U := by
  have he : x ∈ (closedBall y L).extremePoints ℝ :=
    StrictConvexSpace.sphere_subset_extremePoints_closedBall y hL hd
  exact extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset h ⟨hx,he⟩)

theorem corner_of_full_distance {L : ℝ} {A B C x y : Plane} (hL : 0 < L)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hx : x ∈ convexHull ℝ {A,B,C}) (hy : y ∈ convexHull ℝ {A,B,C})
    (hd : dist x y = L) : x ∈ ({A,B,C} : Set Plane) := by
  exact endpoint_in_generators hL.ne' (fun _ hz => dist_le_side hL.le hAB hBC hCA hz hy) hx hd

theorem vertex_of_mem {L : ℝ} {A B C p q r : Plane} (hL : 0 < L)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hsub : convexHull ℝ {p,q,r} ⊆ convexHull ℝ {A,B,C})
    (hA : A ∈ convexHull ℝ {p,q,r}) : A = p ∨ A = q ∨ A = r := by
  have hB : B ∈ convexHull ℝ ({A,B,C} : Set Plane) := subset_convexHull ℝ _ (by simp)
  exact endpoint_in_generators hL.ne' (fun _ hz => dist_le_side hL.le hAB hBC hCA (hsub hz) hB) hA hAB

theorem tile_eq_of_full_distance {L s : ℝ} {S T : Set Plane}
    (hS : IsEquilateralTriangle L S) (hT : IsEquilateralTriangle s T)
    (hsub : T ⊆ S) {x y : Plane} (hx : x ∈ T) (hy : y ∈ T) (hd : dist x y = L) : T = S := by
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ := hS
  obtain ⟨hs,p,q,r,hpq,hqr,hrp,rfl⟩ := hT
  have hvert : ({p,q,r} : Set Plane) ⊆ convexHull ℝ {p,q,r} := subset_convexHull ℝ _
  have hp := hvert (show p ∈ ({p,q,r} : Set Plane) by simp)
  have hq := hvert (show q ∈ ({p,q,r} : Set Plane) by simp)
  have hr := hvert (show r ∈ ({p,q,r} : Set Plane) by simp)
  have h1 := dist_le_side hs.le hpq hqr hrp hx hy
  have h2 := dist_le_side hL.le hAB hBC hCA (hsub hp) (hsub hq)
  have hsL : s = L := by linarith
  rw [hsL] at hpq hqr hrp
  have hp' := corner_of_full_distance hL hAB hBC hCA (hsub hp) (hsub hq) hpq
  have hq' := corner_of_full_distance hL hAB hBC hCA (hsub hq) (hsub hr) hqr
  have hr' := corner_of_full_distance hL hAB hBC hCA (hsub hr) (hsub hp) hrp
  have hpq' : p ≠ q := dist_pos.mp (hpq ▸ hL)
  have hqr' : q ≠ r := dist_pos.mp (hqr ▸ hL)
  have hrp' : r ≠ p := dist_pos.mp (hrp ▸ hL)
  congr 1
  ext z
  simp only [mem_insert_iff,mem_singleton_iff] at hp' hq' hr' ⊢
  grind

theorem equilateral_independent {L : ℝ} {A B C : Plane} (hL : 0 < L)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L) :
    AffineIndependent ℝ ![A, B, C] := by
  apply affineIndependent_iff_not_collinear_set.2
  intro hc
  have hAC : dist A C = L := (dist_comm _ _).trans hCA
  have hBA : dist B A = L := (dist_comm _ _).trans hAB
  have hCB : dist C B = L := (dist_comm _ _).trans hBC
  rcases hc.wbtw_or_wbtw_or_wbtw with h | h | h <;> linarith [h.dist_add_dist]

theorem equilateral_interior_nonempty {s : ℝ} {T : Set Plane} (hT : IsEquilateralTriangle s T) :
    (interior T).Nonempty := by
  obtain ⟨hs,A,B,C,hAB,hBC,hCA,rfl⟩ := hT
  have hind := equilateral_independent hs hAB hBC hCA
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.2
  have hspan := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [Plane])
  simpa only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] using hspan

theorem proper_tile {n : ℕ} (hn : 2 ≤ n) {S : Set Plane} {side : Fin n → ℕ}
    {T : Fin n → Set Plane} (ht : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (hu : (⋃ i, T i) = S)
    (hd : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (i : Fin n) :
    T i ≠ S := by
  let := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j,hj⟩ := exists_ne i
  have hsub : T j ⊆ S := hu ▸ subset_iUnion T j
  obtain ⟨x,hx⟩ := equilateral_interior_nonempty (ht j)
  intro he
  exact Set.disjoint_left.mp (hd j i hj) hx (he ▸ interior_mono hsub hx)

theorem corner_owners {n : ℕ} (hn : 2 ≤ n) {L : ℝ} {S : Set Plane}
    {side : Fin n → ℕ} {T : Fin n → Set Plane} (hS : IsEquilateralTriangle L S)
    (ht : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (hu : (⋃ i, T i) = S)
    (hd : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (v : Fin 3 → Plane) (hv : ∀ i, v i ∈ S)
    (hdv : ∀ i j, i ≠ j → dist (v i) (v j) = L) :
    ∃ owner : Fin 3 → Fin n, Function.Injective owner ∧ ∀ i, v i ∈ T (owner i) := by
  have hex (i : Fin 3) : ∃ j, v i ∈ T j := mem_iUnion.mp (hu ▸ hv i)
  choose owner ho using hex
  refine ⟨owner, ?_, ho⟩
  intro i j hij
  by_contra hne
  have hsub : T (owner i) ⊆ S := hu ▸ subset_iUnion T (owner i)
  exact proper_tile hn ht hu hd (owner i)
    (tile_eq_of_full_distance hS (ht _) hsub (ho i) (hij ▸ ho j) (hdv i j hne))

theorem not_two : ¬ HasPerfectDissection 2 := by
  rintro ⟨L,S,side,T,hS,ht,hu,hd,_⟩
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,hHull⟩ := hS
  let v : Fin 3 → Plane := ![A,B,C]
  have hv (i : Fin 3) : v i ∈ S := by
    rw [hHull]
    apply subset_convexHull
    fin_cases i <;> simp [v]
  have hdv (i j : Fin 3) (h : i ≠ j) : dist (v i) (v j) = L := by
    fin_cases i <;> fin_cases j <;> simp_all [v, dist_comm]
  obtain ⟨o,ho,_⟩ := corner_owners (n := 2) (by decide)
    ⟨hL,A,B,C,hAB,hBC,hCA,hHull⟩ ht hu hd v hv hdv
  have hc := Fintype.card_le_of_injective o ho
  norm_num at hc

end TriLower

open OMA.S_oeis_a290653
namespace TriLower

/-- An equilateral tile containing an outer vertex is a homothetic copy
of the outer triangle, centered at that vertex. -/
theorem corner_shape {L s : ℝ} {A B C : Plane} {T : Set Plane}
    (hL : 0 < L) (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hT : IsEquilateralTriangle s T) (hsub : T ⊆ convexHull ℝ {A,B,C}) (hA : A ∈ T) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ T = AffineMap.homothety A t '' convexHull ℝ {A,B,C} := by
  obtain ⟨hs,p,q,r,hpq,hqr,hrp,rfl⟩ := hT
  have shape {P R : Plane} (hAP : dist A P = s) (hPR : dist P R = s)
      (hRA : dist R A = s) (hh : convexHull ℝ {p,q,r} = convexHull ℝ {A,P,R}) :
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ convexHull ℝ {p,q,r} =
        AffineMap.homothety A t '' convexHull ℝ {A,B,C} := by
    rw [hh] at hsub ⊢
    have hP := hsub (subset_convexHull ℝ _ (show P ∈ ({A,P,R} : Set Plane) by simp))
    have hR := hsub (subset_convexHull ℝ _ (show R ∈ ({A,P,R} : Set Plane) by simp))
    obtain ⟨t,ht,hle,heq⟩ := incident_shape hL hs hAB hBC hCA hAP hPR hRA hP hR
    refine ⟨t,ht,hle, heq.trans ?_⟩
    rw [AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, AffineMap.homothety_apply_same]
    congr 1
    change _ = {A,t • (B-A) + A,t • (C-A) + A}
    simp only [add_comm A]
  rcases vertex_of_mem hL hAB hBC hCA hsub hA with h | h | h
  · subst p
    exact shape hpq hqr hrp rfl
  · subst q
    apply shape hqr hrp hpq
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · subst r
    apply shape hrp hpq hqr
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

end TriLower

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- Positive homotheties about the same vertex contain a common interior point. -/
theorem same_corner_overlap (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    ¬ Disjoint (interior (homothety (b i) a '' convexHull ℝ (range b)))
      (interior (homothety (b i) c '' convexHull ℝ (range b))) := by
  let g := min a c / 3
  have hg : 0 < g := div_pos (lt_min ha hc) (by norm_num)
  have hga : 2*g < a := by dsimp [g]; linarith [min_le_left a c, min_le_right a c, lt_min ha hc]
  have hgc : 2*g < c := by dsimp [g]; linarith [min_le_left a c, min_le_right a c, lt_min ha hc]
  let w (k : Fin 3) := g + (if k = i then 1-3*g else 0)
  have hw : ∑ k, w k = 1 := by simp [w, Finset.sum_add_distrib]
  let p := Finset.univ.affineCombination ℝ b w
  have hmem (s : ℝ) (hs : 0 < s) (hs' : 2*g < s) :
      p ∈ interior (homothety (b i) s '' convexHull ℝ (range b)) := by
    apply corner_interior b i hs
    intro j
    have hj : b.coord j p = w j := b.coord_apply_combination_of_mem (Finset.mem_univ _) hw
    rw [hj]
    by_cases h : j = i <;> simp [h,w] <;> linarith
  exact fun h => Set.disjoint_left.mp h (hmem a ha hga) (hmem c hc hgc)

/-- Equal-ratio homotheties about different centers differ by a translation. -/
theorem homothety_translate (A B : Plane) (s : ℝ) (U : Set Plane) :
    homothety B s '' U = (fun x => x + (1-s) • (B-A)) '' (homothety A s '' U) := by
  rw [Set.image_image]
  apply Set.image_congr
  intro x _
  simp only [homothety_eq_lineMap, lineMap_apply_module]
  module

end TriLower

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- In any nontrivial dissection each outer vertex has exactly one tile, a homothetic copy
of the outer triangle centered at that vertex. These three tiles are distinct. -/
theorem dissection_corners_equilateral {n : ℕ} (hn : 2 ≤ n) (d : HasPerfectDissection n) :
    ∃ (b : AffineBasis (Fin 3) ℝ Plane) (side : Fin n → ℕ) (T : Fin n → Set Plane)
      (f : Fin 3 ↪ Fin n) (t : Fin 3 → ℝ),
      (∀ i, IsEquilateralTriangle (side i : ℝ) (T i)) ∧
      (⋃ i, T i) = convexHull ℝ (range b) ∧
      (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i) ∧
      (∀ i, 0 < t i ∧ t i ≤ 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b)) ∧
      (∀ i j, b i ∈ T j → j = f i) ∧
      (∃ L > 0, ∀ i j, i ≠ j → dist (b i) (b j) = L) := by
  obtain ⟨L,S,side,T,hS,ht,hu,hd,hperf⟩ := d
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ := hS
  let b := triangleBasis (equilateral_independent hL hAB hBC hCA)
  have hr : range b = {A,B,C} := triangleBasis_range _
  have hv (i : Fin 3) : b i ∈ convexHull ℝ {A,B,C} :=
    subset_convexHull ℝ _ (hr ▸ mem_range_self i)
  have hdv (i j : Fin 3) (h : i ≠ j) : dist (b i) (b j) = L := by
    fin_cases i <;> fin_cases j <;> simp_all [b, dist_comm] <;> exact (dist_comm _ _).trans hCA
  obtain ⟨f,hfi,hf⟩ := corner_owners hn ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ ht hu hd b hv hdv
  have rot (x y z : Plane) : ({x,y,z} : Set Plane) = {y,z,x} := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have corner (i : Fin 3) (j : Fin n) (hj : b i ∈ T j) :
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ T j = homothety (b i) t '' convexHull ℝ (range b) := by
    have hs : T j ⊆ convexHull ℝ {A,B,C} := hu ▸ subset_iUnion T j
    rw [hr]
    fin_cases i
    · exact corner_shape hL hAB hBC hCA (ht j) hs hj
    · rw [rot A B C] at hs ⊢
      exact corner_shape hL hBC hCA hAB (ht j) hs hj
    · rw [← rot C A B] at hs ⊢
      exact corner_shape hL hCA hAB hBC (ht j) hs hj
  choose t h0 h1 heq using fun i => corner i (f i) (hf i)
  refine ⟨b,side,T,⟨f,hfi⟩,t,ht,hr ▸ hu,hd,hperf,fun i => ⟨h0 i,h1 i,heq i⟩,?_,L,hL,hdv⟩
  intro i j hj
  by_contra hne
  obtain ⟨u,hu0,_,huj⟩ := corner i j hj
  have hdis := hd j (f i) hne
  rw [huj,heq i] at hdis
  exact same_corner_overlap b i hu0 (h0 i) hdis

theorem dissection_corners {n : ℕ} (hn : 2 ≤ n) (d : HasPerfectDissection n) :
    ∃ (b : AffineBasis (Fin 3) ℝ Plane) (side : Fin n → ℕ) (T : Fin n → Set Plane)
      (f : Fin 3 ↪ Fin n) (t : Fin 3 → ℝ),
      (∀ i, IsEquilateralTriangle (side i : ℝ) (T i)) ∧
      (⋃ i, T i) = convexHull ℝ (range b) ∧
      (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i) ∧
      (∀ i, 0 < t i ∧ t i ≤ 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b)) ∧
      (∀ i j, b i ∈ T j → j = f i) := by
  obtain ⟨b,side,T,f,t,ht,hu,hd,hp,hc,huniq,_⟩ := dissection_corners_equilateral hn d
  exact ⟨b,side,T,f,t,ht,hu,hd,hp,hc,huniq⟩

theorem not_three : ¬ HasPerfectDissection 3 := by
  intro d
  obtain ⟨b,_,T,f,t,_,hu,hd,_,hc,_⟩ := dissection_corners (by decide) d
  apply three_corners_impossible b t (fun i => (hc i).1) (fun i => (hc i).2.1)
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hu ▸ hx)
    obtain ⟨i,rfl⟩ := Finite.surjective_of_injective f.injective j
    exact mem_iUnion.mpr ⟨i,(hc i).2.2 ▸ hj⟩
  · intro i j hij
    simpa only [← (hc i).2.2, ← (hc j).2.2] using hd (f i) (f j) (f.injective.ne hij)

end TriLower

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

private theorem fourth_tile (f : Fin 3 ↪ Fin 4) :
    ∃ e, (∀ i, e ≠ f i) ∧ ∀ j, j = e ∨ ∃ i, j = f i := by
  classical
  let F := Finset.univ.image f
  have hf : F.card = 3 := by simp [F, Finset.card_image_of_injective _ f.injective]
  have h : F.card < (Finset.univ : Finset (Fin 4)).card := by simp [hf]
  obtain ⟨e, _, he⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  have heq : insert e F = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_insert_of_notMem he,hf]
  refine ⟨e, ?_, ?_⟩
  · intro i hi
    exact he (by simp [F,hi])
  · intro j
    have hj : j ∈ insert e F := heq ▸ Finset.mem_univ j
    simpa [F,eq_comm] using hj

theorem four_tiles_impossible (b : AffineBasis (Fin 3) ℝ Plane) (side : Fin 4 → ℕ)
    (T : Fin 4 → Set Plane) (f : Fin 3 ↪ Fin 4) (t : Fin 3 → ℝ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i, T i) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (perfect : ∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i)
    (corn : ∀ i, 0 < t i ∧ t i ≤ 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j = f i) : False := by
  obtain ⟨e,he,hj⟩ := fourth_tile f
  obtain ⟨_,p,q,r,_,_,_,hT⟩ := shape e
  let w : Fin 3 → Plane := ![p,q,r]
  have hew : T e = convexHull ℝ (range w) := by
    simpa only [w,Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] using hT
  have hors (i) := (corn i).2.2
  apply four_corners_impossible b t (fun i => (corn i).1) (fun i => (corn i).2.1) _ w
  · rw [← hew, ← cov]
    exact subset_iUnion T e
  · rw [← hew]
    exact fun i h => he i (unique i e h)
  · rw [← hew]
    intro x hx
    obtain ⟨j,h⟩ := mem_iUnion.mp (cov.symm ▸ hx)
    rcases hj j with rfl | ⟨i,rfl⟩
    · exact Or.inr h
    · exact Or.inl (mem_iUnion.mpr ⟨i,hors i ▸ h⟩)
  · intro i j h
    rw [← hors i, ← hors j]
    exact dis _ _ (f.injective.ne h)
  · intro i j hij
    by_contra hn
    apply perfect _ _ (f.injective.ne hn) ((1-t i) • (b j-b i))
    rw [hors j,hors i,← hij]
    exact homothety_translate _ _ _ _

/-- Every nontrivial perfect equilateral dissection has more than four tiles. -/
theorem not_four : ¬ HasPerfectDissection 4 := by
  intro h
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,un⟩ := dissection_corners (by decide : 2 ≤ 4) h
  exact four_tiles_impossible b side T f t shape cov dis per corn un

end TriLower

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- The portion of the outer triangle left after its three corners are cut off. -/
def clipped (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) : Set Plane :=
  {x | ∀ i, 0 ≤ b.coord i x ∧ b.coord i x ≤ 1-t i}

theorem clipped_convex (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) :
    Convex ℝ (clipped b t) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a c ha hc hac i
  have eq : b.coord i (a • x+c • y) = a*b.coord i x+c*b.coord i y := by
    simpa [AffineMap.lineMap_apply_module,show 1-c=a by linarith] using (b.coord i).apply_lineMap x y c
  rw [eq]
  constructor
  · exact add_nonneg (mul_nonneg ha.le (hx i).1) (mul_nonneg hc.le (hy i).1)
  · nlinarith [mul_le_mul_of_nonneg_left (hx i).2 ha.le, mul_le_mul_of_nonneg_left (hy i).2 hc.le,
      show a*(1-t i)+c*(1-t i)=1-t i by rw [← add_mul,hac,one_mul]]

noncomputable def cutPoint (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (i j : Fin 3) :=
  lineMap (b i) (b j) (t i)

theorem cut_coord (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (i j k : Fin 3) :
    b.coord k (cutPoint b t i j) =
    (1-t i)*(if k=i then 1 else 0) + t i*(if k=j then 1 else 0) := by
  rw [cutPoint, apply_lineMap, lineMap_apply_ring,b.coord_apply,b.coord_apply]

theorem cut_extreme (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1)
    (pair : ∀ i j, i ≠ j → t i + t j ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    cutPoint b t i j ∈ (clipped b t).extremePoints ℝ := by
  have mem : cutPoint b t i j ∈ clipped b t := by
    intro k
    rw [cut_coord]
    by_cases h : k=i
    · subst k; simp [hij,(h1 i).le]
    by_cases h' : k=j
    · subst k; simp [h,(h0 i).le]; linarith [pair i j hij]
    · simp [h,h',(h1 k).le]
  refine mem_extremePoints_iff_left.mpr ⟨mem,?_⟩
  intro x hx y hy hz
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨s,hs,he⟩ := hz
  have mix (a : Fin 3) := congrArg (b.coord a) he
  simp only [apply_lineMap,lineMap_apply_ring,cut_coord] at mix
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  have hs0 := hs.1
  have hs1 := hs.2
  have hi := mix i
  have hk := mix k
  simp [hij] at hi
  simp [hki,hkj] at hk
  have xi : b.coord i x = 1-t i := by
    have hx' := (hx i).2
    by_contra! h
    have hlt : b.coord i x < 1-t i := lt_of_le_of_ne hx' h
    have hpos := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hlt)
    nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr (hy i).2)]
  have xk : b.coord k x = 0 := by
    have hx' := (hx k).1
    by_contra! h
    have hpos := mul_pos (sub_pos.mpr hs1) (lt_of_le_of_ne hx' (Ne.symm h))
    nlinarith [mul_nonneg hs0.le (hy k).1]
  have same (a : Fin 3) (ha : a ≠ j) :
      b.coord a x = b.coord a (cutPoint b t i j) := by
    have cases : a = i ∨ a = k := by omega
    rcases cases with rfl | rfl
    · simpa [cut_coord,hij] using xi
    · simpa [cut_coord,hki,hkj] using xk
  apply b.ext_elem
  intro a
  by_cases ha : a=j
  · subst a
    have ssum : ∑ n, (b.coord n x - b.coord n (cutPoint b t i j)) = 0 := by
      rw [Finset.sum_sub_distrib,b.sum_coord_apply_eq_one,b.sum_coord_apply_eq_one, sub_self]
    rw [Finset.sum_eq_single j (fun n _ hn => sub_eq_zero.mpr (same n hn)) (by simp)] at ssum
    exact sub_eq_zero.mp ssum
  · exact same a ha

end TriLower

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem five_of_two_gaps (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1)
    (pair : ∀ i j, i ≠ j → t i+t j ≤ 1) {a c d : Fin 3}
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (gac : t a+t c < 1) (gad : t a+t d < 1) :
    ∃ v : Fin 5 → Plane, Function.Injective v ∧ ∀ i, v i ∈ (clipped b t).extremePoints ℝ := by
  let v : Fin 5 → Plane := ![cutPoint b t a c, cutPoint b t c a, cutPoint b t a d,
    cutPoint b t d a, cutPoint b t c d]
  refine ⟨v,?_,?_⟩
  · intro i j he
    have ea := congrArg (b.coord a) he
    have ec := congrArg (b.coord c) he
    have ed := congrArg (b.coord d) he
    have ha := h0 a
    have hc := h0 c
    have hd := h0 d
    have ha1 := h1 a
    have hc1 := h1 c
    have hd1 := h1 d
    fin_cases i <;> fin_cases j <;> first | rfl | (
      simp [v,cut_coord,hac,had,hcd,Ne.symm hac,Ne.symm had,Ne.symm hcd] at ea ec ed
      <;> linarith)
  · intro i
    fin_cases i <;> apply cut_extreme b t h0 h1 pair <;> tauto

theorem clipped_five_extreme (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (hi : Function.Injective t)
    (pair : ∀ i j, i ≠ j → t i+t j ≤ 1) :
    ∃ v : Fin 5 → Plane, Function.Injective v ∧ ∀ i, v i ∈ (clipped b t).extremePoints ℝ := by
  have ab := pair 0 1 (by decide)
  have ac := pair 0 2 (by decide)
  have bc := pair 1 2 (by decide)
  have ne01 := hi.ne (show (0 : Fin 3) ≠ 1 by decide)
  have ne02 := hi.ne (show (0 : Fin 3) ≠ 2 by decide)
  have ne12 := hi.ne (show (1 : Fin 3) ≠ 2 by decide)
  by_cases g : t 0+t 1 < 1
  · by_cases g' : t 0+t 2 < 1
    · exact five_of_two_gaps b t h0 h1 pair (by decide : (0:Fin 3) ≠ 1)
        (by decide : (0:Fin 3) ≠ 2) (by decide) g g'
    · apply five_of_two_gaps b t h0 h1 pair (by decide : (1:Fin 3) ≠ 0)
        (by decide : (1:Fin 3) ≠ 2) (by decide) (by linarith)
      by_contra! h
      exact ne01 (by linarith)
  · apply five_of_two_gaps b t h0 h1 pair (by decide : (2:Fin 3) ≠ 0)
        (by decide : (2:Fin 3) ≠ 1) (by decide)
    · by_contra! h; exact ne12 (by linarith)
    · by_contra! h; exact ne02 (by linarith)

end TriLower

open Set OMA.S_oeis_a290653

namespace TriLower

theorem equilateral_closed {s : ℝ} {T : Set Plane} (ht : IsEquilateralTriangle s T) :
    IsClosed T := by
  obtain ⟨_,A,B,C,_,_,_,rfl⟩ := ht
  exact ((finite_singleton C).insert B |>.insert A).isCompact_convexHull ℝ |>.isClosed

theorem collinear_inter_of_disjoint_interiors {U V : Set Plane} (hu : Convex ℝ U)
    (hv : Convex ℝ V) (hd : Disjoint (interior U) (interior V)) : Collinear ℝ (U ∩ V) := by
  rw [collinear_iff_finrank_le_one]
  by_contra! h
  have htop : vectorSpan ℝ (U ∩ V) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hl := Submodule.finrank_le (vectorSpan ℝ (U ∩ V))
    rw [show Module.finrank ℝ Plane = 2 by simp [Plane]] at hl ⊢
    omega
  have hs := (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Plane Plane).2 htop
  obtain ⟨x,hx⟩ := (hu.inter hv).interior_nonempty_iff_affineSpan_eq_top.2 hs
  rw [interior_inter] at hx
  exact Set.disjoint_left.mp hd hx.1 hx.2

theorem other_tile_at_interior_edge {n : ℕ} {T : Fin n → Set Plane} {S : Set Plane}
    (ht : ∀ j, IsClosed (T j)) (hu : (⋃ j, T j) = S) (i : Fin n) {x : Plane}
    (hxS : x ∈ interior S) (hx : x ∉ interior (T i)) : ∃ j ≠ i, x ∈ T j := by
  let U := ⋂ j : {j : Fin n // j ≠ i}, (T j.val)ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun j => (ht j.val).isOpen_compl
  by_contra! hnone
  have hxU : x ∈ U := mem_iInter.mpr fun j => hnone j.val j.property
  have hsub : interior S ∩ U ⊆ T i := by
    rintro y ⟨hyS, hyU⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hu ▸ interior_subset hyS)
    by_cases hji : j = i
    · simpa [hji] using hj
    · exact False.elim ((mem_iInter.mp hyU ⟨j,hji⟩) hj)
  exact hx (interior_maximal hsub (isOpen_interior.inter hU) ⟨hxS,hxU⟩)

theorem edge_neighbor {n : ℕ} {T : Fin n → Set Plane} {S : Set Plane}
    (ht : ∀ j, IsClosed (T j)) (hu : (⋃ j, T j) = S) (i : Fin n)
    {p q : Plane} (hpq : p ≠ q) (he : openSegment ℝ p q ⊆ interior S \ interior (T i)) :
    ∃ j ≠ i, ∃ x ∈ openSegment ℝ p q ∩ T j, ∃ y ∈ openSegment ℝ p q ∩ T j, x ≠ y := by
  let E := openSegment ℝ p q
  have hinf : E.Infinite := by
    rw [show E = openSegment ℝ p q from rfl, openSegment_eq_image_lineMap]
    exact (Ioo_infinite (show (0:ℝ) < 1 by norm_num)).image (AffineMap.lineMap_injective ℝ hpq).injOn
  let F (j : {j : Fin n // j ≠ i}) := E ∩ T j.val
  have hcover : E ⊆ ⋃ j, F j := by
    intro z hz
    obtain ⟨j,hji,hzj⟩ := other_tile_at_interior_edge ht hu i (he hz).1 (he hz).2
    exact mem_iUnion.mpr ⟨⟨j,hji⟩, hz, hzj⟩
  by_contra! h
  apply hinf
  apply (finite_iUnion (f := F) ?_).subset hcover
  intro j
  apply Subsingleton.finite
  intro x hx y hy
  exact h j.val j.property x hx y hy

end TriLower

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- When a convex union extends across a side of a simplex, the other closed set contains that side. -/
theorem simplex_side_subset_of_convex_union (b : AffineBasis (Fin 3) ℝ Plane)
    {V : Set Plane} (hc : IsClosed V) (hu : Convex ℝ (convexHull ℝ (range b) ∪ V))
    {x : Plane} (hx : x ∈ V) {i : Fin 3} (hi : b.coord i x < 0)
    {z : Plane} (hz : z ∈ convexHull ℝ (range b)) (hiz : b.coord i z = 0) : z ∈ V := by
  apply (closure_minimal (s := openSegment ℝ x z) ?_ hc)
    (segment_subset_closure_openSegment (right_mem_segment ..))
  intro y hy
  have hyU := hu.openSegment_subset (Or.inr hx) (Or.inl hz) hy
  apply hyU.resolve_left
  intro hyb
  rw [b.convexHull_eq_nonneg_coord] at hyb
  rw [openSegment_eq_image_lineMap] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  have h := hyb i
  rw [apply_lineMap, lineMap_apply_ring, hiz, mul_zero, add_zero] at h
  exact (mul_neg_of_pos_of_neg (by linarith [ht.2]) hi).not_ge h

/-- A convex union of two closed triangles is the convex hull of at most four points. -/
theorem convex_two_triangle_union {s t : ℝ} {U V : Set Plane}
    (hU : IsEquilateralTriangle s U) (hV : IsEquilateralTriangle t V)
    (hc : Convex ℝ (U ∪ V)) : ∃ w : Fin 4 → Plane, U ∪ V = convexHull ℝ (range w) := by
  have hcl := equilateral_closed hV
  obtain ⟨hs,A,B,C,hab,hbc,hca,rfl⟩ := hU
  obtain ⟨_,D,E,F,_,_,_,rfl⟩ := hV
  let b := triangleBasis (equilateral_independent hs hab hbc hca)
  have he : range b = {A,B,C} := triangleBasis_range _
  rw [← he] at hc ⊢
  let U := convexHull ℝ (range b)
  let V := convexHull ℝ ({D,E,F} : Set Plane)
  change ∃ w : Fin 4 → Plane, U ∪ V = convexHull ℝ (range w)
  by_cases hsub : V ⊆ U
  · refine ⟨![A,B,C,C], ?_⟩
    rw [union_eq_left.mpr hsub]
    dsimp [U]
    rw [he]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
    congr 1
    ext z
    simp
  · obtain ⟨x,hx,hxu⟩ := Set.not_subset.mp hsub
    change x ∉ convexHull ℝ (range b) at hxu
    rw [b.convexHull_eq_nonneg_coord] at hxu
    have hneg : ∃ i, b.coord i x < 0 := by
      by_contra! h
      exact hxu h
    obtain ⟨i,hi⟩ := hneg
    have hall (j : Fin 3) (hji : j ≠ i) : b j ∈ V := by
      apply simplex_side_subset_of_convex_union b hcl hc hx hi
        (subset_convexHull ℝ _ (mem_range_self j))
      simp [b.coord_apply, Ne.symm hji]
    let w : Fin 4 → Plane := ![b i,D,E,F]
    have hw : range w = insert (b i) ({D,E,F} : Set Plane) := by
      simp only [w, Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
    refine ⟨w, ?_⟩
    have hV' : V ⊆ convexHull ℝ (range w) := convexHull_mono (by rw [hw]; exact subset_insert _ _)
    apply Subset.antisymm
    · apply union_subset _ hV'
      apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨j,rfl⟩
      by_cases hji : j = i
      · exact subset_convexHull ℝ _ (by simp [hw,hji])
      · exact hV' (hall j hji)
    · apply convexHull_min _ hc
      rw [hw]
      apply insert_subset
      · exact Or.inl (subset_convexHull ℝ _ (mem_range_self i))
      · exact (subset_convexHull ℝ _).trans subset_union_right

theorem not_five_extreme_two_triangles {s t : ℝ} {U V : Set Plane}
    (hU : IsEquilateralTriangle s U) (hV : IsEquilateralTriangle t V)
    (hc : Convex ℝ (U ∪ V)) (v : Fin 5 → Plane) (hv : Function.Injective v)
    (he : ∀ i, v i ∈ (U ∪ V).extremePoints ℝ) : False := by
  obtain ⟨w,hw⟩ := convex_two_triangle_union hU hV hc
  have hh (i : Fin 5) : v i ∈ range w := extremePoints_convexHull_subset (𝕜 := ℝ) (hw ▸ he i)
  change ∀ i, ∃ j, w j = v i at hh
  choose f hf using hh
  have inj : Function.Injective f := fun i j hij => hv ((hf i).symm.trans ((congrArg w hij).trans (hf j)))
  have hcard := Fintype.card_le_of_injective f inj
  norm_num at hcard

end TriLower

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem clipped_eq_residual {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ j, IsEquilateralTriangle (side j : ℝ) (T j))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (corn : ∀ i, 0 < t i ∧ t i ≤ 1 ∧
      T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (small : ∀ i, t i < 1) (pair : ∀ i j, i ≠ j → t i+t j ≤ 1) :
    clipped b t = ⋃ j : {j : Fin n // j ∉ range f}, T j.val := by
  classical
  let U := ⋃ j : {j : Fin n // j ∉ range f}, T j.val
  have closedU : IsClosed U := isClosed_iUnion_of_finite fun j => equilateral_closed (shape j.val)
  have inS (j) : T j ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion T j
  have strict (x : Plane) (hx : ∀ i, 0 < b.coord i x ∧ b.coord i x < 1-t i) : x ∈ U := by
    have hS : x ∈ convexHull ℝ (range b) := by
      rw [b.convexHull_eq_nonneg_coord]
      exact fun i => (hx i).1.le
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cov ▸ hS)
    have hne : j ∉ range f := by
      rintro ⟨i,rfl⟩
      exact (hx i).2.not_ge (corner_lower b i (corn i).1.le ((corn i).2.2 ▸ hj))
    exact mem_iUnion.mpr ⟨⟨j,hne⟩,hj⟩
  apply Subset.antisymm
  · intro x hx
    let total := ∑ k, (1-t k)
    have hh : 1 < total := by
      dsimp [total]; rw [Fin.sum_univ_three]
      linarith [pair 0 1 (by decide),pair 1 2 (by decide),pair 2 0 (by decide)]
    let w (k : Fin 3) := (1-t k)/total
    have hw : ∑ k, w k = 1 := by
      simp only [w, ← Finset.sum_div]
      exact div_self (by linarith : total ≠ 0)
    let p := Finset.univ.affineCombination ℝ b w
    have hp (k) : 0 < b.coord k p ∧ b.coord k p < 1-t k := by
      rw [show b.coord k p = w k from b.coord_apply_combination_of_mem (Finset.mem_univ _) hw]
      exact ⟨div_pos (sub_pos.mpr (small k)) (by linarith), div_lt_self (sub_pos.mpr (small k)) hh⟩
    have seg : openSegment ℝ x p ⊆ U := by
      rw [openSegment_eq_image_lineMap]
      rintro z ⟨a,ha,rfl⟩
      apply strict
      intro k
      rw [apply_lineMap,lineMap_apply_ring]
      constructor
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2.le) (hx k).1)
          (mul_pos ha.1 (hp k).1)
      · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2.le) (sub_nonneg.mpr (hx k).2),
          mul_pos ha.1 (sub_pos.mpr (hp k).2)]
    exact (closure_minimal seg closedU) (segment_subset_closure_openSegment (left_mem_segment ..))
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    intro i
    have hS := inS j.val hj
    rw [b.convexHull_eq_nonneg_coord] at hS
    refine ⟨hS i,?_⟩
    have cd : Convex ℝ (T j.val) := by
      obtain ⟨_,p,q,r,_,_,_,he⟩ := shape j.val
      rw [he]
      exact convex_convexHull _ _
    have hi : interior (T j.val) ⊆ {z | b.coord i z ≤ 1 - t i} := by
      intro z hz
      change b.coord i z ≤ 1-t i
      by_contra! hn
      have hzi := interior_mono (inS j.val) hz
      rw [b.interior_convexHull] at hzi
      have hc : z ∈ interior (T (f i)) := by
        rw [(corn i).2.2]
        apply corner_interior b i (corn i).1
        intro k
        by_cases h : k=i
        · simpa [h] using hn
        · simpa [h] using hzi k
      exact Set.disjoint_left.mp (dis j.val (f i) (fun he => j.property ⟨i,he.symm⟩)) hz hc
    have incl := closure_minimal hi (isClosed_le (continuous_barycentric_coord b i) continuous_const)
    rw [cd.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty (shape j.val))] at incl
    exact incl (subset_closure hj)

end TriLower

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem corner_scales {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n → Set Plane)
    (f : Fin 3 ↪ Fin n) (t : Fin 3 → ℝ)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (perfect : ∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x + v) '' T i)
    (corn : ∀ i, 0 < t i ∧ t i ≤ 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b)) :
    Function.Injective t ∧ (∀ i, t i < 1) ∧ ∀ i j, i ≠ j → t i + t j ≤ 1 := by
  have pair (i j : Fin 3) (hij : i ≠ j) : t i + t j ≤ 1 := by
    apply corner_pair b i j hij (corn i).1 (corn j).1 (corn i).2.1 (corn j).2.1
    rw [← (corn i).2.2, ← (corn j).2.2]
    exact dis _ _ (f.injective.ne hij)
  refine ⟨?_, ?_, pair⟩
  · intro i j heq
    by_contra hne
    apply perfect _ _ (f.injective.ne hne) ((1-t i) • (b j-b i))
    rw [(corn j).2.2,(corn i).2.2, ← heq]
    exact homothety_translate _ _ _ _
  · intro i
    obtain ⟨j,hj⟩ := exists_ne i
    linarith [pair j i hj, (corn j).1]

private theorem residual_two (f : Fin 3 ↪ Fin 5) (T : Fin 5 → Set Plane) :
    ∃ j k : Fin 5, (⋃ p : {i : Fin 5 // i ∉ range f}, T p.val) = T j ∪ T k := by
  classical
  have hcard : Fintype.card (↥(range f)ᶜ) = 2 := by
    rw [Fintype.card_compl_set, Fintype.card_range]
    decide
  let e : Fin 2 ≃ ↥(range f)ᶜ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨(e 0).val,(e 1).val,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨k,rfl⟩ := e.surjective j
    fin_cases k
    · exact Or.inl hj
    · exact Or.inr hj
  · rintro (h|h)
    · exact mem_iUnion.mpr ⟨e 0,h⟩
    · exact mem_iUnion.mpr ⟨e 1,h⟩

private theorem five_obstruction (b : AffineBasis (Fin 3) ℝ Plane) (side : Fin 5 → ℕ)
    (T : Fin 5 → Set Plane) (f : Fin 3 ↪ Fin 5) (t : Fin 3 → ℝ)
    (ht : ∀ j, IsEquilateralTriangle (side j : ℝ) (T j))
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (hinj : Function.Injective t)
    (pair : ∀ i j, i ≠ j → t i + t j ≤ 1)
    (hc : clipped b t = ⋃ p : {j : Fin 5 // j ∉ range f}, T p.val) : False := by
  obtain ⟨j,k,heq⟩ := residual_two f T
  have hull := hc.trans heq
  obtain ⟨v,hv,he⟩ := clipped_five_extreme b t h0 h1 hinj pair
  exact not_five_extreme_two_triangles (ht j) (ht k) (hull ▸ clipped_convex b t) v hv (hull ▸ he)

/-- No perfect equilateral dissection has five tiles. -/
theorem not_five : ¬ HasPerfectDissection 5 := by
  intro d
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,_⟩ := dissection_corners (by decide : 2 ≤ 5) d
  obtain ⟨hinj,hsmall,hpair⟩ := corner_scales b T f t dis per corn
  exact five_obstruction b side T f t shape (fun i => (corn i).1) hsmall hinj hpair
    (clipped_eq_residual b t f T side shape cov dis corn hsmall hpair)

end TriLower

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- A vertex belonging exclusively to one triangle cuts off a triangular ear from a convex union. -/
theorem convex_remainder_at_private_vertex (b : AffineBasis (Fin 3) ℝ Plane)
    {V : Set Plane} (hcl : IsClosed V) (hreg : V ⊆ closure (interior V))
    (hcv : Convex ℝ (convexHull ℝ (range b) ∪ V))
    (hd : Disjoint (interior (convexHull ℝ (range b))) V)
    (hn : ¬ V ⊆ convexHull ℝ (range b)) (i : Fin 3) (hi : b i ∉ V) :
    V = (convexHull ℝ (range b) ∪ V) ∩ {x | b.coord i x ≤ 0} ∧ Convex ℝ V ∧
      (∀ x ∈ convexHull ℝ (range b) ∪ V, b.coord i x = 0 → x ∈ convexHull ℝ (range b)) := by
  let U := convexHull ℝ (range b)
  have hvtx (k : Fin 3) : b k ∈ U := subset_convexHull ℝ _ (mem_range_self k)
  have hb (j : Fin 3) (hji : j ≠ i) (x : Plane) (hx : x ∈ U ∪ V) : 0 ≤ b.coord j x := by
    rcases hx with hx | hx
    · change x ∈ convexHull ℝ (range b) at hx
      rw [b.convexHull_eq_nonneg_coord] at hx
      exact hx j
    · by_contra! hf
      exact hi (simplex_side_subset_of_convex_union b hcl hcv hx hf (hvtx i)
        (by simp [b.coord_apply,hji]))
  have hcap : {x | 0 < b.coord i x} ∩ (U ∪ V) ⊆ U := by
    rintro x ⟨hx,hP⟩
    rw [show U = convexHull ℝ (range b) from rfl, b.convexHull_eq_nonneg_coord]
    intro j
    by_cases h : j = i
    · exact h ▸ le_of_lt hx
    · exact hb j h x hP
  let O := {x | 0 < b.coord i x}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_barycentric_coord b i)
  have hnint (x) (hx : x ∈ interior V) : b.coord i x ≤ 0 := by
    by_contra! hpos
    have hsub : O ∩ interior V ⊆ U := by
      rintro z ⟨hz,hzV⟩
      exact hcap ⟨hz, Or.inr (interior_subset hzV)⟩
    have hxU := interior_maximal hsub (hO.inter isOpen_interior) ⟨hpos,hx⟩
    exact disjoint_left.mp hd hxU (interior_subset hx)
  have hneg : V ⊆ {x | b.coord i x ≤ 0} :=
    hreg.trans (closure_minimal (fun x hx => hnint x hx)
      (isClosed_le (continuous_barycentric_coord b i) continuous_const))
  obtain ⟨x,hx,hxu⟩ := Set.not_subset.mp hn
  have hxi : b.coord i x < 0 := by
    by_contra! hx0
    apply hxu
    rw [b.convexHull_eq_nonneg_coord]
    intro j
    by_cases he : j = i
    · exact he ▸ hx0
    · exact hb j he x (Or.inr hx)
  have heq : V = (U ∪ V) ∩ {x | b.coord i x ≤ 0} := by
    apply Subset.antisymm
    · exact fun y hy => ⟨Or.inr hy,hneg hy⟩
    · rintro y ⟨(hy | hy),hy0⟩
      · have hyn := hy
        change y ∈ convexHull ℝ (range b) at hyn
        rw [b.convexHull_eq_nonneg_coord] at hyn
        exact simplex_side_subset_of_convex_union b hcl hcv hx hxi hy (le_antisymm hy0 (hyn i))
      · exact hy
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    apply hcv.inter
    exact (convex_Iic (0 : ℝ)).affine_preimage (b.coord i)
  · intro x hx hx0
    rw [b.convexHull_eq_nonneg_coord]
    intro k
    by_cases h : k = i
    · exact h ▸ hx0.ge
    · exact hb k h x hx

end TriLower

open Set OMA.S_oeis_a290653

namespace TriLower

theorem private_extreme_of_five_in_three
    (w : Fin 3 → Fin 3 → Plane) (v : Fin 5 → Plane) (hv : Function.Injective v)
    (he : ∀ i, v i ∈ (⋃ j, convexHull ℝ (range (w j))).extremePoints ℝ) :
    ∃ i j, v i ∈ convexHull ℝ (range (w j)) ∧
      ∀ k, k ≠ j → v i ∉ convexHull ℝ (range (w k)) := by
  classical
  let T j := convexHull ℝ (range (w j))
  have hg (i j) (h : v i ∈ T j) : ∃ k, w j k = v i := by
    exact (show v i ∈ range (w j) from extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset (subset_iUnion T j) ⟨h,he i⟩))
  by_contra! hn
  have htwo (i : Fin 5) : ∃ a b : Fin 3, a ≠ b ∧ v i ∈ T a ∧ v i ∈ T b := by
    obtain ⟨a,ha⟩ := mem_iUnion.mp (extremePoints_subset (he i))
    obtain ⟨b,hb,hb'⟩ := hn i a ha
    exact ⟨a,b,hb.symm,ha,hb'⟩
  choose a b hab ha hb using htwo
  choose k hk using fun i => hg i (a i) (ha i)
  choose l hl using fun i => hg i (b i) (hb i)
  let f : Fin 5 × Bool → Fin 3 × Fin 3 := fun ⟨i,c⟩ =>
    if c then (a i,k i) else (b i,l i)
  have eqv (i : Fin 5) (c : Bool) : w (f (i,c)).1 (f (i,c)).2 = v i := by
    cases c <;> simp [f,hk,hl]
  have hfinj : Function.Injective f := by
    rintro ⟨i,c⟩ ⟨j,d⟩ heq
    have hij : i = j := hv <| calc
      v i = w (f (i,c)).1 (f (i,c)).2 := (eqv i c).symm
      _ = w (f (j,d)).1 (f (j,d)).2 := by rw [heq]
      _ = v j := eqv j d
    subst j
    cases c <;> cases d <;> simp_all [f,Prod.ext_iff, ne_comm] <;> exact hab i heq.1.symm
  have hcard := Fintype.card_le_of_injective f hfinj
  norm_num at hcard

end TriLower

open Set OMA.S_oeis_a290653

namespace TriLower

private theorem le_side_of_convex_union {s t : ℝ} {U V : Set Plane}
    (hU : IsEquilateralTriangle s U) (hV : IsEquilateralTriangle t V)
    (hc : Convex ℝ (U ∪ V)) (hn : ¬ V ⊆ U) :
    ∃ p ∈ U ∩ V, ∃ q ∈ U ∩ V, dist p q = s := by
  have hcl := equilateral_closed hV
  obtain ⟨hs,A,B,C,hab,hbc,hca,rfl⟩ := hU
  let b := triangleBasis (equilateral_independent hs hab hbc hca)
  have hr : range b = {A,B,C} := triangleBasis_range _
  rw [← hr] at hn hc ⊢
  obtain ⟨x,hx,hxu⟩ := Set.not_subset.mp hn
  rw [b.convexHull_eq_nonneg_coord] at hxu
  have hneg : ∃ i, b.coord i x < 0 := by
    by_contra! h
    exact hxu h
  obtain ⟨i,hi⟩ := hneg
  have hface (j : Fin 3) (hji : j ≠ i) : b j ∈ convexHull ℝ (range b) ∩ V := by
    have hb := subset_convexHull ℝ (range b) (mem_range_self j)
    exact ⟨hb, simplex_side_subset_of_convex_union b hcl hc hx hi hb (by simp [b.coord_apply,Ne.symm hji])⟩
  obtain ⟨j,k,hji,hki,hjk⟩ : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
    fin_cases i <;> decide
  refine ⟨b j, hface j hji, b k, hface k hki, ?_⟩
  fin_cases j <;> fin_cases k <;> simp_all [b, dist_comm] <;> exact (dist_comm _ _).trans hca

/-- Two equilateral tiles forming a convex union have a shared full side. -/
theorem full_side_of_convex_union {s t : ℝ} {U V : Set Plane}
    (hU : IsEquilateralTriangle s U) (hV : IsEquilateralTriangle t V)
    (hc : Convex ℝ (U ∪ V)) (hd : Disjoint (interior U) (interior V)) :
    s = t ∧ ∃ p ∈ U ∩ V, ∃ q ∈ U ∩ V, dist p q = s := by
  have hns {b : ℝ} {X Y : Set Plane} (hy : IsEquilateralTriangle b Y)
      (h : Disjoint (interior X) (interior Y)) : ¬Y ⊆ X := by
    intro hs
    obtain ⟨p,hp⟩ := equilateral_interior_nonempty hy
    exact disjoint_left.mp h (interior_mono hs hp) hp
  obtain ⟨p,hp,q,hq,hpq⟩ := le_side_of_convex_union hU hV hc (hns hV hd)
  obtain ⟨r,hr,z,hz,hrz⟩ := le_side_of_convex_union hV hU (by rwa [union_comm]) (hns hU hd.symm)
  have bound {d : ℝ} {X : Set Plane} (hX : IsEquilateralTriangle d X) {x y : Plane}
      (hx : x ∈ X) (hy : y ∈ X) : dist x y ≤ d := by
    obtain ⟨h,A,B,C,hAB,hBC,hCA,rfl⟩ := hX
    exact dist_le_side h.le hAB hBC hCA hx hy
  exact ⟨le_antisymm (hpq ▸ bound hV hp.2 hq.2) (hrz ▸ bound hU hr.2 hz.2), p,hp,q,hq,hpq⟩

end TriLower

open Set OMA.S_oeis_a290653
namespace TriLower

theorem ear_of_five_extreme_in_three
    {s : Fin 3 → ℝ} {T : Fin 3 → Set Plane}
    (ht : ∀ i, IsEquilateralTriangle (s i) (T i))
    (hd : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (hc : Convex ℝ (⋃ i, T i))
    (v : Fin 5 → Plane) (hv : Function.Injective v)
    (he : ∀ i, v i ∈ (⋃ j, T j).extremePoints ℝ) :
    ∃ i a c : Fin 3, i ≠ a ∧ i ≠ c ∧ a ≠ c ∧
      (⋃ m, T m) = T i ∪ (T a ∪ T c) ∧ Convex ℝ (T a ∪ T c) ∧ s a = s c ∧
      (∃ p ∈ T a ∩ T c, ∃ q ∈ T a ∩ T c, dist p q = s a) ∧
      ∃ (b : AffineBasis (Fin 3) ℝ Plane) (j : Fin 3),
        T i = convexHull ℝ (range b) ∧
        (∀ l m, l ≠ m → dist (b l) (b m) = s i) ∧
        T a ∪ T c = (⋃ m, T m) ∩ {x | b.coord j x ≤ 0} ∧
        (T a ∪ T c) ∩ {x | b.coord j x = 0} = T i ∩ {x | b.coord j x = 0} := by
  classical
  have hbase (j) : ∃ b : AffineBasis (Fin 3) ℝ Plane, T j = convexHull ℝ (range b) ∧
      ∀ l m, l ≠ m → dist (b l) (b m) = s j := by
    obtain ⟨hs,A,B,C,hAB,hBC,hCA,hT⟩ := ht j
    refine ⟨triangleBasis (equilateral_independent hs hAB hBC hCA), by rwa [triangleBasis_range], ?_⟩
    intro l m hlm
    fin_cases l <;> fin_cases m <;> simp_all [dist_comm] <;> exact (dist_comm _ _).trans hCA
  choose b hT hbd using hbase
  have cv (j) : Convex ℝ (T j) := hT j ▸ convex_convexHull ℝ _
  have reg (j) : T j ⊆ closure (interior (T j)) := by
    rw [(cv j).closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty (ht j))]
    exact subset_closure
  have hu : (⋃ j, T j) = ⋃ j, convexHull ℝ (range (b j)) := by simp_rw [hT]
  obtain ⟨k,i,hk,hex⟩ := private_extreme_of_five_in_three (fun j => b j) v hv (fun i => hu ▸ he i)
  have hsub : convexHull ℝ (range (b i)) ⊆ ⋃ j, T j := hT i ▸ subset_iUnion T i
  have hgen : v k ∈ range (b i) := extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hk,he k⟩)
  obtain ⟨j,hj⟩ := hgen
  obtain ⟨a,c,ha,hh,hac⟩ : ∃ a c : Fin 3, a ≠ i ∧ c ≠ i ∧ a ≠ c := by
    fin_cases i <;> decide
  let R := T a ∪ T c
  have eqP : (⋃ j, T j) = T i ∪ R := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨m,hm⟩ := mem_iUnion.mp hz
      have : m = i ∨ m = a ∨ m = c := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl hm
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr hm)
    · exact union_subset (subset_iUnion T i) (union_subset (subset_iUnion T a) (subset_iUnion T c))
  have hreg : R ⊆ closure (interior R) := by
    exact union_subset ((reg a).trans (closure_mono (interior_mono subset_union_left)))
      ((reg c).trans (closure_mono (interior_mono subset_union_right)))
  have hdis (m) (hm : m ≠ i) : Disjoint (interior (T i)) (T m) :=
    ((hd i m hm.symm).closure_right isOpen_interior).mono_right (reg m)
  have hnot : ¬R ⊆ T i := by
    intro hs
    obtain ⟨z,hz⟩ := equilateral_interior_nonempty (ht a)
    exact disjoint_left.mp (hd i a ha.symm) (interior_mono (subset_union_left.trans hs) hz) hz
  have hbi : b i j ∉ R := by
    rw [hj]
    rintro (ha' | hc')
    · exact hex a ha (hT a ▸ ha')
    · exact hex c hh (hT c ▸ hc')
  have hdR : Disjoint (interior (T i)) R := disjoint_union_right.mpr ⟨hdis a ha,hdis c hh⟩
  obtain ⟨hcut,hcR,hzero⟩ := convex_remainder_at_private_vertex (b i)
    ((equilateral_closed (ht a)).union (equilateral_closed (ht c))) hreg
    (hT i ▸ eqP ▸ hc) (hT i ▸ hdR) (hT i ▸ hnot) j hbi
  obtain ⟨hs,hshared⟩ := full_side_of_convex_union (ht a) (ht c) hcR (hd a c hac)
  rw [← hT i, ← eqP] at hcut
  refine ⟨i,a,c,ha.symm,hh.symm,hac,eqP,hcR,hs,hshared,b i,j,hT i,hbd i,hcut,?_⟩
  rw [hcut]
  ext x
  constructor
  · rintro ⟨⟨hxP,_⟩,hx0⟩
    rw [← hT i] at hzero
    exact ⟨hzero x (eqP ▸ hxP) hx0,hx0⟩
  · rintro ⟨hxi,hx0⟩
    exact ⟨⟨subset_iUnion T i hxi,le_of_eq hx0⟩,hx0⟩

theorem equal_pair_of_five_extreme_in_three
    {s : Fin 3 → ℝ} {T : Fin 3 → Set Plane}
    (ht : ∀ i, IsEquilateralTriangle (s i) (T i))
    (hd : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (hc : Convex ℝ (⋃ i, T i))
    (v : Fin 5 → Plane) (hv : Function.Injective v)
    (he : ∀ i, v i ∈ (⋃ j, T j).extremePoints ℝ) :
    ∃ a b : Fin 3, a ≠ b ∧ Convex ℝ (T a ∪ T b) ∧ s a = s b ∧
      ∃ p ∈ T a ∩ T b, ∃ q ∈ T a ∩ T b, dist p q = s a := by
  obtain ⟨_,a,b,_,_,hab,_,hcv,hs,hside,_⟩ := ear_of_five_extreme_in_three ht hd hc v hv he
  exact ⟨a,b,hab,hcv,hs,hside⟩

end TriLower

open Set OMA.S_oeis_a290653
namespace TriLower

/-- The three noncorner tiles of a hypothetical six-tile perfect dissection have five extreme points. -/
theorem six_residual_three (d : HasPerfectDissection 6) :
    ∃ (s : Fin 3 → ℝ) (T : Fin 3 → Set Plane),
      (∀ i, IsEquilateralTriangle (s i) (T i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x + v) '' T i) ∧
      Convex ℝ (⋃ i, T i) ∧ ∃ v : Fin 5 → Plane, Function.Injective v ∧
        (∀ i, v i ∈ (⋃ j, T j).extremePoints ℝ) := by
  classical
  obtain ⟨b,side,T,f,t,ht,cov,dis,per,corn,_⟩ := dissection_corners (by decide : 2 ≤ 6) d
  obtain ⟨hinj,hsmall,hpair⟩ := corner_scales b T f t dis per corn
  have P := clipped_eq_residual b t f T side ht cov dis corn hsmall hpair
  have hcard : Fintype.card (↥(range f)ᶜ) = 3 := by
    rw [Fintype.card_compl_set, Fintype.card_range]
    decide
  let e : Fin 3 ≃ ↥(range f)ᶜ := (Fintype.equivFinOfCardEq hcard).symm
  let g (i : Fin 3) : Fin 6 := (e i).val
  have hg : Function.Injective g := Subtype.coe_injective.comp e.injective
  have hU : clipped b t = ⋃ i : Fin 3, T (g i) := by
    rw [P]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨j,rfl⟩ := e.surjective i
      exact mem_iUnion.mpr ⟨j,hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e i,hi⟩
  obtain ⟨v,hv,he⟩ := clipped_five_extreme b t (fun i => (corn i).1) hsmall hinj hpair
  exact ⟨fun i => side (g i), fun i => T (g i), fun i => ht (g i),
    fun i j h => dis (g i) (g j) (hg.ne h), fun i j h => per (g i) (g j) (hg.ne h),
    hU ▸ clipped_convex b t, v,hv,hU ▸ he⟩

end TriLower

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- On a supporting hyperplane the hull is generated by those original generators lying in it. -/
private theorem hull_zero_subset (f : Plane →ᵃ[ℝ] ℝ) {U K : Set Plane}
    (hK : Convex ℝ K) (hU : ∀ p ∈ U, f p ≤ 0) (hg : ∀ p ∈ U, f p = 0 → p ∈ K) :
    ∀ p ∈ convexHull ℝ U, f p = 0 → p ∈ K := by
  let S := {p : Plane | f p ≤ 0 ∧ (f p = 0 → p ∈ K)}
  have hS : Convex ℝ S := by
    apply convex_iff_forall_pos.mpr
    intro p hp q hq a c ha hc hs
    change f p ≤ 0 ∧ _ at hp
    change f q ≤ 0 ∧ _ at hq
    change f (a • p+c • q) ≤ 0 ∧ _
    have mix : f (a • p+c • q) = a*f p+c*f q := by
      simpa [AffineMap.lineMap_apply_module, show 1-c=a by linarith] using f.apply_lineMap p q c
    rw [mix]
    refine ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le hp.1)
      (mul_nonpos_of_nonneg_of_nonpos hc.le hq.1), ?_⟩
    intro he
    have hp0 : f p = 0 := by
      by_contra! h; have hh := mul_neg_of_pos_of_neg ha (lt_of_le_of_ne hp.1 h)
      linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hq.1]
    have hq0 : f q = 0 := by
      rw [hp0,mul_zero,zero_add] at he
      exact (mul_eq_zero.mp he).resolve_left hc.ne'
    exact hK (hp.2 hp0) (hq.2 hq0) ha.le hc.le hs
  have hh : convexHull ℝ U ⊆ S := convexHull_min (fun p hp => ⟨hU p hp,hg p hp⟩) hS
  exact fun p hp => (hh hp).2

/-- A proper supporting face with at least two points in a parallelogram is a full side.
The two pairs of generators in the conclusion lie on its two diagonals. -/
theorem lozenge_face {A B C D : Plane} (hdiag : C+D = A+B) (f : Plane →ᵃ[ℝ] ℝ)
    (hnn : ∀ p ∈ ({A,B,C,D} : Set Plane), f p ≤ 0)
    (hn : ∃ p ∈ convexHull ℝ ({A,B,C,D} : Set Plane), f p < 0)
    {x y : Plane} (hx : x ∈ convexHull ℝ ({A,B,C,D} : Set Plane))
    (hy : y ∈ convexHull ℝ ({A,B,C,D} : Set Plane)) (hx0 : f x = 0) (hy0 : f y = 0)
    (hxy : x ≠ y) :
    ∃ p ∈ ({A,B} : Set Plane), ∃ q ∈ ({C,D} : Set Plane), f p = 0 ∧ f q = 0 ∧
      convexHull ℝ ({A,B,C,D} : Set Plane) ∩ {z | f z = 0} = segment ℝ p q := by
  let Q := ({A,B,C,D} : Set Plane)
  have ha := hnn A (by simp)
  have hb := hnn B (by simp)
  have hc := hnn C (by simp)
  have hd := hnn D (by simp)
  have mid : midpoint ℝ C D = midpoint ℝ A B := by rw [midpoint_eq_smul_add,midpoint_eq_smul_add,hdiag]
  have val := congrArg f mid
  rw [f.map_midpoint, f.map_midpoint, midpoint_eq_smul_add, midpoint_eq_smul_add] at val
  have hdv : f C + f D = f A + f B := by simpa [invOf_eq_inv] using val
  have nall : ¬(f A=0 ∧ f B=0 ∧ f C=0 ∧ f D=0) := by
    rintro ⟨hA,hB,hC,hD⟩
    have hh : convexHull ℝ Q ⊆ f ⁻¹' ({0} : Set ℝ) := by
      apply convexHull_min _ ((convex_singleton (0 : ℝ)).affine_preimage f)
      intro p hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    obtain ⟨p,hp,h0⟩ := hn
    exact h0.ne (hh hp)
  have ab : ¬(f A=0 ∧ f B=0) := by rintro ⟨u,v⟩; exact nall ⟨u,v,by linarith,by linarith⟩
  have cd : ¬(f C=0 ∧ f D=0) := by rintro ⟨u,v⟩; exact nall ⟨by linarith,by linarith,u,v⟩
  have one (p : Plane) (hs : ∀ z ∈ Q, f z = 0 → z = p) : False := by
    have hh := hull_zero_subset f (convex_singleton p) hnn hs
    exact hxy ((hh x hx hx0).trans (hh y hy hy0).symm)
  have pick (P R U V : Plane) (hg : Q = {P,R,U,V}) (uv : ¬ (f U = 0 ∧ f V = 0)) :
      ∃ p ∈ ({P,R} : Set Plane), f p = 0 := by
    by_cases hp : f P = 0
    · exact ⟨P,by simp,hp⟩
    by_cases hr : f R = 0
    · exact ⟨R,by simp,hr⟩
    by_cases hu : f U = 0
    · exfalso
      apply one U
      intro z hz hzero
      rw [hg] at hz
      rcases hz with rfl|rfl|rfl|rfl <;>
        first | rfl | exact (hp hzero).elim | exact (hr hzero).elim | exact (uv ⟨hu,hzero⟩).elim
    · exfalso
      apply one V
      intro z hz hzero
      rw [hg] at hz
      rcases hz with rfl|rfl|rfl|rfl <;>
        first | rfl | exact (hp hzero).elim | exact (hr hzero).elim | exact (hu hzero).elim
  obtain ⟨p,hp,hp0⟩ := pick A B C D rfl cd
  obtain ⟨q,hq,hq0⟩ := pick C D A B (by ext z; simp only [Q, mem_insert_iff, mem_singleton_iff]; tauto) ab
  have unique (P R u z : Plane) (hh : ¬(f P = 0 ∧ f R = 0)) (hu : u ∈ ({P,R}:Set Plane))
      (hz : z ∈ ({P,R}:Set Plane)) (hu0 : f u = 0) (hz0 : f z = 0) : z = u := by
    rcases hu with rfl|rfl <;> rcases hz with rfl|rfl <;>
      first | rfl | exact (hh ⟨hu0,hz0⟩).elim | exact (hh ⟨hz0,hu0⟩).elim
  have hs (w) (hw : w ∈ Q) (hw0 : f w = 0) : w = p ∨ w = q := by
    have hsplit : w ∈ ({A,B}:Set Plane) ∨ w ∈ ({C,D}:Set Plane) := by
      rcases hw with rfl|rfl|rfl|rfl <;> simp
    exact hsplit.elim (fun h => Or.inl (unique _ _ _ _ ab hp h hp0 hw0))
      (fun h => Or.inr (unique _ _ _ _ cd hq h hq0 hw0))
  refine ⟨p,hp,q,hq,hp0,hq0,?_⟩
  apply Subset.antisymm
  · rintro z ⟨hz,h0⟩
    apply hull_zero_subset f (convex_segment p q) hnn _ z hz h0
    intro w hw hw0
    rcases hs w hw hw0 with rfl | rfl
    · exact left_mem_segment ..
    · exact right_mem_segment ..
  · have inQp : p ∈ Q := by rcases hp with rfl|rfl <;> simp [Q]
    have inQq : q ∈ Q := by rcases hq with rfl|rfl <;> simp [Q]
    apply (Convex.inter (convex_convexHull ℝ Q) ((convex_singleton (0 : ℝ)).affine_preimage f)).segment_subset
    · exact ⟨subset_convexHull ℝ _ inQp,hp0⟩
    · exact ⟨subset_convexHull ℝ _ inQq,hq0⟩

end TriLower

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem triangle_coordinate_face (b : AffineBasis (Fin 3) ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    convexHull ℝ (range b) ∩ {x | b.coord i x = 0} = segment ℝ (b j) (b k) := by
  ext x
  have hcoord (n : Fin 3) (t : ℝ) : b.coord n (lineMap (b j) (b k) t) =
      (1-t) * (if n = j then 1 else 0) + t * (if n = k then 1 else 0) := by
    simp [apply_lineMap, lineMap_apply_ring, b.coord_apply]
  constructor
  · rintro ⟨hx,h0⟩
    change b.coord i x = 0 at h0
    rw [b.convexHull_eq_nonneg_coord] at hx
    have hsum := b.sum_coord_apply_eq_one x
    rw [Fin.sum_univ_three] at hsum
    have h : b.coord j x + b.coord k x = 1 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith
    rw [segment_eq_image_lineMap]
    refine ⟨b.coord k x, ⟨hx k, by linarith [hx j]⟩, b.ext_elem ?_⟩
    intro n
    rw [hcoord]
    have hn : n = i ∨ n = j ∨ n = k := by omega
    rcases hn with hn | hn | hn
    · rw [hn]
      simp [hij,hik,h0]
    · rw [hn]
      simp [hjk]
      linarith
    · rw [hn]
      simp [Ne.symm hjk]
  · intro hx
    refine ⟨(convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (mem_range_self j)) (subset_convexHull ℝ _ (mem_range_self k)) hx,?_⟩
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t,_,rfl⟩ := hx
    change b.coord i (lineMap (b j) (b k) t) = 0
    simp [hcoord,hij,hik]

end TriLower

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- A diameter presented as two points of an equilateral triangle is one of its sides. -/
theorem full_edge_frame {s : ℝ} {T : Set Plane} (hs : IsEquilateralTriangle s T)
    {A B : Plane} (hA : A ∈ T) (hB : B ∈ T) (hAB : dist A B = s) :
    ∃ C, dist C A = s ∧ dist C B = s ∧ T = convexHull ℝ {A,B,C} := by
  obtain ⟨h,p,q,r,hpq,hqr,hrp,rfl⟩ := hs
  have hpa := corner_of_full_distance h hpq hqr hrp hA hB hAB
  have hpb := corner_of_full_distance h hpq hqr hrp hB hA ((dist_comm _ _).trans hAB)
  have ne : A ≠ B := dist_pos.mp (hAB ▸ h)
  have rot (x y z : Plane) : ({x,y,z} : Set Plane) = {y,z,x} := by
    ext w; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  have swap (x y z : Plane) : ({x,y,z} : Set Plane) = {y,x,z} := by
    ext w; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  simp only [mem_insert_iff,mem_singleton_iff] at hpa hpb
  rcases hpa with ep|ep|ep <;> rcases hpb with eq|eq|eq <;> subst A <;> subst B <;> first
    | contradiction
    | exact ⟨r,hrp,(dist_comm _ _).trans hqr,rfl⟩
    | exact ⟨r,(dist_comm _ _).trans hqr,hrp,congrArg (convexHull ℝ) (swap _ _ _)⟩
    | exact ⟨p,hpq,(dist_comm _ _).trans hrp,congrArg (convexHull ℝ) (rot _ _ _)⟩
    | exact ⟨p,(dist_comm _ _).trans hrp,hpq,congrArg (convexHull ℝ) ((rot _ _ _).trans (swap _ _ _))⟩
    | exact ⟨q,hqr,(dist_comm _ _).trans hpq,congrArg (convexHull ℝ) (rot _ _ _).symm⟩
    | exact ⟨q,(dist_comm _ _).trans hpq,hqr,congrArg (convexHull ℝ) ((rot _ _ _).symm.trans (swap _ _ _))⟩

theorem other_apex {s : ℝ} {A B C D : Plane} (h : 0 < s) (hab : dist A B = s)
    (hca : dist C A = s) (hcb : dist C B = s) (hda : dist D A = s) (hdb : dist D B = s) :
    D = C ∨ D = A+B-C := by
  have hab' : A ≠ B := dist_pos.mp (hab ▸ h)
  have hne : C ≠ A+B-C := by
    intro e
    have v : A-B = (2:ℝ) • (C-B) := by
      calc
        A-B = (A+B-C) + C - B - B := by abel
        _ = _ := by rw [←e,two_smul]; abel
    rw [dist_eq_norm,v,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
      ← dist_eq_norm,hcb] at hab
    linarith
  have hA : dist (A+B-C) A = s := by
    rw [dist_eq_norm,show A+B-C-A=B-C by abel,← dist_eq_norm, dist_comm,hcb]
  have hB : dist (A+B-C) B = s := by
    rw [dist_eq_norm,show A+B-C-B=A-C by abel,← dist_eq_norm, dist_comm,hca]
  exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp [Plane])
    hab' hne hca hA hda hcb hB hdb

/-- Two different equilateral tiles sharing a full edge are point reflections of each other. -/
theorem full_edge_reflection {s : ℝ} {U V : Set Plane} (hu : IsEquilateralTriangle s U)
    (hv : IsEquilateralTriangle s V) (hne : U ≠ V) {A B : Plane} (ha : A ∈ U ∩ V)
    (hb : B ∈ U ∩ V) (hab : dist A B = s) : V = (fun x => A+B-x) '' U := by
  obtain ⟨C,hca,hcb,hU⟩ := full_edge_frame hu ha.1 hb.1 hab
  obtain ⟨D,hda,hdb,hV⟩ := full_edge_frame hv ha.2 hb.2 hab
  have apex := (other_apex hu.1 hab hca hcb hda hdb).resolve_left
    (fun e => hne (hU.trans (e ▸ hV.symm)))
  let g : Plane →ᵃ[ℝ] Plane :=
    { toFun := fun x => A+B-x, linear := -LinearMap.id
      map_vadd' := by intro p v; change A+B-(v+p) = -v+(A+B-p); abel }
  change V = g '' U
  rw [hU,hV,AffineMap.image_convexHull]
  simp only [image_insert_eq,image_singleton]
  change convexHull ℝ {A,B,D} = convexHull ℝ {A+B-A,A+B-B,A+B-C}
  rw [show A+B-A=B by abel, show A+B-B=A by abel, ← apex]
  congr 1
  exact Set.insert_comm _ _ _

/-- The two distinct full-edge neighbors of a single equal-sized tile differ by a translation. -/
theorem neighbors_translate {s : ℝ} {U V W : Set Plane}
    (hu : IsEquilateralTriangle s U) (hv : IsEquilateralTriangle s V) (hw : IsEquilateralTriangle s W)
    (huv : U ≠ V) (huw : U ≠ W) {A B C D : Plane}
    (hA : A ∈ U ∩ V) (hB : B ∈ U ∩ V) (hab : dist A B = s)
    (hC : C ∈ U ∩ W) (hD : D ∈ U ∩ W) (hcd : dist C D = s) :
    ∃ v : Plane, W = (fun x => x+v) '' V := by
  refine ⟨(C+D)-(A+B),?_⟩
  rw [full_edge_reflection hu hv huv hA hB hab,full_edge_reflection hu hw huw hC hD hcd,
    Set.image_image]
  apply Set.image_congr
  intro x _
  abel

end TriLower

open Set OMA.S_oeis_a290653
namespace TriLower

private theorem equilateral_dist_upper {s : ℝ} {U : Set Plane} (hu : IsEquilateralTriangle s U)
    {p q : Plane} (hp : p ∈ U) (hq : q ∈ U) : dist p q ≤ s := by
  obtain ⟨hs,A,B,C,hAB,hBC,hCA,rfl⟩ := hu
  exact dist_le_side hs.le hAB hBC hCA hp hq

theorem three_residual_translates {s : Fin 3 → ℝ} {T : Fin 3 → Set Plane}
    (ht : ∀ i, IsEquilateralTriangle (s i) (T i))
    (hd : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (hc : Convex ℝ (⋃ i, T i)) (v : Fin 5 → Plane) (hv : Function.Injective v)
    (he : ∀ i, v i ∈ (⋃ j, T j).extremePoints ℝ) :
    ∃ i j : Fin 3, i ≠ j ∧ ∃ w : Plane, T j = (fun x => x+w) '' T i := by
  obtain ⟨i,a,c,hia,hic,hac,_,hR,hsc,⟨A,hA,B,hB,hab⟩,b,j,hi,hbd,hcut,hface⟩ :=
    ear_of_five_extreme_in_three ht hd hc v hv he
  let R := T a ∪ T c
  let f := b.coord j
  have cv (k : Fin 3) : Convex ℝ (T k) := by
    obtain ⟨_,_,_,_,_,_,_,hh⟩ := ht k
    rw [hh]
    exact convex_convexHull ..
  have neq (k l : Fin 3) (h : k ≠ l) : T k ≠ T l := by
    intro hh
    obtain ⟨x,hx⟩ := equilateral_interior_nonempty (ht k)
    exact disjoint_left.mp (hd k l h) hx (hh ▸ hx)
  obtain ⟨C,hca,hcb,tA⟩ := full_edge_frame (ht a) hA.1 hB.1 hab
  have TC : IsEquilateralTriangle (s a) (T c) := hsc ▸ ht c
  obtain ⟨D,hda,hdb,tC⟩ := full_edge_frame TC hA.2 hB.2 hab
  have ap := (other_apex (ht a).1 hab hca hcb hda hdb).resolve_left
    (fun eq => neq a c hac (tA.trans (eq ▸ tC.symm)))
  have diag : C+D = A+B := by rw [ap]; abel
  let Q := ({A,B,C,D} : Set Plane)
  have C0 : C ∈ T a := tA ▸ subset_convexHull ℝ _ (by simp)
  have D0 : D ∈ T c := tC ▸ subset_convexHull ℝ _ (by simp)
  have hRq : R = convexHull ℝ Q := by
    apply Subset.antisymm
    · change T a ∪ T c ⊆ _
      rw [tA,tC]
      apply union_subset <;> apply convexHull_mono <;> intro p hp <;>
        rcases hp with rfl|rfl|rfl <;> simp [Q]
    · apply convexHull_min _ hR
      intro p hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact Or.inl hA.1
      · exact Or.inl hB.1
      · exact Or.inl C0
      · exact Or.inr D0
  have hnon (z : Plane) (hz : z ∈ R) : f z ≤ 0 := (hcut ▸ (show z ∈ T a ∪ T c from hz)).2
  have hneg : ∃ z ∈ R, f z < 0 := by
    by_contra! H
    have incl : T a ⊆ T i := by
      intro z hz
      have hzR : z ∈ R := Or.inl hz
      have hf : f z = 0 := le_antisymm (hnon z hzR) (H z hzR)
      have h : z ∈ R ∩ {w | f w = 0} := ⟨hzR,hf⟩
      exact (show z ∈ T i ∩ {w | f w = 0} from hface ▸ h).1
    obtain ⟨z,hz⟩ := equilateral_interior_nonempty (ht a)
    exact disjoint_left.mp (hd i a hia) (interior_mono incl hz) hz
  obtain ⟨k,l,hjk,hjl,hkl⟩ : ∃ k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l := by fin_cases j <;> decide
  have face : R ∩ {z | f z=0} = segment ℝ (b k) (b l) :=
    hface.trans ((congrArg (· ∩ {z | f z=0}) hi).trans (triangle_coordinate_face b hjk hjl hkl))
  have mbk : b k ∈ R ∩ {z | f z=0} := face ▸ left_mem_segment ℝ _ _
  have mbl : b l ∈ R ∩ {z | f z=0} := face ▸ right_mem_segment ℝ _ _
  obtain ⟨p,hp,q,hq,hp0,hq0,seg⟩ := lozenge_face diag f
    (fun z hz => hnon z (hRq ▸ subset_convexHull ℝ Q hz)) (hRq ▸ hneg)
    (hRq ▸ mbk.1) (hRq ▸ mbl.1) mbk.2 mbl.2 (dist_pos.mp ((hbd k l hkl) ▸ (ht i).1))
  have serr : R ∩ {z | f z=0} = segment ℝ p q := (congrArg (· ∩ {z | f z=0}) hRq).trans seg
  have pei : p ∈ T i := (show p ∈ T i ∩ {z | f z=0} from hface ▸ (serr ▸ left_mem_segment ℝ p q)).1
  have qei : q ∈ T i := (show q ∈ T i ∩ {z | f z=0} from hface ▸ (serr ▸ right_mem_segment ℝ p q)).1
  have pc : p ∈ T a ∩ T c := by rcases hp with rfl|rfl <;> assumption
  have pq : dist p q = s a := by
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> rw [dist_comm] <;> assumption
  have finish (u m : Fin 3) (hui : u ≠ i) (hmi : m ≠ i) (hum : u ≠ m)
      (su : s u = s a) (sm : s m = s a) (ha : A ∈ T u ∩ T m) (hb : B ∈ T u ∩ T m)
      (hpu : p ∈ T u) (hqu : q ∈ T u) :
      ∃ i j : Fin 3, i ≠ j ∧ ∃ w : Plane, T j = (fun x => x+w) '' T i := by
    have su' : IsEquilateralTriangle (s a) (T u) := su ▸ ht u
    have sm' : IsEquilateralTriangle (s a) (T m) := sm ▸ ht m
    have incl := (cv u).segment_subset hpu hqu
    have ub := equilateral_dist_upper su' (incl (serr ▸ mbk)) (incl (serr ▸ mbl))
    have lb := equilateral_dist_upper (ht i) pei qei
    have si : s i = s a := by rw [hbd k l hkl] at ub; rw [pq] at lb; exact le_antisymm ub lb
    exact ⟨m,i,hmi,neighbors_translate su' sm' (si ▸ ht i) (neq u m hum) (neq u i hui)
      ha hb hab ⟨hpu,pei⟩ ⟨hqu,qei⟩ pq⟩
  rcases hq with rfl|rfl
  · exact finish a c hia.symm hic.symm hac rfl hsc.symm hA hB pc.1 C0
  · exact finish c a hic.symm hia.symm hac.symm hsc.symm rfl ⟨hA.2,hA.1⟩ ⟨hB.2,hB.1⟩ pc.2 D0

end TriLower

open Set OMA.S_oeis_a290653
namespace TriLower

/-- Six equilateral tiles cannot form a perfect dissection. -/
theorem not_six : ¬ HasPerfectDissection 6 := by
  intro h
  obtain ⟨s,T,ht,hd,hperfect,hc,v,hv,he⟩ := six_residual_three h
  obtain ⟨i,j,hij,w,hw⟩ := three_residual_translates ht hd hc v hv he
  exact hperfect i j hij w hw

end TriLower

theorem OMA.solution : OMA.R_oeis_a290653_R1_H2_R1.H1 := by
  intro n hn hsmall
  interval_cases n <;> first
    | exact TriLower.not_two
    | exact TriLower.not_three
    | exact TriLower.not_four
    | exact TriLower.not_five
    | exact TriLower.not_six
