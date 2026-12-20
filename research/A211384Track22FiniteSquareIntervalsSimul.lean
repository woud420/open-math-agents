import A211384Track22FiniteSquareIntervalsBits

/-!
# Long simultaneous equalities forced in a short terminal region
-/
namespace A211384Rounding

open Finset

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def meshLength (q z d : Nat) :=
  (d+1)*((Nat.log 2 (Q z q)+1)*(2*meshCharge z d))

def MeshRun (k d x y : Nat) :=
  ∀ i, 0 < i → i≤d → i∣k → 2*i≤k → ∀ t, x≤t → t≤y → Q i t=Q i x

theorem Peak.window_run (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q)
    (hw : ∀ x, u≤x → x≤u+w*(meshLength q z d+1) → MeshWindow q z k x) :
    ∃ x, u≤x ∧ x+w≤u+w*(meshLength q z d+1) ∧ MeshRun k d x (x+w) := by
  classical
  let S := range (meshLength q z d+1)
  let T := range (d+1) ×ˢ range (Nat.log 2 (Q z q)+1) ×ˢ range (2*meshCharge z d)
  let f := fun j=>u+w*j
  have hp : 0<packCeiling z := Nat.lt_of_lt_of_le (q_pos (by decide) (by decide))
    (h.pack_ceiling hz hb hs hf (by decide : 1<2) (by omega))
  have bound (j : Nat) (hj : j∈S) : u≤f j ∧ f j+w≤u+w*(meshLength q z d+1) := by
    have ht := Nat.mul_le_mul_left w (show j+1≤meshLength q z d+1 from mem_range.mp hj)
    rw [Nat.mul_succ] at ht
    unfold f;omega
  by_contra! hh
  have aux (j : Nat) (hj : j∈S) :
      ∃ g : Nat × Nat × Nat, g∈T ∧ 0<g.1 ∧ g.1∣k ∧ g.2=windowTag z d k g.1 (f j) ∧
        ∃ y, f j≤y ∧ y≤f j+w ∧ Q (k/g.1) (g.1*y)≤meshCharge z d*
          (Q (k/g.1) (g.1*f j)-Q (k/g.1) (g.1*y)) := by
    obtain ⟨hl,hr⟩ := bound j hj
    have hu := hh (f j) hl hr
    unfold MeshRun at hu
    push Not at hu
    obtain ⟨i,hi,hd,hm,hn,y,hy,ht,ha⟩ := hu
    have hx := hw (f j) hl (by omega)
    obtain ⟨r,hv,hs',hk,he'⟩ := h.window_diff hz hb hs hf he hq hx
      (hw y (by omega) (by omega)) hy hi hd hm hn (Ne.symm ha)
    exact ⟨(r,windowTag z d k r (f j)),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hs'),stationary_bits_lt
        (Nat.pow_pos hp) (Nat.le_of_lt (h.window_top hx hv hk).2)⟩,
      hv,hk,rfl,y,hy,ht,he'⟩
  choose! g hg using aux
  have inj {j r} (hj : j∈S) (hr : r∈S) (hy : g j=g r) : ¬j<r := by
    intro hl
    have hu := Nat.mul_le_mul_left w hl
    rw [Nat.mul_succ] at hu
    have hv : f j+w≤f r := by unfold f;omega
    obtain ⟨h₀,h₁⟩ := bound j hj
    obtain ⟨h₂,h₃⟩ := bound r hr
    obtain ⟨_,hi,hh,he',y,h₄,h₅,h₆⟩ := hg j hj
    have ha := (hg r hr).2.2.2.1
    rw [←hy] at ha
    exact h.window_distinct hz hb hs hf he (hw (f j) h₀ (by omega))
      (hw y (by omega) (by omega)) (hw (f j) h₀ (by omega))
      (hw (f r) h₂ (by omega)) (Nat.le_refl _) (by omega) hi hh h₆ (he'.symm.trans ha)
  have hu : S.card≤T.card := card_le_card_of_injOn g (fun j hj=>(hg j hj).1)
    (fun _ hj _ hr hy=> Nat.le_antisymm (Nat.le_of_not_lt (inj hr hj hy.symm))
      (Nat.le_of_not_lt (inj hj hr hy)))
  unfold S T meshLength at hu
  rw [card_product,card_product,card_range,card_range,card_range,card_range] at hu
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.window_run
