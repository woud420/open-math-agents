import A211384Track22Separated

/-!
# Nineteen large prime factors in one residue class are impossible
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {l : List Nat}

theorem LargeFactors.nineteen (h : LargeFactors x t l) (hw : WideFactors x t)
    (ht : 4≤t) (hn : NoWide x t)
    (ha : ∀ p∈l, p%15=k) (hk : (k*(k*(k*k)))%15=1) : l.length≤18 := by
  apply Nat.le_of_not_lt
  intro hl
  have hs := h.space hw ht (by omega)
  have hd (i) (hi : i<l.length) := h.2 l[i] (List.getElem_mem hi)
  have hm (i) (hi : i<l.length) := ha l[i] (List.getElem_mem hi)
  have hf (i j a) (hi : i<l.length) (hj : i+j<l.length) (ha : a≤2^j) :
      a*l[i]≤l[i+j] :=
    Nat.le_trans (Nat.mul_le_mul_right _ ha) (spaced_power hs hi hj)
  have h1 := hf 0 4 10 (by omega) (by omega) (by decide)
  have h2 := hf 4 2 3 (by omega) (by omega) (by decide)
  have h3 := hf 6 5 20 (by omega) (by omega) (by decide)
  have h4 := hf 11 2 3 (by omega) (by omega) (by decide)
  have h5 := hf 13 3 6 (by omega) (by omega) (by decide)
  have h6 := List.pairwise_iff_getElem.mp h.1 16 17 (by omega) (by omega) (by decide)
  have h7 := List.pairwise_iff_getElem.mp h.1 17 18 (by omega) (by omega) (by decide)
  apply hn _ _ _ _ _ _ _ _
    (hd 0 (by omega)).1
    (hd 4 (by omega)).1
    (hd 6 (by omega)).1
    (hd 11 (by omega)).1
    (hd 13 (by omega)).1
    (hd 16 (by omega)).1
    (hd 17 (by omega)).1
    (hd 18 (by omega)).1
    (hd 0 (by omega)).2 h1 h2 h3 h4 h5 h6 h7
  rw [Nat.mul_mod,hm 0 (by omega),Nat.mul_mod l[16],hm 16 (by omega),
    Nat.mul_mod l[17],hm 17 (by omega),hm 18 (by omega)]
  simpa only [Nat.mul_mod k (k*(k*k)) 15,Nat.mul_mod k (k*k) 15,Nat.mul_mod k k 15,
    show k%15=k by have := hm 0 (by omega);omega] using hk

end A211384Rounding
#print axioms A211384Rounding.LargeFactors.nineteen
