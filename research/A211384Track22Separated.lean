import A211384Track22FourClash

/-!
# Spacing the large prime divisors of a low odd index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {l : List Nat}

def WideFactors (x t : Nat) := ∀ p q r, Factor x p → Factor x q → Factor x r →
  t≤p → p<q → 4≤r → p≠r → q≠r → 2*p<q

def LargeFactors (x t : Nat) (l : List Nat) :=
  l.Pairwise (· < ·) ∧ ∀ p∈l, Factor x p ∧ t≤p

theorem LargeFactors.filter (h : LargeFactors x t l) (f : Nat → Bool) :
    LargeFactors x t (l.filter f) :=
  ⟨h.1.filter _,fun p hp => h.2 p (List.mem_filter.mp hp).1⟩

theorem LargeFactors.space (h : LargeFactors x t l) (hw : WideFactors x t)
    (ht : 4≤t) (hl : 3≤l.length) : l.Pairwise (fun p q => 2*p<q) := by
  apply h.1.imp_of_mem
  intro p q hp hq he
  obtain ⟨hp',hp''⟩ := h.2 p hp
  obtain ⟨hq',_⟩ := h.2 q hq
  have hh : ∃ r∈l, p≠r ∧ q≠r := by
    apply Classical.byContradiction
    intro hn
    have hu : l ⊆ [p,q] := by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      by_cases hv : p=r
      · exact .inl hv.symm
      exact .inr (Classical.byContradiction fun hm => hn ⟨r,hr,hv,Ne.symm hm⟩)
    have hd : l.Nodup := h.1.imp (fun h => Nat.ne_of_lt h)
    have := hd.length_le_of_subset hu
    simp only [List.length_cons,List.length_nil] at this
    omega
  obtain ⟨r,hr,h₁,h₂⟩ := hh
  obtain ⟨hr',hr''⟩ := h.2 r hr
  exact hw p q r hp' hq' hr' hp'' he (by omega) h₁ h₂

theorem spaced_power (h : l.Pairwise (fun p q => 2*p<q))
    (hi : i<l.length) (hj : i+j<l.length) : 2^j*l[i]≤l[i+j] := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hk : i+j<l.length := by omega
    have he := List.pairwise_iff_getElem.mp h (i+j) (i+(j+1)) hk hj (by omega)
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (ih hk)) (Nat.le_of_lt he)

end A211384Rounding
#print axioms A211384Rounding.LargeFactors.space
#print axioms A211384Rounding.spaced_power
