import A211384Track22FiniteTieFundScale

/-!
# A cluster of costs exceeding any fixed power of the deleted primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_set_sparse (hx : 6≤x) (hl : ∀ d∈l, Removed 2 x d)
    (hc : ¬IsPrime x) (he : ¬TieCluster x l) :
    SpanSparse l ∧ SpanAllow (x-1) l := by
  refine ⟨?_,?_,?_⟩
  · intro d hd i hi j hj hji hid hf
    exact Nat.le_of_not_lt fun hv=>he (.inr ⟨d,hd,i,hi,j,hj,hji,hid,hf,hv⟩)
  · intro i hi
    obtain ⟨p,hp,hp',hp''⟩ := hl i hi
    have := hp.large
    have := Nat.pos_of_mul_pos_left (by omega : 0<p*i)
    have := Nat.mul_le_mul_right i (by omega : 3≤p)
    have : i≠1 := by intro h₁;rw [h₁,Nat.mul_one] at hp'';exact hc (hp''.symm ▸ hp)
    omega
  intro i hi j hj hv
  exact tie_pair_clear (by omega) (hl i hi) (hl j hj) hv (fun h₁=>he (.inl ⟨i,hi,j,hj,h₁⟩))

theorem Prior.tie_poly_sparse (h : Prior n) (hw : TieScale n x k)
    (hc : ¬IsPrime x) (f : Nat → Nat) (ho : l.Pairwise (· > ·))
    (hl : ∀ d∈l, Removed 2 x d) (hf : ∀ d∈l, f d≤Q 2 d)
    (he : ¬TieCluster x (tieBigCost x k f l)) :
    3*(l.map f).prod≤a (x-1) := by
  have hx := hw.1
  have hn := hw.2.1
  have h₁ : ∀ d∈tieBigCost x k f l, d∈l ∧ x≤d^3 := by
    intro d hd
    obtain ⟨hd,he⟩ := List.mem_filter.mp hd
    exact ⟨hd,(of_decide_eq_true he).2⟩
  obtain ⟨hs,ha⟩ := tie_set_sparse hx (fun d hd=>hl d (h₁ _ hd).1) hc he
  have hb := fun {v}=>hw.bound (v:=v) f ho hl hf
  have ht := h.tie_sparse_list hs (ho.filter _) (hb (.inl rfl))
    (fun d hd=>hb (.inr ⟨hl d (h₁ d hd).1,(h₁ d hd).2⟩)) (by omega) ha
  have h₂ := tie_big_fee f (l:=tieBigCost x k f l) (fun d hd=>hf d (h₁ d hd).1)
  have h₃ := tie_light_product f (by omega : 0<x) (l:=tieSmallCost x k f l) (k:=k)
    (ho.filter _) (fun d hd=>hl d (List.mem_filter.mp hd).1)
    (fun _ hd=>of_decide_eq_true (List.mem_filter.mp hd).2)
  rw [tie_split_cost x k f l]
  apply Nat.le_trans _ ht
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul h₂ h₃))) (Nat.le_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.tie_set_sparse
#print axioms A211384Rounding.Prior.tie_poly_sparse
