import A211384Track22FiniteTieSliceCost

/-!
# Every minimal multiplier cover of a high binary reset contains a cluster
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieMinimal.cluster (h : TieMinimal 2 q x b l) (hh : Prior n)
    (hw : TieScale n x (k+1+(k+1))) (hq : 1<q) (hc : ¬IsPrime x)
    (hm : a (2*x)=modulus (2*x)) (hb : 0<b) (hb' : b≤x) (hk : b≤2^k)
    (hu : a (x-1)<3*tieShare 2 q x) :
    TieCluster x (tieBigCost x (k+1) (Q 2) l) := by
  have hx := hw.1
  have hn := hw.2.1
  have ht := h.weight twoPrime hq (by omega) hm hb hk
  have hg : b*x^k≤x^(k+1) := by rw [Nat.pow_succ'];exact Nat.mul_le_mul_right _ hb'
  have ht' := Nat.le_trans ht (Nat.mul_le_mul_right _ hg)
  by_contra! he
  let f := Q 2
  have hf : ∀ d∈l, f d≤Q 2 d := fun _ _=>Nat.le_refl _
  have h₁ : ∀ d∈tieBigCost x (k+1) f l, d∈l ∧ x≤d^3 := by
    intro d hd
    obtain ⟨hd,he⟩ := List.mem_filter.mp hd
    exact ⟨hd,(of_decide_eq_true he).2⟩
  obtain ⟨hs,ha⟩ := tie_set_sparse hx (fun d hd=>h.deleted d (h₁ _ hd).1) hc he
  have hb : ∀ v, v=x-1 ∨ Removed 2 x v ∧ x≤v^3 →
      3*x^(k+1+(k+1))*((tieTinyCost x (k+1) f l).map f).prod≤a v := by
    intro v hv
    have ht : ∀ d∈tieTinyCost x (k+1) f l, d∈l ∧ d^3<x := by
      intro d hd
      obtain ⟨hd,he⟩ := List.mem_filter.mp hd
      exact ⟨hd,(of_decide_eq_true he).2⟩
    rcases tie_tiny_cost (by omega : 0<x) (l:=tieTinyCost x (k+1) f l) (h.sorted.filter _)
      (fun d hd=>h.deleted _ (ht _ hd).1) (fun d hd=>(ht d hd).2) with he|⟨d,he⟩
    · simp only [he,List.map_nil,List.prod_nil,Nat.mul_one]
      rcases hv with rfl|⟨hr,h₀⟩
      · have hh := Nat.mul_le_mul_left (x-1) (by omega : 2≤x-1)
        have hg := Nat.pow_le_pow_right (by omega : 0<x-1) (by decide : 2≤3)
        rw [Nat.pow_two] at hg
        exact hw.2.2.1 _ (by omega) (by omega)
      exact hw.2.2.1 _ (Nat.lt_of_lt_of_le (hr.lt (by omega)) hn) h₀
    obtain ⟨hd,hh⟩ := ht d (by rw [he];simp)
    have hd' := Nat.pos_of_dvd_of_pos (h.deleted d hd).dvd (by omega : 0<x)
    have hi : f d≤a (2*d) := Nat.le_trans (hf d hd) (Nat.div_le_self ..)
    simp only [he,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Nat.mul_one]
    apply Nat.le_trans (Nat.mul_le_mul_left _ hi)
    rcases hv with rfl|⟨hv,hu⟩
    · exact hw.2.2.2 _ d (by omega) hd' (tie_tiny_top hx hh)
    exact hw.2.2.2 _ d (Nat.lt_of_lt_of_le (hv.lt (by omega)) hn) hd'
      (tie_tiny_separated (by omega) (h.deleted _ hd) hv (by intro hg;rw [hg] at hh;omega) hh)
  have ht := hh.tie_sparse_list hs (h.sorted.filter _) (hb _ (.inl rfl))
    (fun d hd=>hb _ (.inr ⟨h.deleted d (h₁ d hd).1,(h₁ d hd).2⟩)) (by omega) ha
  have h₂ := tie_big_fee f (l:=tieBigCost x (k+1) f l) (fun d hd=>hf d (h₁ d hd).1)
  have h₃ := tie_light_product f (by omega : 0<x) (l:=tieSmallCost x (k+1) f l) (k:=k+1)
    (h.sorted.filter _) (fun d hd=>h.deleted d (List.mem_filter.mp hd).1)
    (fun _ hd=>of_decide_eq_true (List.mem_filter.mp hd).2)
  have h₄ := ht'
  apply Nat.not_lt_of_ge _ hu
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₄)
  unfold fee
  rw [tie_split_cost x (k+1) f l]
  apply Nat.le_trans _ ht
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul h₂ h₃)))) (Nat.le_of_eq (by ring))

end A211384Rounding
#print axioms A211384Rounding.TieMinimal.cluster
