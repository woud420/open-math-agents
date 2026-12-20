import A211384Track22FiniteTieFundShare

/-!
# Only prime deletions chosen by an optimal cover can obstruct a high common divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def TieCluster (x : Nat) (l : List Nat) :=
    (∃ i∈l, ∃ j∈l, x=3*i ∧ x=5*j) ∨
    (∃ d∈l, ∃ i∈l, ∃ j∈l, j< i ∧ i<d ∧ i<2*j ∧ d<6*i)

theorem tie_pair_clear (hx : 0<x) (hi : Removed 2 x i) (hj : Removed 2 x j)
    (hh : j< i) (he : ¬(x=3*i ∧ x=5*j)) :
    SpanPair (x-1) i j := by
  obtain ⟨r,hr,hr',hr''⟩ := hi
  obtain ⟨s,hs,hs',hs''⟩ := hj
  have h₁ := span_remove_lt hx hr'' hs'' hh
  have h₂ := hr.large
  have h₃ := lane_small_prime hs (by omega)
  have h₄ : r=3 ∨ r=5 ∨ 7≤r := by
    by_cases h₄ : r≤3
    · omega
    have := lane_small_prime hr (by omega)
    omega
  have h₅ : r=3 → s≠5 := by
    intro h₅ h₆
    subst r s
    exact he ⟨hr'',hs''⟩
  have h₆ := Nat.pos_of_mul_pos_left (by omega : 0<r*i)
  have h₇ := Nat.pos_of_mul_pos_left (by omega : 0<s*j)
  unfold SpanPair
  by_cases h₈ : 2*r≤s
  · have := span_room_le (by omega : 0<r) hr'' hs'' (by omega : 2*r≤1*s)
    omega
  by_cases h₉ : 7≤r
  · have := Nat.mul_le_mul_right i h₉
    omega
  have := span_room_le (by omega : 0<s) hs'' hr'' (by omega : 2*s≤3*r)
  have := Nat.mul_le_mul_right j (by omega : 7≤s)
  omega

theorem TieBasis.cluster (h : TieBasis 2 x (Q 2 x/y) l) (hh : Prior n)
    (hx : 3≤x) (hc : ¬IsPrime x) (hn : x≤n)
    (hy : y∣Q 2 x) (hu : a (x-1)<3*y) :
    TieCluster x l := by
  by_contra! he
  have hr := h.reverses (by decide) (by omega) hy
  have hl : ∀ d∈l.reverse, Removed 2 x d :=
    fun d hd=>h.deleted d (List.mem_reverse.mp hd)
  have hs : SpanSparse l.reverse := by
    intro d hd i hi j hj hji hid hf
    exact Nat.le_of_not_lt fun hv=>he (.inr ⟨d,List.mem_reverse.mp hd,i,List.mem_reverse.mp hi,
      j,List.mem_reverse.mp hj,hji,hid,hf,hv⟩)
  have ha : SpanAllow (x-1) l.reverse := by
    constructor
    · intro i hi
      obtain ⟨p,hp,hp',hp''⟩ := hl i hi
      have := hp.large
      have := Nat.pos_of_mul_pos_left (by omega : 0<p*i)
      have := Nat.mul_le_mul_right i (by omega : 3≤p)
      have : i≠1 := by intro h₁;rw [h₁,Nat.mul_one] at hp'';exact hc (hp''.symm ▸ hp)
      omega
    intro i hi j hj hv
    exact tie_pair_clear (by omega) (hl i hi) (hl j hj) hv (fun h₁=>he (.inl
      ⟨i,List.mem_reverse.mp hi,j,List.mem_reverse.mp hj,h₁⟩))
  have hv := hh.span_sparse_list hs (List.pairwise_reverse.mpr h.sorted) (by omega) (by omega) ha
  rw [show a 2=3 by decide,Nat.mul_comm] at hv
  omega

end A211384Rounding
#print axioms A211384Rounding.tie_pair_clear
#print axioms A211384Rounding.TieBasis.cluster
