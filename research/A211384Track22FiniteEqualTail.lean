import A211384Track22FiniteEqualOdd

/-!
# Three binary deletions beyond a smaller prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieLeast.delete_short (ht : TieLeast p (p*x)) (h : Prior n)
    (hx : 0<x) (hn : p*x≤n) (hs : SmallFour (p*x))
    (ho : l.Pairwise (· > ·)) (hl : ∀ i∈l, Removed p x i) (hk : l.length≤2*k) :
    fee p l≤a (p*x-1)^k := by
  have hv := lt_index ht.1.large hx
  have hu := h.least_delete_pairs ht hx hn hs ho hl
    (fun i hi=>le_trans ht.1.large.le (ht.large hs hx (hl i hi)) : ∀ i∈l,1≤ i) (by omega) hk
  rwa [show a 1=1 by decide,Nat.one_pow,Nat.mul_one] at hu

theorem TieLeast.even_tail (ht : TieLeast 2 (2*x)) (h : Prior n)
    (hx : 0<x) (hn : 2*x≤n) (hs : SmallFour (2*x))
    (ho : l.Pairwise (· > ·)) (hl : ∀ i∈l, Removed 2 x i)
    (hk : l.length≤2*k+3) (hd : Removed 2 x d) (hb : ∀ i∈l, i<d) :
    fee 2 l≤a (2*x-1)^(k+1) := by
  by_cases he : l.length≤2*(k+1)
  · exact ht.delete_short h hx hn hs ho hl he
  obtain ⟨i,j,u,e,hi,hj,hu,hij,hju,hoe,hle,rfl⟩ := delete_three_left ho hl (by omega)
  obtain ⟨r,s,t,w,hr,hs',ht',h₁,h₂,h₃,hw,hx',hi',hj',hu'⟩ :=
    delete_triple ht hx hi hj hu hij hju
  have h₄ := ht.large hs hx hi
  have h₅ := ht.large hs hx hj
  have h₆ := ht.large hs hx hu
  have h₇ : 11≤t := by
    obtain ⟨b,hb',hb'',he⟩ := hd
    have := delete_order ht (hb i (.head _)) he
      (show x=r*i by rw [hi',hx']) hb' hb''
    have := lane_small_prime hr (by omega)
    have := lane_small_prime hs' (by omega)
    have := lane_small_prime ht' (by omega)
    omega
  have hv := h.span_even_front_three hn (by omega : 1< i) (by omega : 1<j)
    hr hs' h₁ h₂ h₃ (by rw [hi',hx']) (by rw [hj',hx'];ac_rfl)
    (by rw [hu',hx'];ac_rfl) hju hij h₇
  have hh := ht.delete_short h hx hn hs hoe (fun i hi=>(hle i hi).1)
    (k:=k) (by simp at hk;omega)
  rw [fee_cons,fee_cons,fee_cons,Nat.pow_succ]
  exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul hh
    (le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<u))) hv))

end A211384Rounding
#print axioms A211384Rounding.TieLeast.delete_short
#print axioms A211384Rounding.TieLeast.even_tail
