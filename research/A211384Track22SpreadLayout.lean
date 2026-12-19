import A211384Track22SpreadCover
import A211384Track22JointManyRestData
import A211384Track22JointManyLeast

/-!
# Bounding the least prime when all complementary factors are large
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A F R S H s : Nat} {l : List Nat}

theorem SpreadRow.layout_data (f : SpreadRow n b p A w)
    (hs : l.Pairwise (fun i j=>j<i)) (hl : ∀ d∈l, Removed p A d ∧ 10^10≤d) :
    ManyData b p A l := by
  have h (i) (hi : i∈manyRows p A l) := live_rows (fun i hi=>(hl i hi).1) hi
  have hedge (i) (hi : i∈manyRows p A l) (j) (hj : j∈manyRows p A l)
      (he : i<j) (hf : ¬9*i≤2*j) := f.edge (h i hi) (h j hj) ⟨by omega,by omega,by omega⟩
  apply f.data hs hl
  by_cases hm : ∃ i j, RowEdge p A i j
  · right
    obtain ⟨u,v,hg⟩ := hm
    rcases hg with ⟨hp,r,s,d,x,hr,ht,_,he,hf,h₁,_,_,_,hv⟩|⟨hp,r,d,hr,hn,he,h₁,_⟩
    · refine .inl ⟨hp,d,x,?_,fun i hi=>f.other (h i hi) hp hr ht he hf hv⟩
      intro i hi j hj ha hb hc
      apply Nat.le_of_not_gt
      intro hh
      have := (hedge i hi j hj hc (Nat.not_le_of_gt hh)).hit_one hp hr he h₁
      omega
    refine .inr ⟨hp,d,?_,?_⟩
    · intro i hi j hj ha hb hc
      apply Nat.le_of_not_gt
      intro hh
      have := (hedge i hi j hj hc (Nat.not_le_of_gt hh)).hit_two hp hr he h₁ hn
      omega
    intro i hi
    rcases f.unit (Nat.dvd_trans (hl i hi).1.dvd (Nat.dvd_mul_left A p)) with hx|hx
    · exact .inl hx
    exact .inr (by rw [Nat.mul_mod,hp,hx])
  left
  intro i hi j hj _ _ hc
  exact Nat.le_of_not_gt (fun hh=>hm ⟨i,j,hedge i hi j hj hc (Nat.not_le_of_gt hh)⟩)

theorem AboveTwo.spread_least (hg : AboveTwo) (b c : Nat) :
    ∃ t, ∀ n p A w, SpreadRow n b p A w → a (p*A)≤c*modulus (p*A) → t≤p*A →
      p.log2<100000000000 := by
  obtain ⟨t,ht⟩ := hg.many_least b c (10^10)
  refine ⟨t,?_⟩
  intro n p A w f hm hy
  apply ht n p A f.toOddBand f.prime f.first hm hy
  intro l hs hl
  exact f.layout_data (List.pairwise_reverse.mpr hs)
    (fun d hd=>(hl d).mp (List.mem_reverse.mp hd))

end A211384Rounding
#print axioms A211384Rounding.SpreadRow.layout_data
#print axioms A211384Rounding.AboveTwo.spread_least
