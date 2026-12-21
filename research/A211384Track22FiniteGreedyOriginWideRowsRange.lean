import A211384Track22FiniteGreedyOriginWideRowsCoprime

/-!
# From pairwise coprime deletions in a single range to disjoint collisions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem origin_row_setup (hz : 0<z) (hu : 3≤u) (ho : ¬2∣u) (hg : v*v≤u) (hp : u*u*u≤p)
    (hc : 3≤K.card) (hf : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p<v*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s) :
    OriginRowDeletes p z u K ∧ p<z := by
  have hh {r s t : Nat} (hr : r∈K) (hs : s∈K) (ht : t∈K) (hrs : r≠s) (hrt : r≠t)
      (hst : s≠t) := origin_row_pair_fill hz hu hg hp (hf _ hr).2.2.2 (hf _ hs).2.2.2
        (hf _ ht).2.2.2 (hf _ hr).2.2.1 (hf _ hs).2.2.1 (hf _ ht).2.2.1
        (he _ hr _ hs hrs) (he _ hr _ ht hrt) (he _ hs _ ht hst)
  refine ⟨⟨by omega,ho,hp,fun r hr=>⟨(hf _ hr).1,(hf _ hr).2.1,(hf _ hr).2.2.1⟩,
    ?_,fun _ hr _ hs _ ht hrs hrt hst=>(hh hr hs ht hrs hrt hst).2.2.1⟩,?_⟩
  · intro r hr s hs hrs
    obtain ⟨t,ht,hrt,hst⟩ := origin_row_third hc r s
    have h₁ := hh hr hs ht hrs hrt hst
    exact ⟨h₁.1,h₁.2.1⟩
  obtain ⟨r,hr,s,hs,t,ht,hrs,hrt,hst⟩ := Finset.two_lt_card.mp hc
  exact (hh hr hs ht hrs hrt hst).2.2.2

theorem Peak.origin_row_range (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hu : 3≤u) (ho : ¬2∣u) (hg : v*v≤u) (hp : u*u*u≤p)
    (hc : 3≤K.card) (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p<v*r)
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hi : 0< i) (ha : 24*(i*i)≤p) (hl : 4*k≤K.card+1) (ht : 2*k≤ i+2)
    (hb : 4*(Nat.lcmUpto b^((p*p*z).log2+1))^3≤a (z-1)) :
    ∃ T,OriginRowPack (p*p*z) b k T := by
  obtain ⟨o,hz'⟩ := origin_row_setup (by omega : 0<z) hu ho hg hp hc hr he
  obtain ⟨L,hL,f⟩ := o.build h hz' hi ha
  exact f.pack h hz hs hf hh (by omega) ht hb

end A211384Rounding
#print axioms A211384Rounding.origin_row_setup
#print axioms A211384Rounding.Peak.origin_row_range
