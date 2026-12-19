import A211384Track22JointFiveSegment

/-!
# Counting all available centers above one interval endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A B C D E : Nat}

def fiveHits (x : Nat) (l : List Nat) :=
  (l.filter (fun i => decide (x≤4*i))).length

theorem five_hits_append {l s : List Nat} :
    fiveHits x (l++s) = fiveHits x l + fiveHits x s := by
  unfold fiveHits
  rw [List.filter_append,List.length_append]

theorem five_hits_head (h : x≤4*y) (l : List Nat) :
    fiveHits x (y::l)=fiveHits x l+1 := by
  simp only [fiveHits,List.filter_cons,decide_eq_true_eq,h,if_true,List.length_cons]

theorem five_hits (h₁ : 1≤j → x≤4*B) (h₂ : 2≤j → x≤4*C)
    (h₃ : 3≤j → x≤4*D) (h₄ : 4≤j → x≤4*E) (h : j≤4) :
    j≤fiveHits x [B,C,D,E] := by
  by_cases hu : j=0
  · omega
  rw [five_hits_head (h₁ (by omega))]
  by_cases hu' : j=1
  · omega
  rw [five_hits_head (h₂ (by omega))]
  by_cases hu'' : j=2
  · omega
  rw [five_hits_head (h₃ (by omega))]
  by_cases hu''' : j=3
  · omega
  rw [five_hits_head (h₄ (by omega))]
  omega

theorem FiveSpaced.hits {l : List Nat} (hs : FiveSpaced l)
    (hp : j≤fiveHits x l)
    (hc : ∀ i∈l, 1<i ∧ i≤A ∧ Q 2 i≤b) :
    FiveEnough b A j x := by
  unfold fiveHits at hp
  apply FiveSpaced.enough (List.Pairwise.filter _ hs) hp
  intro i hi
  obtain ⟨hh,hl⟩ := List.mem_filter.mp hi
  exact ⟨of_decide_eq_true hl,(hc _ hh).2⟩

def FiveTop (x i B C D E : Nat) :=
  (1≤i → x≤B) ∧ (2≤i → x≤C) ∧ (3≤i → x≤D) ∧ (4≤i → x≤E)

theorem FiveTop.hits (h : FiveTop x i B C D E) (hi : i≤4) :
    i≤fiveHits x [B,C,D,E] := by
  obtain ⟨_,_,_,_⟩ := h
  exact five_hits (by omega) (by omega) (by omega) (by omega) hi

def fiveLevel (p i j : Nat) := if p%3=1 then 2+i+j else 1+i+2*j

theorem FiveLayout.count (h : FiveLayout b p A B C D E)
    (hp : ¬3∣p) (hx : 10^10≤x) (ha : x≤A)
    (ht : FiveTop x i B C D E) (hf : FiveTop x j (B/p) (C/p) (D/p) (E/p))
    (hi : i≤4) (hj : j≤4) :
    FiveEnough b A (fiveLevel p i j) x := by
  have ht' := ht.hits hi
  have hf' := hf.hits hj
  have hs : i+1+j≤fiveHits x [A,B,C,D,E,B/p,C/p,D/p,E/p] := by
    rw [five_hits_head (by omega : x≤4*A)]
    change _≤fiveHits x ([B,C,D,E]++[B/p,C/p,D/p,E/p])+1
    rw [five_hits_append]
    omega
  unfold fiveLevel
  split
  · next he =>
    obtain ⟨hl,hg⟩ := h.extra he
    apply hl.hits
    · change _≤fiveHits x ([A,B,C,D,E,B/p,C/p,D/p,E/p]++[(A-1)/3])
      rw [five_hits_append,five_hits_head (by omega : x≤4*((A-1)/3))]
      omega
    have hv : ∀ i∈[(A-1)/3], 1<i ∧ i≤A ∧ Q 2 i≤b := by simp;omega
    exact List.forall_mem_append.mpr ⟨h.bounds,hv⟩
  obtain ⟨w,y,z,v,hl,h₁,h₂,h₃,h₄,hg⟩ := h.more (by omega)
  apply hl.hits
  · change _≤fiveHits x ([A,B,C,D,E,B/p,C/p,D/p,E/p]++[w,y,z,v])
    rw [five_hits_append]
    obtain ⟨_,_,_,_⟩ := hf
    have := five_hits (x:=x) (B:=w) (C:=y) (D:=z) (E:=v)
      (by omega) (by omega) (by omega) (by omega) hj
    omega
  exact List.forall_mem_append.mpr ⟨h.bounds,hg⟩

end A211384Rounding
#print axioms A211384Rounding.FiveSpaced.hits
#print axioms A211384Rounding.FiveLayout.count
