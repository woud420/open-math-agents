import A211384Track22FiniteTieSupplySelect

/-!
# Three incomparable large multipliers at deep sources
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieStrongTriple (p x b k : Nat) := ∃ (l : List Nat) (f : Nat → Nat),
  3≤l.length ∧ TieStrongSelect p x b k l ∧
  (∀ i∈l, TieStrong p x b k (f i) ∧ f i∣i) ∧
  (∀ i∈l, ∀ j∈l, i≠j → ¬f i∣j ∧ ¬f i∣f j ∧ ∀ m, (x/j)^m∣x → (x/j)^m∣f i)

theorem Prior.tie_supply_triple (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 1<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v) (hn : v<n)
    (hw : x≤w^(k+1)) (hb : 0<b)
    (hg : (tieOffset p (k+1) 8)^((k+2)*(k+1))<x)
    (ha : ∀ y, y<n → x≤(2*p+1)^8*y → (c*b^w)^2≤a y)
    (hc : a u*a v<c*modulus (p*x)) :
    TieStrongTriple p x b k := by
  obtain ⟨l,hl,he⟩ := tie_strong_select hp.1.large (by omega : 0<x) hb k
  have ht : 3≤l.length := by
    by_contra! ht
    obtain ⟨i,hi,hv⟩ := h.tie_supply_two hp hx hs hu hv hn hl.1 hl.2.1 (by omega)
      hw hb hg ha hc
    obtain ⟨j,hj,hh⟩ := hl.2.2 i hi
    exact hv j hj hh
  have hf : ∀ d, ∃ i, d∈l → TieStrong p x b k i ∧ i∣d ∧ ∀ j∈l, j≠d → ¬i∣j := by
    intro d
    by_cases hd : d∈l
    · obtain ⟨i,hi⟩ := he d hd
      exact ⟨i,fun _=>hi⟩
    exact ⟨0,fun h=>False.elim (hd h)⟩
  choose f hf using hf
  refine ⟨l,f,ht,hl,fun i hi=>⟨(hf _ hi).1,(hf _ hi).2.1⟩,?_⟩
  intro i hi j hj hn
  have hh := (hf _ hi).2.2 j hj hn.symm
  refine ⟨hh,fun h'=>hh (Nat.dvd_trans h' (hf j hj).2.1),?_⟩
  obtain ⟨s,hs,_,he⟩ := hl.2.1 _ hj
  rw [show x/j=s by rw [he,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<s*j))]]
  exact fun _ ht=>tie_full_power hs he (hf _ hi).1.1.2.1 hh ht

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_supply_triple
