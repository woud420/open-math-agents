import A211384EdgeTailPrime

/-!
# A universal count on the exceptional primes

The strict drops can be injected into the five values 3,4,5,6,7.
Thus at least 193 different primes t give one of two explicit
patterns at (3t−1)/2.
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000

variable {m r s t N : ℕ}

def U (t : ℕ) := (3*t-1)/2

def Narrow (t : ℕ) :=
  let u := U t
  (mult 2 u=3 ∧ a u=a (u-1)+2 ∧ ¬u.Prime ∧
    (2∣u → a (t-1)%9=6)) ∨
  (u.Prime ∧ t%4=1 ∧ a u=a (u-1)+1 ∧
    (mult 2 u=6 ∨ mult 2 u=3 ∧ (3*t-2).Prime))

theorem tail_count (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N)
    (hr : r.Prime) (hs : s.Prime) (hl : m<r) (hj : r<s)
    (P : Finset ℕ) (hP : ∀ t∈P, t.Prime ∧ s<t ∧ 3*t≤4*m-2 ∧ ¬Narrow t) :
    P.card≤5 := by
  let W := fun t => mult 2 (U t)
  have h₀ {t : ℕ} (hh : t∈P) : 2*U t=3*t-1 := by
    obtain ⟨ht,hu,_⟩ := hP t hh
    obtain ⟨x,hx⟩ := ht.odd_of_ne_two (by omega)
    unfold U;omega
  have h₁ {t : ℕ} (hh : t∈P) : W t∈Icc 3 7 := by
    obtain ⟨hp,hu,hb,_⟩ := hP t hh
    obtain ⟨h₁,h₂,_⟩ := ratio_bounds hm ha hw ht hn he hr hs hp hl hj hu hb (h₀ hh)
    exact mem_Icc.mpr ⟨h₁,h₂⟩
  have h₂ {x y : ℕ} (hx : x∈P) (hy : y∈P) (hxy : x<y) : W y<W x := by
    obtain ⟨_,hx',_,_⟩ := hP x hx
    obtain ⟨hp,hu,hb,hnot⟩ := hP y hy
    have h₁ := h₀ hx
    have h₂ := h₀ hy
    have h₃ := tail_anti hm ha hw ht hn he hr hs hl hj (i:=U y-1) (j:=U y)
      (by omega) (by omega) (by omega)
    have h₄ : mult 2 (U y)< mult 2 (U y-1) :=
      lt_of_le_of_ne h₃ (fun h => hnot (prime_tail hm ha hw ht hn he hr hs hp hl hj hu hb h₂ h))
    exact h₄.trans_le (tail_anti hm ha hw ht hn he hr hs hl hj (i:=U x) (j:=U y-1)
      (by omega) (by omega) (by omega))
  have h₃ : Set.InjOn W (P : Set ℕ) := by
    intro x hx y hy hh
    rcases lt_trichotomy x y with h|h|h
    · exact ((h₂ hx hy h).ne' hh).elim
    · exact h
    exact ((h₂ hy hx h).ne hh).elim
  exact (card_le_card_of_injOn W (fun _ h => h₁ h) h₃).trans (by decide)

theorem tail_many (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N) :
    ∃ P : Finset ℕ, 193≤ P.card ∧ ∀ t∈P, t.Prime ∧ m<t ∧ 3*t≤4*m-2 ∧ Narrow t := by
  classical
  have hd : 5000000<2*m := lt_of_not_ge fun h => no_edge (by omega) h ha
  obtain ⟨f,hf⟩ := A211384EdgeBertrand.many (by omega : 2250000≤ m) (by decide : 201≤201)
  let S := (Icc (2:Fin 201) 199).map f.toEmbedding
  have h₀ : S.card = 198 := by unfold S;rw [card_map];decide
  have h₁ (t : ℕ) (ht : t∈S) : t.Prime ∧ m<t ∧ f 1<t ∧ 3*t≤4*m-2 := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ht
    have h := mem_Icc.mp hi
    have h₂ := f.strictMono (show i < 200 by omega)
    have h₃ := (hf 200).2.2
    exact ⟨(hf i).1,(hf i).2.1,f.strictMono (by omega),by change 3*f i≤4*m-2;omega⟩
  have h₂ := tail_count hm ha hw ht hn he (hf 0).1 (hf 1).1 (hf 0).2.1
    (f.strictMono (by decide)) (S.filter (fun t => ¬Narrow t)) (by
      intro t hh
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hh
      obtain ⟨hp,_,hl,hu⟩ := h₁ t h₃
      exact ⟨hp,hl,hu,h₄⟩)
  have h₃ := card_filter_add_card_filter_not (s:=S) Narrow
  refine ⟨S.filter Narrow,by omega,?_⟩
  intro t hh
  obtain ⟨hs,h₄⟩ := mem_filter.mp hh
  obtain ⟨hp,hl,_,hu⟩ := h₁ t hs
  exact ⟨hp,hl,hu,h₄⟩

#print axioms tail_count
#print axioms tail_many
end A211384Edge
