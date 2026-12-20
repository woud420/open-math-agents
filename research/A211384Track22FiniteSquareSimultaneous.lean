import A211384Track22FiniteSquareChain

/-!
# Counting primes with simultaneous equalities on every divisor

The number of exceptions in stationaryPrimes is at most z² Q_z(q).
A triple consisting of a multiplier, a failing divisor, and a
quotient value immediately before a drop determines the prime.
-/
namespace A211384Rounding

open Finset

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def StationaryAll (q z d p : Nat) :=
  IsPrime p ∧ 2*q<p ∧
    ∃ k, d∣k ∧ 0<k ∧ 2*k<z ∧ q*(z-1)≤k*(p-1) ∧ k*p<q*z ∧
      ∀ i, i∣k → Q i (p-1)=Q i p

private theorem Peak.stationary_bad (h : Peak 2 q z) (hd : 0<d) (hz : 2^(24*d+1)≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q) (hp : p∈stationaryPrimes q z d)
    (ht : ¬StationaryAll q z d p) :
    ∃ f : Nat × Nat × Nat, f∈range z ×ˢ range z ×ˢ range (Q z q) ∧
      StationaryFail q z f.1 f.2.1 p ∧ f.2.2=Q (f.1/f.2.1) (f.2.1*(p-1)) := by
  have hr := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 25≤24*d+1)) hz
  obtain ⟨hp,hl,k,hk,hi,hj,hx,hy,ha,_⟩ := (h.pack_stationary_many hd hz hb hs hf he hq).2 p hp
  have hh : ¬∀ i, i∣k → Q i (p-1)=Q i p := fun hu=>ht ⟨hp,hl,k,hk,hi,hj,hx,hy,hu⟩
  push Not at hh
  obtain ⟨i,hd',hw⟩ := hh
  have hh' : StationaryFail q z k i p := ⟨hp,hl,hx,hy,ha,hd',hw⟩
  have hu := (h.pack_stationary_drop (by omega) hb hs hf hq hh').2
  have hv := Nat.le_of_dvd hi hd'
  exact ⟨(k,i,Q (k/i) (i*(p-1))),mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
    mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr hu⟩⟩,hh',rfl⟩

theorem Peak.pack_stationary_all (h : Peak 2 q z) (hd : 0<d) (hz : 2^(24*d+1)≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q) :
    ∃ S : Finset Nat, (∀ p∈S, StationaryAll q z d p) ∧
      q≤(Nat.log 2 q+1)*(S.card+z^2*Q z q) := by
  classical
  have hr := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 25≤24*d+1)) hz
  let S := stationaryPrimes q z d
  let F := S.filter (fun p=>¬StationaryAll q z d p)
  let T := range z ×ˢ range z ×ˢ range (Q z q)
  have aux (p : Nat) (hp : p∈F) :
      ∃ f : Nat × Nat × Nat, f∈T ∧ StationaryFail q z f.1 f.2.1 p ∧
        f.2.2=Q (f.1/f.2.1) (f.2.1*(p-1)) :=
    h.stationary_bad hd hz hb hs hf he hq (mem_filter.mp hp).1 (mem_filter.mp hp).2
  choose! f hh using aux
  have inj {p r} (hp : p∈F) (ht : r∈F) (hy : f p=f r) : ¬p<r := by
    intro hl
    obtain ⟨_,hm,hn⟩ := hh p hp
    obtain ⟨_,hi,hj⟩ := hh r ht
    rw [hy] at hm hn
    have := h.pack_stationary_unique (by omega) hb hs hf he hq hm hi hl
    omega
  have hu : F.card≤T.card := card_le_card_of_injOn f (fun p hp=>(hh p hp).1)
    (fun _ hp _ ht hy=> Nat.le_antisymm (Nat.le_of_not_lt (inj ht hp hy.symm))
      (Nat.le_of_not_lt (inj hp ht hy)))
  unfold T at hu
  rw [card_product,card_product,card_range,card_range,←Nat.mul_assoc,←Nat.pow_two] at hu
  refine ⟨S.filter (StationaryAll q z d),fun _ hp=>(mem_filter.mp hp).2,?_⟩
  apply Nat.le_trans (h.pack_stationary_many hd hz hb hs hf he hq).1
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.le_of_eq (card_filter_add_card_filter_not
    (s:=S) (p:=StationaryAll q z d)).symm) (Nat.add_le_add_left hu _)

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_stationary_all
