import A211384Track22FiniteSquareCostBits

/-!
# A sharper exception count at prescribed divisors

Use the logarithmic charge for the exceptional primes and require
the equalities only on divisors of d. This replaces the factor
Q_z(q) by its binary length and a fixed power of the ceiling
when d is fixed.
-/
namespace A211384Rounding

open Finset

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def StationaryDiv (q z d p : Nat) :=
  IsPrime p ∧ 2*q<p ∧ d*p<q*z ∧
    ∀ i, i∣d → Q i (p-1)=Q i p

private theorem Peak.mesh_bad (h : Peak 2 q z) (hd : 0<d) (hz : 2^(24*d+1)≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q) (hp : p∈stationaryPrimes q z d)
    (ht : ¬StationaryDiv q z d p) :
    ∃ f : Nat × Nat × Nat × Nat, f∈range z ×ˢ range (d+1) ×ˢ range (Nat.log 2 (Q z q)+1) ×ˢ range (2*meshCharge z d) ∧
      StationaryFail q z f.1 f.2.1 p ∧ f.2.2=meshTag z d f.1 f.2.1 p := by
  have hr := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 25≤24*d+1)) hz
  obtain ⟨hp,hl,k,hk,hi,hj,hx,hy,ha,_⟩ := (h.pack_stationary_many hd hz hb hs hf he hq).2 p hp
  have hh : ¬∀ i, i∣d → Q i (p-1)=Q i p := fun hu=>ht ⟨hp,hl,Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right p (Nat.le_of_dvd hi hk)) hy,hu⟩
  push Not at hh
  obtain ⟨i,hd',hw⟩ := hh
  have hh' : StationaryFail q z k i p := ⟨hp,hl,hx,hy,ha,Nat.dvd_trans hd' hk,hw⟩
  have hu := h.mesh_bound (d:=d) (by omega) hb hs hf hq hh'
  have hv := Nat.le_of_dvd hd hd'
  exact ⟨(k,i,meshTag z d k i p),mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
    mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),hu⟩⟩,hh',rfl⟩

theorem Peak.pack_mesh_charge (h : Peak 2 q z) (hd : 0<d) (hz : 2^(24*d+1)≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q) :
    ∃ S : Finset Nat, (∀ p∈S, StationaryDiv q z d p) ∧
      q≤(Nat.log 2 q+1)*(S.card+z*((d+1)*((Nat.log 2 (Q z q)+1)*(2*meshCharge z d)))) := by
  classical
  have hr := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 25≤24*d+1)) hz
  let S := stationaryPrimes q z d
  let F := S.filter (fun p=>¬StationaryDiv q z d p)
  let T := range z ×ˢ range (d+1) ×ˢ range (Nat.log 2 (Q z q)+1) ×ˢ range (2*meshCharge z d)
  have aux (p : Nat) (hp : p∈F) :
      ∃ f : Nat × Nat × Nat × Nat, f∈T ∧ StationaryFail q z f.1 f.2.1 p ∧
        f.2.2=meshTag z d f.1 f.2.1 p :=
    h.mesh_bad hd hz hb hs hf he hq (mem_filter.mp hp).1 (mem_filter.mp hp).2
  choose! f hh using aux
  have inj {p r} (hp : p∈F) (ht : r∈F) (hy : f p=f r) : ¬p<r := by
    intro hl
    obtain ⟨hv,hm,hn⟩ := hh p hp
    obtain ⟨_,hi,hj⟩ := hh r ht
    rw [hy] at hm hn
    rw [hy] at hv
    have hu := mem_range.mp (mem_product.mp (mem_product.mp hv).2).1
    exact h.mesh_unique (by omega) hb hs hf he hq hm hi hl (by omega : (f r).2.1≤d)
      (hn.symm.trans hj)
  have hu : F.card≤T.card := card_le_card_of_injOn f (fun p hp=>(hh p hp).1)
    (fun _ hp _ ht hy=> Nat.le_antisymm (Nat.le_of_not_lt (inj ht hp hy.symm))
      (Nat.le_of_not_lt (inj hp ht hy)))
  unfold T at hu
  rw [card_product,card_product,card_product,card_range,card_range,card_range,card_range] at hu
  refine ⟨S.filter (StationaryDiv q z d),fun _ hp=>(mem_filter.mp hp).2,?_⟩
  apply Nat.le_trans (h.pack_stationary_many hd hz hb hs hf he hq).1
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.le_of_eq (card_filter_add_card_filter_not
    (s:=S) (p:=StationaryDiv q z d)).symm) (Nat.add_le_add_left hu _)

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_mesh_charge
