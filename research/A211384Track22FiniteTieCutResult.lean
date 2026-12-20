import A211384Track22FiniteTieCutLower

/-!
# Uniform obstruction from pairwise coprime contributions to both adjacent rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieIndependent (x q k : Nat) := ∃ (l : List Nat) (e : Nat → Nat),
    TieCluster x l ∧
    (∀ d∈l, Removed 2 x d ∧ x≤d^3 ∧ (x/d)^k<e d ∧ e d∣tieNet 2 q x d ∧
      e d∣deleted 2 (x/d) d ∧ e d∣tieShare 2 q x) ∧
    ∀ d∈l, ∀ i∈l, i≠d →
      Nat.Coprime (e d) (e i) ∧ e d∣H 2 (x/i) i ∧
      ∃ j, i=(x/d)*j ∧ d=(x/i)*j ∧ e d∣H 2 (x/i) j

variable {l : List Nat}

theorem tie_cut_pair (hx : 0<x) (hq : 1<q)
    (hd : Removed 2 x d) (he : Removed 2 x i) (hi : i∈l) (hne : i≠d) :
    ∃ j, i=(x/d)*j ∧ d=(x/i)*j ∧
      tieMargin (tieCost 2 q x) l d∣H 2 (x/i) j := by
  have h₁ := hd
  have h₂ := he
  obtain ⟨r,hr,_,hr'⟩ := h₁
  obtain ⟨s,hs,_,hs'⟩ := h₂
  have hr'' : x/d=r := by rw [hr',Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos hd.dvd hx)]
  have hs'' : x/i=s := by rw [hs',Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos he.dvd hx)]
  obtain ⟨j,hj⟩ := hd.divides_other hs hs' hne.symm hx
  have hf : i=r*j := Nat.mul_left_cancel (by have := hs.large;omega : 0<s)
    (hs'.symm.trans (by rw [hr',hj,Nat.mul_left_comm]))
  rw [hr'',hs'']
  exact ⟨j,hf,hj,tie_cost_below_surplus (by decide) hq hx hi hne hd he hs.large
    hj (by rw [hf];exact Nat.dvd_mul_left ..)⟩

theorem Prior.tie_independent (h : Prior n) (hw : TieScale n x (k+k))
    (hq : 1<q) (hc : ¬IsPrime x) (hm : a (2*x)=modulus (2*x))
    (hu : a (x-1)<3*tieShare 2 q x) :
    TieIndependent x q k := by
  obtain ⟨m,hh⟩ := tie_cut_exists (by have := hw.1;omega : 0<x) hm q k
  let f := tieCost 2 q x
  let l := tieBigCost x k f m
  have hx : 0<x := Nat.lt_of_lt_of_le (by decide : 0<6) hw.1
  have hl : ∀ d∈l, d∈m ∧ x≤d^3 := by
    intro d hd
    obtain ⟨hd,he⟩ := List.mem_filter.mp hd
    exact ⟨hd,(of_decide_eq_true he).2⟩
  refine ⟨l,tieMargin f m,tie_cut_dense hh h hw hq hc hu,?_,?_⟩
  · intro d hd
    obtain ⟨hd,hv⟩ := hl _ hd
    have he := hh.deleted d hd
    refine ⟨he,hv,hh.excess hx (tie_cost_pos (by decide) hx) hd,?_,?_,
      Nat.dvd_trans (residual_dvd ..) (residual_dvd ..)⟩
    · unfold f
      obtain ⟨r,hr,_,rfl⟩ := he
      exact tie_cost_gain (by decide) hq hr.large (Nat.pos_of_mul_pos_left hx) _
    unfold f
    obtain ⟨r,hr,_,rfl⟩ := he
    have ht := Nat.pos_of_mul_pos_left hx
    rw [Nat.mul_div_cancel _ ht]
    exact Nat.dvd_trans (residual_dvd ..) (tie_cost_delete (by decide) hq hr.large ht)
  intro d hd i hi hn
  have hd' := (hl d hd).1
  have hi' := (hl i hi).1
  refine ⟨tie_margin_coprime f hi' hd' hn (tie_cost_pos (by decide) hx)
    (tie_cost_pos (by decide) hx),?_,tie_cut_pair hx hq (hh.deleted _ hd') (hh.deleted _ hi')
      hi' hn⟩
  obtain ⟨s,hs,_,he⟩ := hh.deleted _ hi'
  rw [show x/i=s by rw [he,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<s*i))]]
  exact tie_cut_surplus hx hi' hn hs.large he

end A211384Rounding
#print axioms A211384Rounding.tie_cut_pair
#print axioms A211384Rounding.Prior.tie_independent
