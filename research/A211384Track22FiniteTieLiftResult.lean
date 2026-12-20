import A211384Track22FiniteTieLiftDense

/-!
# Large independent costs above every earlier odd quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieRaised (x q k b : Nat) := ∃ (l : List Nat) (e : Nat → Nat),
    TieCluster x l ∧
    (∀ d∈l, Removed 2 x d ∧ x≤d^3 ∧ (x/d)^k*b<e d ∧ e d∣tieNet 2 q x d ∧
      e d∣deleted 2 (x/d) d ∧ e d∣tieShare 2 q x) ∧
    ∀ d∈l, ∀ i∈l, i≠d →
      Nat.Coprime (e d) (e i) ∧ e d∣H 2 (x/i) i ∧
      ∃ j, i=(x/d)*j ∧ d=(x/i)*j ∧ e d∣H 2 (x/i) j

theorem tie_raised_uniform (b k : Nat) (hb : 0<b) (ho : ¬2∣b) :
    ∃ w, ∀ n x q m, Prior n → w≤x → x≤n → 1<m → m^12≤x → 1<q → ¬IsPrime x →
      a (2*x)=modulus (2*x) → a (x-1)<3*(slots 2 q x+1) →
      TieRaised x q k (Q b m) := by
  obtain ⟨w,hw⟩ := tie_lift_uniform (k+k) b hb ho
  refine ⟨w+6,?_⟩
  intro n x q v h hx' hn hv hv' hq hc hm hu
  have hx : 0<x := by omega
  obtain ⟨s,m,hs,hd,hh⟩ := tie_lift_ready hx hm q k (Q b v)
  have hw' := hw n x v s h (by omega) hn hv hv' hs hd
  have hq' := q_pos hb (by omega : 0<v)
  have ht := tie_share_slots (by decide : 1<2) hq hx
  let f := tieCost 2 q x
  let l := tieBigCost x k f m
  have hl : ∀ d∈l, d∈m ∧ x≤d^3 := by
    intro d hd
    obtain ⟨hd,he⟩ := List.mem_filter.mp hd
    exact ⟨hd,(of_decide_eq_true he).2⟩
  refine ⟨l,tieMargin f m,tie_lift_dense hh h hw' hq hq' hc (by omega),?_,?_⟩
  · intro d hd
    obtain ⟨hd,hv⟩ := hl _ hd
    have he := hh.deleted d hd
    refine ⟨he,hv,hh.excess hx hq' (tie_cost_pos (by decide) hx) hd,?_,?_,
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
#print axioms A211384Rounding.tie_raised_uniform
