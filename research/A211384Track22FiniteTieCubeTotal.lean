import A211384Track22FiniteTieCubeGain

/-!
# Total logarithmic contribution of reduced increments
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_gain_exponent (hx : 0<x) (hl : ∀ i∈l, 0< i ∧ i∣x)
    (ho : l.Pairwise (· > ·)) (p d : Nat) :
    ∃ l' : List Nat, l'.Pairwise (· < ·) ∧
      (∀ r∈l', ∃ i∈l, x=r*i ∧ r=x/i ∧ x/r=i) ∧
      tieGain p d l≤2^(l'.map (fun r=>(tieIncrement p d (x/r)).log2+1)).sum := by
  induction l with
  | nil => exact ⟨[],by simp,by simp,by simp [tieGain]⟩
  | cons i l ih =>
    obtain ⟨⟨hi,ht⟩,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ho,hv⟩ := List.pairwise_cons.mp ho
    obtain ⟨l',ho',hl',he⟩ := ih hl hv
    have hh : x/(x/i)=i := Nat.div_div_self ht hx.ne'
    refine ⟨x/i::l',List.pairwise_cons.mpr ⟨?_,ho'⟩,List.forall_mem_cons.mpr
      ⟨⟨i,List.mem_cons_self,(Nat.div_mul_cancel ht).symm,rfl,hh⟩,?_⟩,?_⟩
    · intro r hr
      obtain ⟨j,hj,he,_⟩ := hl' r hr
      exact span_remove_lt hx (Nat.div_mul_cancel ht).symm he (ho j hj)
    · intro r hr
      obtain ⟨j,hj,he⟩ := hl' r hr
      exact ⟨j,List.mem_cons_of_mem i hj,he⟩
    rw [List.map_cons,List.sum_cons,hh,Nat.pow_add]
    exact Nat.mul_le_mul Nat.lt_log2_self.le he

theorem tie_gain_bound (hx : 0<x) (hl : ∀ i∈l, 0< i ∧ i∣x)
    (ho : l.Pairwise (· > ·)) (p d : Nat)
    (hm : ∀ i∈l, 3≤x/i ∧ ¬2∣x/i ∧ (3∣x/i → x/i=3))
    (he : ∀ i∈l, ((tieIncrement p d i).log2+1)^3*(x/i)^4≤y^3) :
    tieGain p d l^125≤(2^y)^117 := by
  obtain ⟨l',ho',hl',ht⟩ := tie_gain_exponent hx hl ho p d
  have hh := tie_cube_odd (l:=l') (f:=fun r=>(tieIncrement p d (x/r)).log2+1) (y:=y) (by
    intro r hr
    obtain ⟨i,hi,_,he',hh⟩ := hl' r hr
    rw [hh,he']
    exact he i hi) ho' (by
      intro r hr
      obtain ⟨i,hi,_,he',_⟩ := hl' r hr
      rw [he']
      exact hm i hi)
  apply Nat.le_trans (Nat.pow_le_pow_left ht _)
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm y,Nat.mul_comm _ 125]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end A211384Rounding
#print axioms A211384Rounding.tie_gain_exponent
#print axioms A211384Rounding.tie_gain_bound
