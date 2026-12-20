import A211384Track22FiniteSpanGridChoose

/-!
# Counting the odd divisors around a single center
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat} {e : Finset Nat}

def SpanNeighbors (z r k : Nat) :=
  SpanOddDiv z r ∧ ∃ e : Finset Nat, k≤e.card ∧ ∀ i∈e, SpanNeighbor z r i

theorem span_grid_many (ht : 0<t)
    (hs : ∀ r∈e, SpanOddDiv z r ∧ t≤r ∧ r≤2^m*t)
    (hc : (m+1)*k<e.card) :
    ∃ r, t≤r ∧ SpanNeighbors z r k := by
  let S := Finset.Icc (Nat.log 2 t) (Nat.log 2 t+m)
  let f := Nat.log 2
  have hf : Set.MapsTo f e S := by
    intro x hx
    obtain ⟨_,hx',hx''⟩ := hs _ hx
    have h₀ := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self
      (by decide : 1<2) t) (Nat.pow_pos (n:=m) (by decide : 0<2))
    rw [←Nat.pow_add] at h₀
    have h₁ := Nat.log_lt_of_lt_pow (by omega : x≠0) (Nat.lt_of_le_of_lt hx'' h₀)
    exact Finset.mem_Icc.mpr ⟨Nat.log_mono_right hx',by unfold f;omega⟩
  have h₁ : ∃ i∈S,k<(e.filter (fun x=>f x=i)).card := by
    by_contra! h
    have h₂ := Finset.sum_le_card_nsmul S (fun i=>(e.filter (fun x=>f x=i)).card) k h
    rw [←Finset.card_eq_sum_card_fiberwise hf,smul_eq_mul] at h₂
    have h₃ : S.card=m+1 := by unfold S;rw [Nat.card_Icc];omega
    rw [h₃] at h₂
    omega
  obtain ⟨i,_,hi⟩ := h₁
  let l := e.filter (fun x=>f x=i)
  change k<l.card at hi
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (by omega : 0<l.card)
  have hr' := hs r (Finset.mem_filter.mp hr).1
  refine ⟨r,hr'.2.1,hr'.1,l.erase r,by have := Finset.card_erase_add_one hr;omega,?_⟩
  intro u hu
  obtain ⟨he,h₄⟩ := Finset.mem_erase.mp hu
  have hu' := hs u (Finset.mem_filter.mp h₄).1
  have hh : Nat.log 2 r=Nat.log 2 u :=
    (Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp h₄).2.symm
  have h₅ := Nat.lt_pow_succ_log_self (by decide : 1<2) u
  have h₆ := Nat.lt_pow_succ_log_self (by decide : 1<2) r
  rw [Nat.pow_succ',←hh] at h₅
  rw [Nat.pow_succ',hh] at h₆
  exact ⟨hu'.1,he,Nat.lt_of_lt_of_le h₅ (Nat.mul_le_mul_left _
    (Nat.pow_log_le_self _ (by omega))),Nat.lt_of_lt_of_le h₆
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega)))⟩

end A211384Rounding
#print axioms A211384Rounding.span_grid_many
