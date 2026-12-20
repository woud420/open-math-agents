import A211384Track22FiniteSpanGridWidth

/-!
# Count small odd divisors against the large prime factors still available
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {l e : Finset Nat}

theorem SpanLocal.count {B : Nat} (h : SpanLocal z B k) (ht : 0<t)
    (hs : ∀ r∈e, SpanOddDiv z r ∧ t≤r ∧ r≤2^m*t ∧ r≤B)
    : e.card≤(m+1)*k := by
  by_contra! hc
  let S := Finset.Icc (Nat.log 2 t) (Nat.log 2 t+m)
  let f := Nat.log 2
  have hf : Set.MapsTo f e S := by
    intro x hx
    obtain ⟨_,hx',hx'',_⟩ := hs _ hx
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
  have h₇ := Finset.card_erase_add_one hr
  apply Nat.not_lt_of_ge (by omega : k≤(l.erase r).card)
  apply h r hr'.2.2.2 hr'.1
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

theorem SpanLocal.small (h : SpanLocal z (B^2) k) :
    (spanSmall z B).card≤(2*B.log2+3)*k := by
  have h₀ := Nat.pow_le_pow_left (Nat.lt_log2_self (n:=B)).le 2
  rw [← Nat.pow_mul,Nat.mul_comm,Nat.mul_add,Nat.mul_one] at h₀
  apply Nat.le_trans _ (Nat.mul_le_mul_right k (by omega : 2*B.log2+2+1≤2*B.log2+3))
  apply h.count (by decide : 0<1)
  intro r hr
  obtain ⟨hu,hr'⟩ := Finset.mem_filter.mp hr
  have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  rw [Nat.mul_one]
  refine ⟨hr',Nat.le_of_lt hr'.1,?_,hl⟩
  exact Nat.le_trans hl h₀

end A211384Rounding
#print axioms A211384Rounding.SpanLocal.count
#print axioms A211384Rounding.SpanLocal.small
