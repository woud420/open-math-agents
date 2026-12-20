import A211384Track22FiniteSpanGridCap

/-!
# Counting all odd divisors below a fixed cutoff
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {e : Finset Nat}

theorem span_grid_member (ht : 0<t)
    (hs : ∀ r∈e, SpanOddDiv z r ∧ t≤r ∧ r≤2^m*t)
    (hc : (m+1)*k<e.card) :
    ∃ r∈e, t≤r ∧ SpanNeighbors z r k := by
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
  refine ⟨r,(Finset.mem_filter.mp hr).1,hr'.2.1,hr'.1,l.erase r,by have := Finset.card_erase_add_one hr;omega,?_⟩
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

theorem SpanFall.cap (h : SpanFall q z) (hs : SmallFour z)
    (he : a (2*z)=modulus (2*z)) (hq : 24*B^4≤q)
    (hf : ∀ i∈e, SpanOddDiv z i ∧ i≤B^2) (hu : B^2≤2^m)
    (hk : 3≤k) (ht : 1<t) (hv : 2*t≤B+2) (hz : z<t^(k+1)) :
    e.card≤(m+1)*k := by
  by_contra! hd
  obtain ⟨r,hr,_,hh⟩ := span_grid_member (e:=e) (m:=m) (by decide : 0<1)
    (fun i hi=>⟨(hf _ hi).1,by have := (hf i hi).1.1;omega,
      by rw [Nat.mul_one];exact Nat.le_trans (hf i hi).2 hu⟩) hd
  exact Nat.not_lt_of_ge (h.outer hs he hq hh hk (hf _ hr).2 ht hv).1 hz

end A211384Rounding
#print axioms A211384Rounding.span_grid_member
#print axioms A211384Rounding.SpanFall.cap
