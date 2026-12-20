import A211384Track22FiniteTieFundClean

/-!
# A cover of the missing prime sources pays the full quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def TieSourceCover (p x b : Nat) (l : List Nat) :=
  ∀ t, IsPrime t → t∣residual (Q p x) b →
    ∃ i u d, SideSource p x t i u ∧ i∣d ∧ d∈l

theorem tie_fund_block (hp : 0<p) (hx : 0<x) (hd : d∈l) (hv : d∣x)
    (ht : IsPrime t) (hc : t∣residual (Q p x) (fee p l*b))
    (hs : SideSource p x t i u) : ¬i∣d := by
  obtain ⟨c,he⟩ := fee_dvd (p:=p) hd
  rw [he,Nat.mul_right_comm,residual_cancel (q_pos hp hx)] at hc
  exact hs.tie_missing (b:=b) hp ht hv (Nat.dvd_trans hc (residual_dvd ..))

theorem TieSourceCover.pay (h : TieSourceCover p x b l) (hp : 0<p) (hx : 0<x)
    (hl : ∀ d∈l, d∣x) :
    Q p x∣fee p l*b := by
  by_contra! hu
  have hq := q_pos hp hx
  have hh : 1<residual (Q p x) (fee p l*b) := by
    have hv := Nat.pos_of_dvd_of_pos (residual_dvd _ (fee p l*b)) hq
    apply Nat.lt_of_le_of_ne hv
    intro he
    have he' : residual (Q p x) (fee p l*b)∣1 := by rw [←he]
    exact hu (by simpa using (residual_spec hq).mp he')
  obtain ⟨t,ht,hd⟩ := prime_factor hh
  have hv := hd
  rw [Nat.mul_comm (fee p l),residual_cancel hq] at hv
  obtain ⟨i,u,d,hs,hi,he⟩ := h t ht (Nat.dvd_trans hv (residual_dvd ..))
  exact tie_fund_block hp hx he (hl d he) ht hd hs hi

theorem Prior.tie_cover_low (h : Prior n) (hp : IsPrime p) (hx : 0<x) (hn : x≤n)
    (hs : TieSourceCover p x 1 l) (hl : ∀ d∈l, 1<d ∧ d∣x) (hv : spanLoad p l<x) :
    3*Q p x≤a (x-1) := by
  have hh := hp.large
  have hu := hs.pay (by omega) hx (fun d hd=>(hl d hd).2)
  rw [Nat.mul_one] at hu
  have he := Nat.le_of_dvd (fee_pos_of_bounds (by omega : 0<p)
    (fun d hd=>⟨(hl d hd).1,Nat.le_of_dvd hx (hl d hd).2⟩)) hu
  have ht := h.span_load hp (fun d hd=>(hl d hd).1) (by omega)
  rw [show a 2=3 by decide,Nat.mul_comm] at ht
  exact Nat.le_trans (Nat.mul_le_mul_left _ he)
    (Nat.le_trans ht (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.tie_fund_block
#print axioms A211384Rounding.TieSourceCover.pay
#print axioms A211384Rounding.Prior.tie_cover_low
