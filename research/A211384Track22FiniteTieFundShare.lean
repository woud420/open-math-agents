import A211384Track22FiniteTieFundUnique
import A211384Track22FiniteSpanSparsePeak

/-!
# Prime covers of any divisor of a reset quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_fund_divisor (h : y∣u) (hu : 0<u) :
    residual u (u/y)=y := by
  have hv := Nat.div_mul_cancel h
  have hp := Nat.pos_of_mul_pos_right (by omega : 0<u/y*y)
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [Nat.mul_comm y,hv]
  have hh := residual_mul u (u/y)
  rwa [Nat.gcd_eq_right (Nat.div_dvd_of_dvd h)] at hh

theorem TieBasis.pays (h : TieBasis p x (Q p x/y) l) (hp : 0<p) (hx : 0<x)
    (hy : y∣Q p x) : y∣fee p l := by
  have hq := q_pos hp hx
  have hh := h.cover.pay hp hx (fun d hd=>(h.deleted d hd).dvd)
  have hv := (residual_spec hq).mpr hh
  rwa [tie_fund_divisor hy hq] at hv

theorem TieBasis.reverses (h : TieBasis p x (Q p x/y) l) (hp : 0<p) (hx : 0<x)
    (hy : y∣Q p x) : y≤fee p l.reverse := by
  have hl : ∀ d∈l.reverse, Removed p x d :=
    fun d hd=>h.deleted d (List.mem_reverse.mp hd)
  have hs : TieSourceCover p x (Q p x/y) l.reverse := by
    intro t ht hd
    obtain ⟨i,u,d,hs,hi,he⟩ := h.cover _ ht hd
    exact ⟨i,u,d,hs,hi,List.mem_reverse.mpr he⟩
  have hv := (residual_spec (q_pos hp hx)).mpr (hs.pay hp hx (fun d hd=>(hl d hd).dvd))
  rw [tie_fund_divisor hy (q_pos hp hx)] at hv
  exact Nat.le_of_dvd (fee_pos hp hx hl) hv

theorem TieBasis.large (h : TieBasis p x (Q p x/y) l) (hh : Prior n)
    (hp : IsPrime p) (hx : 0<x) (hc : ¬IsPrime x) (hn : x≤n)
    (hy : y∣Q p x) (hu : a (x-1)<3*y) :
    x≤spanLoad p l.reverse := by
  by_contra! he
  have hp' := hp.large
  have hr := h.reverses (by omega) hx hy
  have hl : ∀ d∈l.reverse, 1<d := by
    intro d hd
    obtain ⟨r,hr,_,hv⟩ := h.deleted _ (List.mem_reverse.mp hd)
    have := Nat.pos_of_mul_pos_left (by omega : 0<r*d)
    by_contra! ht
    rw [show d=1 by omega,Nat.mul_one] at hv
    exact hc (hv.symm ▸ hr)
  have hv := hh.span_load hp hl (by omega)
  rw [show a 2=3 by decide,Nat.mul_comm] at hv
  exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left _ hr)
    (Nat.le_trans hv (term_mono (by omega)))) hu

end A211384Rounding
#print axioms A211384Rounding.tie_fund_divisor
#print axioms A211384Rounding.TieBasis.pays
#print axioms A211384Rounding.TieBasis.reverses
#print axioms A211384Rounding.TieBasis.large
