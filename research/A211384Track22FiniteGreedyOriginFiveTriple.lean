import A211384Track22FiniteGreedyOriginFiveSpan

/-!
# Projecting the pair to the first uncovered deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_tail_triple (h : Prior n) (hp : 1<p) (hx : 0<x)
    (ht : p<t) (hu : t<u) (hv : u<v) (hw : v<w) (hb : p*p≤x)
    (h₀ : ¬2∣p) (hc : OriginTailRoom p t u v w)
    (he : d=p*(u*(v*(w*(t*x))))) (hn : d≤n) :
    Q p (v*(w*(t*x)))*(Q p (u*(w*(t*x)))*Q p (u*(v*(t*x))))*
      (a (u*(w*(t*x)))*a (u*(v*(t*x))))≤a (d-1)*a (u*(v*(w*x))) := by
  obtain ⟨k,m,j,hk,hm,hj,ho,hj',hl,hr,h₁,h₂,ha,hb'⟩ := hc
  have hx' := Nat.mul_pos (by omega : 0<t) hx
  have hx₁ := Nat.mul_pos (by omega : 0<w) hx'
  have hx₂ := Nat.mul_pos (by omega : 0<v) hx₁
  have hh := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hj' hx₂)
    (by omega : 0<p)
  rw [←he] at hh
  have hd := Nat.le_mul_of_pos_left (j*(v*(w*(t*x)))) (by omega : 0<p)
  have he' := h.origin_tail_pair hp hx ht hu hv hw hb hk hm ho hl hr h₁ h₂ ha hb' (by omega)
  have hh' := Nat.le_mul_of_pos_right v hx₁
  have hu' := h.origin_join (by omega : 0<p) (by omega : 1<v*(w*(t*x))) hj (.inl h₀)
    (Nat.sub_le _ 1) (by omega : p*(j*(v*(w*(t*x))))≤d-1) (by omega)
  rw [Nat.mul_assoc,Nat.mul_mul_mul_comm,quot,quot]
  apply le_trans (Nat.mul_le_mul_left _ he')
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hu'

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_tail_triple
