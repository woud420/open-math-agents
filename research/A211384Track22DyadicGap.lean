import A211384Track22Dyadic

/-!
# A fixed cost bound when four transfers pay for three deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


structure HighAt (t d : Nat) : Prop where
  large : 1<d
  bound : d≤t
  best : ∀ x, 1<x → x≤t → Q 2 x≤Q 2 d

theorem high_exists (ht : 1<t) : ∃ d, HighAt t d := by
  let P := fun v => ∃ d, 1<d ∧ d≤t ∧ Q 2 d=v
  have hm (v) (hv : P v) : v≤a (2*t) := by
    obtain ⟨d,hd,hl,rfl⟩ := hv
    exact bounded_transfer (by omega) hl
  obtain ⟨v,⟨d,hd,hl,rfl⟩,hh⟩ := largest_bounded (P:=P) ⟨_,t,ht,Nat.le_refl _,rfl⟩ hm
  exact ⟨d,hd,hl,fun x hx he => hh _ ⟨x,hx,he,rfl⟩⟩

theorem TripleGrowth.high (hg : TripleGrowth) (b : Nat) :
    ∃ w, ∀ t d, w≤t → HighAt t d → b<Q 2 d := by
  obtain ⟨u,hu⟩ := hg (b^2)
  refine ⟨2*(u+2),?_⟩
  intro t d ht hd
  have hh := dyadic_bound (m:=1) (p:=3) hd.best (by omega : 1<u+2)
    (by rw [Nat.pow_one];omega) (by decide)
  have hq := hu (u+2) (by omega)
  exact Nat.lt_of_not_ge fun h => Nat.not_le_of_lt hq
    (Nat.le_trans hh (Nat.pow_le_pow_left h 2))

theorem dyadic_gap (hb : 0<b) (hm : 4≤m) (hd : 0<d)
    (ht : d^4≤b^6*u) (hu : u^m≤b*v) (hv : v≤b*d^(3*(m+1))) : d≤b^26 := by
  have h₁ := Nat.pow_le_pow_left ht m
  rw [←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul] at h₁
  have h₂ := Nat.le_trans h₁ (Nat.mul_le_mul_left _ (Nat.le_trans hu (Nat.mul_le_mul_left _ hv)))
  rw [←Nat.mul_assoc b b,←Nat.mul_assoc,←Nat.pow_two b,←Nat.pow_add,
    show 4*m=m-3+3*(m+1) by omega,Nat.pow_add d] at h₂
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (Nat.pow_pos hd)
  apply (Nat.pow_le_pow_iff_left (by omega : m-3≠0)).mp
  rw [←Nat.pow_mul]
  exact Nat.le_trans h₃ (Nat.pow_le_pow_right hb (by omega))

theorem Prior.dyadic_gap (h : Prior n) (hp : 16≤p)
    (hx : 6*w≤x) (hw : 0<w) (hn : 2*(p*x)<n) (hc : Q 2 (p*x)≤b)
    (hd : 1<d) (ht : Q 2 d^4≤b^6*Q 2 (2*w))
    (hu : Q p x≤b*Q 2 d^(3*(p.log2+1))) : Q 2 d≤b^26 := by
  have hl := Nat.log2_self_le (by omega : p≠0)
  have hm : 4≤p.log2 := by
    apply Nat.le_of_not_lt
    intro he
    have ht := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=p))
      (Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : p.log2+1≤4))
    exact Nat.not_le_of_lt ht hp
  have hv := h.disjoint (by omega : 1<2*w) (by omega) hl hn hc
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2)
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<x))) hc
  exact A211384Rounding.dyadic_gap hb hm (q_pos (by decide) (by omega)) ht hv hu

end A211384Rounding
#print axioms A211384Rounding.high_exists
#print axioms A211384Rounding.TripleGrowth.high
#print axioms A211384Rounding.dyadic_gap
#print axioms A211384Rounding.Prior.dyadic_gap
