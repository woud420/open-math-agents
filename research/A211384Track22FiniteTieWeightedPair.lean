import A211384Track22FiniteTieWeight

/-!
# Polynomially weighted earlier moduli on two prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TiePaid (n d x : Nat) :=
  TieWeight n d x ∧
    (∀ j, j<n → d≤1000*j^3 → 6*d^2≤a j) ∧ 30≤d

theorem tie_paid_uniform :
    ∃ w, ∀ n d x, Prior n → 0<x → w*x≤d → TiePaid n d x := by
  obtain ⟨w,hw⟩ := tie_weight_uniform
  obtain ⟨m,hm⟩ := prior_power_uniform (6*2000^2) 2
  refine ⟨w+2000*(m+1),?_⟩
  intro n d x h hx he
  have h₁ := Nat.le_mul_of_pos_right (w+2000*(m+1)) hx
  have h₂ := Nat.mul_le_mul_right x (by omega : w≤w+2000*(m+1))
  refine ⟨hw n d x h hx (by omega),?_,by omega⟩
  intro j hj hd
  have ha := hm n (d/1000) j h (by omega)
    (Nat.le_trans (by omega : d/1000≤j^3) (Nat.pow_le_pow_left (by omega) _)) hj
  have hb := Nat.pow_le_pow_left (by omega : d≤2000*(d/1000)) 2
  rw [Nat.mul_pow] at hb
  rw [Nat.mul_assoc 6] at ha
  exact Nat.le_trans (Nat.mul_le_mul_left _ hb) ha

theorem TiePaid.pair (h : TiePaid n (p*(q*y)) x) (hp : IsPrime p) (hq : IsPrime q)
    (hi : p<q) (hy : 0<y) (hc : ¬ThreeDistinct (p*(q*y)))
    (hd : p*(q*y)≤2*u) (he : 5*(p*(q*y))≤6*v) (hn : v<n) :
    Q 2 (15*x)*(6*(p*(q*y))^2)*modulus (p*(q*y))≤a u*a v := by
  have hp' := hp.large
  have hu := Nat.mul_pos (by omega : 0<q) hy
  have hw := Nat.mul_pos (by omega : 0<p) hy
  have hm := Nat.le_of_dvd (pair_pos (by omega) (by omega) hy)
    (offset_cover_pair hp hq (all_or_extra hp hq (by omega) hc))
  have ha : L p q y*a y≤a (p*y)*a (q*y) := by
    unfold L
    have hh : a y≤Nat.gcd (a (p*y)) (a (q*y)) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (positive hw)) (Nat.dvd_gcd
        (divides (Nat.dvd_mul_left ..)) (divides (Nat.dvd_mul_left ..)))
    exact Nat.le_trans (Nat.mul_le_mul_left _ hh)
      (Nat.le_of_eq (by rw [Nat.mul_comm,Nat.gcd_mul_lcm]))
  have hh := Nat.le_trans (Nat.mul_le_mul_right _ hm) ha
  have h₁ := Nat.mul_le_mul_right (q*y) hp'
  have h₂ := Nat.mul_le_mul_left p (Nat.mul_le_mul_right y (by omega : 3≤q))
  rw [Nat.mul_left_comm p 3] at h₂
  have hv := h.1.2.1 (p*y) v he hn h₂
  have hb := term_mono (by omega : q*y≤u)
  by_cases hs : q≤10*y
  · have h₃ := Nat.mul_le_mul (by omega : p≤10*y) (Nat.mul_le_mul_right y hs)
    have h₄ := Nat.le_mul_of_pos_left y (by omega : 0<p)
    have ht := h.2.1 y (by omega) (Nat.le_trans h₃ (by
      rw [Nat.pow_succ,Nat.pow_two]
      have ht' := Nat.mul_le_mul_right (y*y*y) (by decide : 100≤1000)
      exact Nat.le_trans (Nat.le_of_eq (by rw [show 100=10*10 by decide];ac_rfl)) ht'))
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht))
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_left
      (Q 2 (15*x)) hh) (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul hb hv)))
  let l := p*(q*y)/3
  have h₃ := h.2.2
  have h₄ := h.1.2.1 l v he hn (by unfold l;omega)
  have h₅ := Nat.mul_le_mul (by omega : p≤q) (Nat.mul_le_mul_left q (by omega : 8*y≤q))
  have ht : 8*(p*(q*y))≤q^3 := by
    rw [Nat.pow_succ,Nat.pow_two]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅ (Nat.le_of_eq (by ac_rfl)))
  have h₆ := Nat.mul_le_mul_right ((p*y)^3) ht
  rw [←Nat.mul_pow,Nat.mul_left_comm q p] at h₆
  have hr := Nat.pow_le_pow_left (by unfold l; omega : p*(q*y)≤2*(2*l)) 3
  rw [Nat.mul_pow 2,show 2^3=8 by decide] at hr
  rw [Nat.mul_assoc 8] at h₆
  have h₇ := h.1.2.2.2 l (p*y) hw (Nat.le_of_mul_le_mul_left (Nat.le_trans h₆ hr)
    (by decide : 0<8)) (by unfold l;omega)
  have hj := Nat.le_trans (Nat.mul_le_mul_left _ h₇) h₄
  have h₈ := Nat.le_trans (Nat.le_mul_of_pos_right _ (positive hy)) hh
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₈) (Nat.le_trans (Nat.le_of_eq
    (by ac_rfl)) (Nat.mul_le_mul hb hj))

end A211384Rounding
#print axioms A211384Rounding.tie_paid_uniform
#print axioms A211384Rounding.TiePaid.pair
