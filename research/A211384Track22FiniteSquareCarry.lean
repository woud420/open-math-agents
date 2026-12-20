import A211384Track22FiniteSquareSeventh

/-!
# Reversed quotient order below an exact halving

Take any multiplier k. In the narrow block from q(z−1) through qz−1,
the quotients at multiples kx with x ≥ 2q can only decrease.
At each prime x with the preceding multiple also inside the block
they must agree, and the common value is divisible by a(k).
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.pack_reverse (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hx : q*(z-1)≤k*x) (hy : k*y<q*z)
    (hl : x≤y) (hu : 2*q≤y) :
    Q k y≤Q k x := by
  have hw := ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).2.2
  apply Nat.le_of_not_lt
  intro ht
  have hr := q_pos (by decide : 0<2) (by omega : 0<z)
  have hv := Nat.mul_le_mul_right (a y) (show Q k x+1≤Q k y from ht)
  rw [Nat.succ_mul,quot] at hv
  have hd := Nat.mul_le_mul_left (Q k x) (term_mono hl)
  rw [quot] at hd
  have hh := term_mono hx
  have hj := term_mono (by omega : k*y≤q*z-1)
  have hk := term_mono hu
  have := Nat.le_mul_of_pos_left (interior q z) hr
  unfold interior at *
  omega

theorem Peak.pack_prime_stationary (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q)
    (hp : IsPrime p) (hl : 2*q≤p) (hx : q*(z-1)≤k*(p-1)) (hy : k*p<q*z) :
    Q k (p-1)=Q k p ∧ a (k*(p-1))+Q k p=a (k*p) ∧ a k∣Q k p := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  have hu := h.pack_unconditional hz hb hs hf hq (by omega : 1<z) (Nat.le_refl _)
  have ht := Nat.le_mul_of_pos_left (Q z q) (q_pos (by decide : 0<2) (by omega : 0<z))
  have hw := Nat.mul_le_mul_right (a q) (by omega : Q z q≤a q)
  rw [quot,Nat.mul_comm z q] at hw
  have hh := Nat.mul_le_mul (term_mono (by omega : q≤p)) (term_mono (by omega : q≤p-1))
  have hk : Q k (p-1)≤a p := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<p-1))
    rw [quot]
    exact Nat.le_trans (term_mono (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
      (Nat.le_of_lt hy))) (Nat.le_trans hw hh)
  have hd := Nat.mul_pos (by omega : 0<q) (by omega : 0<z-1)
  have hi := Nat.pos_of_mul_pos_right (by omega : 0<k*(p-1))
  have ha := prime_step hp (by omega)
  have hc := Nat.le_antisymm (unit_carry hi hp.large ha hk (Nat.le_refl _))
    (h.pack_reverse hz hb hs hf he hx hy (by omega) hl)
  have hv : a (k*(p-1))+Q k p=a (k*p) := by
    rw [←quot k p,ha,Nat.mul_succ,←hc,quot]
  refine ⟨hc,hv,?_⟩
  have hm := divides (Nat.dvd_mul_right k p)
  rw [←hv] at hm
  exact (Nat.dvd_add_right (divides (Nat.dvd_mul_right k (p-1)))).mp hm

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_reverse
#print axioms A211384Rounding.Peak.pack_prime_stationary
