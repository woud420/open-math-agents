import A211384Track22FiniteSquareMany

/-!
# Lifting an equality to simultaneous equalities

A failure of equality for a divisor i of a stationary multiplier k
forces a strict drop of Q_(k/i) across a window of length i. These
windows for distinct primes do not overlap in their interiors.
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

private theorem stationary_carry (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^7≤q) (hp : IsPrime p) (hl : 2*q≤p) (hi : 0 < i) (hy : i*p<q*z) :
    Q i (p-1)≤Q i p := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  have hu := h.pack_unconditional hz hb hs hf hq (by omega : 1<z) (Nat.le_refl _)
  have ht := Nat.le_mul_of_pos_left (Q z q) (q_pos (by decide : 0<2) (by omega : 0<z))
  have hw := Nat.mul_le_mul_right (a q) (by omega : Q z q≤a q)
  rw [quot,Nat.mul_comm z q] at hw
  have hh := Nat.mul_le_mul (term_mono (by omega : q≤p)) (term_mono (by omega : q≤p-1))
  apply unit_carry hi hp.large (prime_step hp (by omega)) _ (Nat.le_refl _)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<p-1))
  rw [quot]
  exact Nat.le_trans (term_mono (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    (Nat.le_of_lt hy))) (Nat.le_trans hw hh)

def StationaryFail (q z k i p : Nat) :=
  IsPrime p ∧ 2*q<p ∧ q*(z-1)≤k*(p-1) ∧ k*p<q*z ∧
    Q k (p-1)=Q k p ∧ i∣k ∧ Q i (p-1)≠Q i p

theorem Peak.pack_stationary_drop (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^7≤q) (ht : StationaryFail q z k i p) :
    Q (k/i) (i*p)<Q (k/i) (i*(p-1)) ∧ Q (k/i) (i*(p-1))<Q z q := by
  obtain ⟨hp,hl,hx,hy,ha,hd,he⟩ := ht
  have hu := h.pair.right.large
  have hk : 0<k := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos
    (by omega : 0<q) (by omega)) hx)
  have hi := Nat.pos_of_dvd_of_pos hd hk
  have hj := Nat.le_of_dvd hk hd
  have hw : Q i (p-1)<Q i p := Nat.lt_of_le_of_ne
    (stationary_carry h hz hb hs hf hq hp (by omega) hi
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hj) hy)) he
  have hr : k=k/i*i := (Nat.div_mul_cancel hd).symm
  have ht := Nat.pos_of_mul_pos_right (by omega : 0<k/i*i)
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=Q i (p-1))
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hw
      (q_pos ht (Nat.mul_pos hi (by omega : 0<p))))
    rw [←q_mul hi (by omega : 0<p),←q_mul hi (by omega : 0<p-1),←hr,ha]
  have hn : k/i*(i*(p-1))<q*z := by
    rw [←Nat.mul_assoc,←hr]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le ..)) hy
  have hm : q ≤ i*(p-1) := Nat.le_trans (by omega : q≤p-1) (Nat.le_mul_of_pos_left _ hi)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (i*(p-1)))
  rw [quot]
  have hx' := gap (Nat.le_of_lt hn)
  have hg := Nat.mul_le_mul_left (Q z q) (term_mono hm)
  rw [quot,Nat.mul_comm z q] at hg
  omega

theorem Peak.pack_stationary_unique (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q)
    (ht : StationaryFail q z k i p) (hu : StationaryFail q z k i r) (hp : p<r) :
    Q (k/i) (i*(r-1))<Q (k/i) (i*(p-1)) := by
  have hd := (h.pack_stationary_drop hz hb hs hf hq ht).1
  apply Nat.lt_of_le_of_lt _ hd
  obtain ⟨_,hl,hx,_,_,hi,_⟩ := ht
  obtain ⟨_,_,_,hy,_⟩ := hu
  have hm := h.pair.right.large
  have hk : 0<k := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos
    (by omega : 0<q) (by omega)) hx)
  have hi' := Nat.pos_of_dvd_of_pos hi hk
  apply h.pack_reverse hz hb hs hf he
  · rw [←Nat.mul_assoc,Nat.div_mul_cancel hi]
    exact Nat.le_trans hx (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  · rw [←Nat.mul_assoc,Nat.div_mul_cancel hi]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le ..)) hy
  · exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_trans (by omega : 2*q≤r-1) (Nat.le_mul_of_pos_left _ hi')

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_stationary_drop
#print axioms A211384Rounding.Peak.pack_stationary_unique
