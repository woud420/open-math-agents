import A211384Track22FiniteSquareCostMesh
import A211384Track22FiniteInterp

/-!
# Simultaneous constant intervals with logarithmic exception cost
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def meshExceptions (q z d : Nat) :=
  z*((d+1)*((Nat.log 2 (Q z q)+1)*(2*meshCharge z d)))

theorem Peak.pack_mesh_div (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hd : 0<d) (hq : z^7≤q) (ht : StationaryDiv q z d p) : StationaryMesh p d := by
  obtain ⟨hp,hl,hy,he⟩ := ht
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  have hu := h.pack_unconditional hz hb hs hf hq (by omega : 1<z) (Nat.le_refl _)
  have hv := Nat.le_mul_of_pos_left (Q z q) (q_pos (by decide : 0<2) (by omega : 0<z))
  have hw := Nat.mul_le_mul_right (a q) (by omega : Q z q≤a q)
  rw [quot,Nat.mul_comm z q] at hw
  have hh := Nat.mul_le_mul (term_mono (by omega : q≤p-1)) (term_mono (by omega : q≤p))
  have hx := gap (Nat.le_of_lt hy)
  have hk : Q d p<a (p-1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a p)
    rw [quot]
    omega
  intro i m x hi hm hv hx hy
  apply stationary_mesh hp (by omega) hi (he i (Nat.dvd_trans (Nat.dvd_mul_left ..) hv))
    (he (m*i) hv) _ hx hy
  apply Nat.lt_of_le_of_lt _ hk
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<p))
  rw [quot,quot]
  exact term_mono (Nat.mul_le_mul_right _ (Nat.le_of_dvd
    hd hv))

theorem Peak.pack_mesh_bound (h : Peak 2 q z) (hd : 0<d) (hz : 2^(24*d+1)≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q) :
    ∃ S : Finset Nat, (∀ p∈S, IsPrime p ∧ 2*q<p ∧ d*p<q*z ∧ StationaryMesh p d) ∧
      q≤(Nat.log 2 q+1)*(S.card+meshExceptions q z d) := by
  have hr := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 25≤24*d+1)) hz
  obtain ⟨S,ht,hu⟩ := h.pack_mesh_charge hd hz hb hs hf he hq
  exact ⟨S,fun p hp=>⟨(ht p hp).1,(ht p hp).2.1,(ht p hp).2.2.1,
    h.pack_mesh_div (by omega) hb hs hf hd hq (ht p hp)⟩,hu⟩

theorem Peak.pack_mesh_descent (h : Peak 2 q z) (hd : 0<d) (hz : 2^(24*d+1)≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q)
    (hu : (Nat.log 2 q+1)*(w+meshExceptions q z d)<q)
    (ht : ∀ S : Finset Nat, (∀ p∈S, IsPrime p ∧ 2*q<p ∧ d*p<q*z ∧ StationaryMesh p d) →
      S.card≤w) : FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  have hr := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 25≤24*d+1)) hz
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨S,hi,hy⟩ := h.pack_mesh_bound hd hz (by omega) hs hf he hq
  exact Nat.not_lt_of_ge (Nat.le_trans hy (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (ht S hi) _))) hu

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_mesh_div
#print axioms A211384Rounding.Peak.pack_mesh_bound
#print axioms A211384Rounding.Peak.pack_mesh_descent
