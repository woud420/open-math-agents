import A211384Track22FiniteSquareSimultaneous

/-!
# Simultaneous prime equalities give entire intervals of constant quotients

An equality at the endpoints of two scaled prime intervals gives
nested bounds at every interior point. Integrality squeezes the
quotient to a single value when the prime term dominates all charges.
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem quotient_squeeze (he : Q m u=Q m v)
    (hl : u≤x) (hr : x≤v) (ht : Q m v*(a v-a u)<a u) :
    Q m x=Q m v := by
  have hx := term_mono hl
  have hy := term_mono hr
  have ha := term_mono (Nat.mul_le_mul_left m hl)
  have hb := term_mono (Nat.mul_le_mul_left m hr)
  have hc := Nat.mul_le_mul_left (Q m v) hx
  have hd := Nat.mul_le_mul_left (Q m v) hy
  rw [←quot m u,he,←quot m x] at ha
  rw [←quot m v,←quot m x] at hb
  rw [Nat.mul_sub] at ht
  rcases Nat.lt_trichotomy (Q m x) (Q m v) with h|h|h
  · have hh := Nat.mul_le_mul_right (a x) (show Q m x+1≤Q m v from h)
    rw [Nat.succ_mul] at hh
    omega
  · exact h
  have hh := Nat.mul_le_mul_right (a x) (show Q m v+1≤Q m x from h)
  rw [Nat.succ_mul] at hh
  omega

theorem stationary_mesh (hp : IsPrime p) (hl : 3≤p) (hi : 0 < i)
    (hu : Q i (p-1)=Q i p) (hv : Q (m*i) (p-1)=Q (m*i) p)
    (hk : Q (m*i) p<a (p-1)) (hx : i*(p-1)≤x) (hy : x ≤ i*p) :
    Q m x=Q m (i*p) := by
  have hs := prime_step hp hl
  have ht := q_pos hi (by omega : 0<p)
  have hh : a (i*(p-1))+Q i p=a (i*p) := by
    rw [←quot i p,hs,Nat.mul_succ,←hu,quot]
  rw [q_mul hi (by omega : 0<p-1),q_mul hi (by omega : 0<p),hu] at hv
  apply quotient_squeeze
    (Nat.mul_right_cancel ht hv) hx hy
  rw [show a (i*p)-a (i*(p-1))=Q i p by omega,←q_mul hi (by omega : 0<p)]
  exact Nat.lt_of_lt_of_le hk (term_mono (Nat.le_mul_of_pos_left _ hi))

def StationaryMesh (p d : Nat) :=
  ∀ i m x, 0 < i → 0<m → m*i∣d → i*(p-1)≤x → x ≤ i*p → Q m x=Q m (i*p)

theorem Peak.pack_mesh (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^7≤q) (ht : StationaryAll q z d p) : StationaryMesh p d := by
  obtain ⟨hp,hl,k,hd,hk₀,_,_,hy,he⟩ := ht
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  have hu := h.pack_unconditional hz hb hs hf hq (by omega : 1<z) (Nat.le_refl _)
  have hv := Nat.le_mul_of_pos_left (Q z q) (q_pos (by decide : 0<2) (by omega : 0<z))
  have hw := Nat.mul_le_mul_right (a q) (by omega : Q z q≤a q)
  rw [quot,Nat.mul_comm z q] at hw
  have hh := Nat.mul_le_mul (term_mono (by omega : q≤p-1)) (term_mono (by omega : q≤p))
  have hx := gap (Nat.le_of_lt hy)
  have hk : Q k p<a (p-1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a p)
    rw [quot]
    omega
  intro i m x hi hm hv hx hy
  have hm' := Nat.dvd_trans hv hd
  apply stationary_mesh hp (by omega) hi (he i (Nat.dvd_trans (Nat.dvd_mul_left ..) hm'))
    (he (m*i) hm') _ hx hy
  apply Nat.lt_of_le_of_lt _ hk
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<p))
  rw [quot,quot]
  exact term_mono (Nat.mul_le_mul_right _ (Nat.le_of_dvd
    hk₀ hm'))

theorem Peak.pack_mesh_many (h : Peak 2 q z) (hd : 0<d) (hz : 2^(24*d+1)≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q) :
    ∃ S : Finset Nat, (∀ p∈S, IsPrime p ∧ 2*q<p ∧ StationaryMesh p d) ∧
      q≤(Nat.log 2 q+1)*(S.card+z^2*Q z q) := by
  have hr := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 25≤24*d+1)) hz
  obtain ⟨S,ht,hu⟩ := h.pack_stationary_all hd hz hb hs hf he hq
  exact ⟨S,fun p hp=>⟨(ht p hp).1,(ht p hp).2.1,h.pack_mesh (by omega) hb hs hf hq (ht p hp)⟩,hu⟩

end A211384Rounding
#print axioms A211384Rounding.stationary_mesh
#print axioms A211384Rounding.Peak.pack_mesh
#print axioms A211384Rounding.Peak.pack_mesh_many
