import A211384Track22FiniteTieBoostBack
import A211384Track22JointProject

/-!
# Amplification from projections to successively larger divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The odd part can be partitioned into blocks of two factors.
The initial divisor b can contain all the powers of two. -/
inductive TieFlight (b : Nat) : Nat → Nat → Prop
  | start : TieFlight b 0 b
  | step {u i j k : Nat} : TieFlight b k u → 20≤ i → ¬2∣i → 3≤j → ¬2∣j →
      TieFlight b (k+1) (j*(i*u))

theorem TieFlight.pos (hs : TieFlight b k u) (hb : 0<b) : 0<u := by
  induction hs with
  | start => exact hb
  | step _ _ _ _ _ ih => exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) ih)

theorem Peak.tie_projection (h : Peak 2 q z) (hu : 0<u) (hr : 1<r)
    (ho : ¬2∣r) (he : z=r*u) : Q 2 (q*u) ≤ Q 2 z := by
  subst z
  exact h.joint_project hr (.inr ho) hu

theorem Peak.tie_flight (h : Peak 2 q z) (hs : TieFlight b k u) (hb : 0<b)
    (hr : 3≤r) (ho : ¬2∣r) (he : z=r*u) (hd : d≤2*(q*b)) :
    ∃ x, x≤2*(q*u) ∧ (0<k → x=2*(q*u)) ∧ TieBoost (2*q*z) (Q 2 z) d k x := by
  have hq := h.pair.right.large
  induction hs generalizing r with
  | start => exact ⟨d,hd,by omega,.start⟩
  | @step u i j k hs hi hoi hj hoj ih =>
    have hu := hs.pos hb
    have hiu := Nat.mul_pos (by omega : 0< i) hu
    have hju := Nat.mul_pos (by omega : 0<j) hiu
    have hjr : 3≤r*j := Nat.le_trans hr (Nat.le_mul_of_pos_right _ (by omega))
    have hr' : 3≤r*j*i := Nat.le_trans hjr (Nat.le_mul_of_pos_right _ (by omega))
    have hh : ¬2∣r*j := fun ht => (Nat.prime_two.dvd_mul.mp ht).elim ho hoj
    have hh' : ¬2∣r*j*i := fun ht => (Nat.prime_two.dvd_mul.mp ht).elim hh hoi
    obtain ⟨x,hx,_,hw⟩ := ih hr' hh' (by rw [he];ac_rfl)
    refine ⟨_,le_rfl,fun _ => rfl, .step hw (i:=q*(i*u)) ?_ ?_ ?_
      (h.tie_projection hiu (by omega : 1<r*j) hh (by rw [he];ac_rfl))
      (h.tie_projection hju (by omega) ho he)⟩
    · have ht := Nat.mul_le_mul_right (q*u) hi
      rw [show q*(i*u)=i*(q*u) by ac_rfl];omega
    · rw [show q*(j*(i*u))=j*(q*(i*u)) by ac_rfl]
      exact Nat.mul_le_mul_right _ hj
    · have ht := Nat.mul_le_mul_right (q*(j*(i*u))) hr
      have hp := Nat.mul_pos (by omega : 0<q) hju
      rw [he,show 2*q*(r*(j*(i*u)))=2*(r*(q*(j*(i*u)))) by ac_rfl];omega

end A211384Rounding
#print axioms A211384Rounding.TieFlight.pos
#print axioms A211384Rounding.Peak.tie_projection
#print axioms A211384Rounding.Peak.tie_flight
