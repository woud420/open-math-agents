import A211384Track22FiniteGreedyOriginTail
import A211384Track22FiniteTieFundExact

/-!
# A surviving power at one earlier greedy multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originCover (p q z k : Nat) := originTail p z k*(K p (q*z)*a z)

theorem origin_share (hp : 1<p) (hq : 1<q) (hz : 0<z) :
    residual (a (p*z)) (originCover p q z k)=residual (tieShare p q z) (originTail p z k) := by
  rw [originCover, Nat.mul_comm (originTail ..),
    residual_cancel (positive (Nat.mul_pos (by omega) hz)),
    ←quot p z,residual_scale (q_pos (by omega) hz) (positive hz),tie_share_pitch hp hq hz]

theorem origin_base (p q z k : Nat) : a z∣originCover p q z k :=
  Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _

theorem origin_size (hp : 1<p) (hq : 1<q) (hz : 0<z)
    (hv : i∣z) (hi : 0< i) :
    originPiece p (originCover p q z k) i∣tieShare p q z := by
  have hh := corner_strip_pair (positive (Nat.mul_pos (by omega : 0<p) hz))
    (positive (Nat.mul_pos (by omega : 0<p) hi)) (divides (Nat.mul_dvd_mul_left p hv))
    (b:=originCover p q z k)
  rw [origin_share hp hq hz] at hh
  exact Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_trans hh (residual_dvd ..))

theorem Peak.origin_escape (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 2≤k) (ht : z<(p^k+1)^(k+1))
    (hn : z≤2^n) (hb : 0<b) (hr : (2*b^n)^2≤a (Nat.sqrt z)) :
    ∃ i, CornerIndex z i ∧ ¬originPiece p (originCover p q z k) i∣b := by
  by_contra! he
  have hc := origin_chain_mod h.pair.left (by omega : 0<z) hn (origin_base p q z k)
    (fun i hi hl hv=>he i ⟨hi,hl,hv⟩)
  rw [←(h.step_resets (by omega) (by omega) hs hf).2.1,
    ←residual_spec (positive (Nat.mul_pos (by omega) (by omega))),
    origin_share h.pair.left.large h.pair.right.large (by omega)] at hc
  have hv := Nat.pos_of_dvd_of_pos (tie_share_dvd p q z).1 (q_pos (by omega) (by omega))
  exact Nat.not_le_of_gt (h.origin_tail_strip hz hs hf hh hp hk ht
    ((residual_spec hv).mp hc) (Nat.pow_pos hb)) hr

end A211384Rounding
#print axioms A211384Rounding.origin_share
#print axioms A211384Rounding.origin_base
#print axioms A211384Rounding.origin_size
#print axioms A211384Rounding.Peak.origin_escape
