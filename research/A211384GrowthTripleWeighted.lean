import A211384GrowthTripleDropBound
import A211384TripleCharge

/-!
# Incorporating all three removed factors into shifted balance bounds
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}
open A211384Short.Triple
variable {k D H t : ℕ}


variable {L i j : ℕ}

/-- A restriction on the product of two earlier balance ratios. -/
def WeightedBound (p q r k x y z H L : ℕ) : Prop :=
  L*(amount k p r * amount x y z) <
    H*a k*A211384Short.Triple.overlap p q r * (pairs k p r*pairs x y z)

theorem Window.weighted (hp : 0<p) (hq : 0<q) (hr : 0<r) (hk : 0<k)
    (hw : Window p q r k x y z) (hy : y≤k*r)
    (hL : 0<L)
    (ht : L*(a (2*(p*q*r))*singles p q r) ≤ H*A211384Short.Triple.overlap p q r*pairs p q r) :
    WeightedBound p q r k x y z H L := by
  have hx := hw.hx
  have hy₀ := hw.hy
  have hz := hw.hz
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul (increasing.monotone hw.xy)
    (increasing.monotone hw.xz)) (increasing.monotone hw.yz)
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (increasing.monotone hw.ux)
    (increasing.monotone hy)) (increasing.monotone hw.uz)
  have h₂ := Nat.mul_lt_mul_of_pos_right (increasing hw.limit)
    (singles_pos (by omega : 0<x) (by omega : 0<y) (by omega : 0<z))
  have h₃ := Nat.mul_lt_mul_of_pos_left h₂
    (Nat.mul_pos (pos _ (Nat.mul_pos (Nat.mul_pos hk hp) hr)) (singles_pos hk hp hr))
  apply Nat.lt_of_mul_lt_mul_right (a:=a q)
  unfold amount singles pairs at *
  calc
    _ < L*(a (k*p*r)*(a k*a p*a r)*(a (2*(p*q*r))*(a x*a y*a z)))*a q :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h₃ hL) (pos _ hq)
    _ = L*(a (2*(p*q*r))*(a p*a q*a r))*(a (k*p*r)*a k*(a x*a y*a z)) := by ring
    _ ≤ (H*A211384Short.Triple.overlap p q r*(a (p*q)*a (p*r)*a (q*r)))*
        (a (k*p*r)*a k*(a (k*p)*a (k*r)*a q)) :=
      Nat.mul_le_mul ht (Nat.mul_le_mul_left _ h₁)
    _ = (H*a k*A211384Short.Triple.overlap p q r*(a (k*p)*a (k*r)*a (p*r)))*
        (a (k*p*r)*a (p*q)*a (q*r))*a q := by ring
    _ ≤ (H*a k*A211384Short.Triple.overlap p q r*(a (k*p)*a (k*r)*a (p*r)))*
        (a (x*y)*a (x*z)*a (y*z))*a q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₀)
    _ = _ := by ring

/-- A direct comparison at a single shifted factor. -/
theorem bound_shift (hp : 0<p) (hq : 0<q) (hr : 0<r) (hx : 0<x) (hx' : x<2*p)
    (hL : 0<L)
    (ht : L*(a (2*(p*q*r))*singles p q r) ≤ H*A211384Short.Triple.overlap p q r*pairs p q r) :
    L*amount x q r*a p < H*A211384Short.Triple.overlap p q r*a x*pairs p q r := by
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right hx' hq) hr)
  rw [mul_assoc 2,mul_assoc 2] at h₀
  have h₁ := Nat.mul_lt_mul_of_pos_right h₀ (singles_pos hp hq hr)
  have h₂ := (Nat.mul_lt_mul_of_pos_left h₁ hL).trans_le ht
  unfold amount singles at *
  calc
    _ = L*(a (x*q*r)*(a p*a q*a r))*a x := by ring
    _ < H*A211384Short.Triple.overlap p q r*pairs p q r*a x :=
      Nat.mul_lt_mul_of_pos_right h₂ (pos _ hx)
    _ = _ := by ring

theorem weighted_upper (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (ha : a (p*q*r)≤H*M (p*q*r))
    (hd : M (p*q*r)*singles p q r*L ∣ pairs p q r*A211384Short.Triple.overlap p q r) :
    L*(a (2*(p*q*r))*singles p q r) ≤
      (2*H)*A211384Short.Triple.overlap p q r*pairs p q r := by
  have h := Nat.le_of_dvd (Nat.mul_pos (pairs_pos hp.pos hq.pos hr.pos) (overlap_pos hp.pos q r))
    hd
  rw [mult_eq 2,hv]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ha))).trans (by
    rw [show L*(2*(H*M (p*q*r))*singles p q r)=2*H*(M (p*q*r)*singles p q r*L) by ring]
    exact (Nat.mul_le_mul_left _ h).trans_eq (by ring))

theorem weighted_drop (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1))
    (hd : M (p*q*r)*singles p q r*L ∣ pairs p q r*A211384Short.Triple.overlap p q r) :
    ∃ H, (H=1 ∨ H=2 ∧ mult 2 (p*q*r-1)=3) ∧
      L*(a (2*(p*q*r))*singles p q r) ≤
        (2*H)*A211384Short.Triple.overlap p q r*pairs p q r := by
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  obtain ⟨H,hH,h₀⟩ : ∃ H, a (p*q*r)≤H*M (p*q*r) ∧
      (H=1 ∨ H=2 ∧ mult 2 (p*q*r-1)=3) := by
    rcases (sharp_drop hn hv hw).2 with ha|⟨ha,hw',_⟩
    · exact ⟨1,by omega,.inl rfl⟩
    exact ⟨2,ha.le,.inr ⟨rfl,hw'⟩⟩
  exact ⟨H,h₀,weighted_upper hp hq hr hv hH hd⟩

theorem recovered (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (hw : 2 < mult 2 (p*q*r-1)) (i j k : ℕ) :
    0<losses p q r i j k ∧
    ∃ H, (H=1 ∨ H=2 ∧ mult 2 (p*q*r-1)=3) ∧
      losses p q r i j k*(a (2*(p*q*r))*singles p q r) ≤
        (2*H)*A211384Short.Triple.overlap p q r*pairs p q r := by
  have hd := recover_div hp hq hr (A211384Short.Triple.local_drop hp hq hr hv hw) i j k
  exact ⟨Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd
    (Nat.mul_pos (pairs_pos hp.pos hq.pos hr.pos) (overlap_pos hp.pos q r))),
    weighted_drop hp hq hr hv hw hd⟩

end A211384GrowthTriple
#print axioms A211384GrowthTriple.Window.weighted
#print axioms A211384GrowthTriple.bound_shift
#print axioms A211384GrowthTriple.weighted_upper
#print axioms A211384GrowthTriple.weighted_drop
#print axioms A211384GrowthTriple.recovered
