import A211384Track22InterpTieRows
import A211384Track22FiniteTieScale

/-!
# Separate doubling losses indexed by every divisor of the odd part
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieLosses (q z k : Nat) : Finset Nat :=
  z.divisors.filter fun i=>2*i<z ∧ Q 2 (2*(i*q))<Q 2 (i*q) ∧
    Q 2 q-(Q 2 z-1)≤k*(Q 2 (i*q)-Q 2 (2*(i*q)))

theorem tie_odd_injective (hx : ¬2∣x) (hy : ¬2∣y)
    (he : 2^i*x=2^j*y) : x=y := by
  have hp (n : Nat) := Nat.pow_pos (by decide : 0<2) (n:=n)
  have hl {x y i j : Nat} (hy : ¬2∣y) (he : 2^i*x=2^j*y) : i≤j := by
    apply Nat.le_of_not_lt
    intro ht
    have hd := Nat.dvd_trans (Nat.pow_dvd_pow 2 ht) (Nat.dvd_mul_right (2^i) x)
    rw [he,Nat.pow_succ] at hd
    exact hy (Nat.dvd_of_mul_dvd_mul_left (hp _) hd)
  have h : i=j := Nat.le_antisymm (hl hy he) (hl hx he.symm)
  subst i
  exact Nat.mul_left_cancel (hp _) he

theorem Peak.tie_rows (h : Peak 2 q z) (hw : Widest 2 q z) (hq : z<q)
    (hh : Q 2 z=2*Q 2 (q*z)) (hv : Q 2 z≤Q 2 q)
    (ht : ¬2∣t) (hk : 0<k) (hz : z=t*2^k) :
    t.properDivisors.card≤(tieLosses q z k).card := by
  have ho (r : Nat) (hr : r∈t.properDivisors) : ¬2∣r :=
    fun hd=>ht (Nat.dvd_trans hd (Nat.mem_properDivisors.mp hr).1)
  have hx (r : Nat) (hr : r∈t.properDivisors) :
      ∃ j, 2^j*r∈tieLosses q z k := by
    obtain ⟨⟨d,he⟩,hl⟩ := Nat.mem_properDivisors.mp hr
    have hd := Nat.pos_of_mul_pos_left (by omega : 0<r*d)
    have hb := Nat.pos_of_mul_pos_right (by omega : 0<r*d)
    have ho' : ¬2∣d := fun hn=>ht (he ▸ Nat.dvd_mul_left_of_dvd hn r)
    have hs : d≠1 := by intro hn;rw [hn,Nat.mul_one] at he;omega
    obtain ⟨j,hj,ha,hc⟩ := h.tie_row hw hq hh hv hd hb ho' (ho r hr) hk
      (by rw [hz,he];ac_rfl : z=d*(2^k*r))
    rw [if_neg hs] at hc
    have hu : 2*(2^j*r)≤r*2^k := by
      rw [←Nat.mul_assoc,←Nat.pow_succ',Nat.mul_comm r]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
    have hv' : 2^j*r∣z := by
      rw [hz,Nat.mul_comm t]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.le_of_lt hj)) ⟨d,he⟩
    have hn := h.base
    rw [←Nat.mul_assoc (2^j) r q] at ha hc
    exact ⟨j,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv',by omega⟩,
      Nat.lt_of_le_of_lt hu (by rw [hz];exact Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos (by decide))),ha,hc⟩⟩
  choose! f hf using hx
  exact Finset.card_le_card_of_injOn (fun r=>2^(f r)*r) (fun _ hr=>hf _ hr)
    (fun _ ha _ hb he=>tie_odd_injective (ho _ ha) (ho _ hb) he)

end A211384Rounding
#print axioms A211384Rounding.tie_odd_injective
#print axioms A211384Rounding.Peak.tie_rows
