import A211384MidShare

/-!
# A general chain of overlapping intervals with rounded endpoints
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

variable {d t b s c : ℕ}

def left (q d : ℕ) := (q+d-1)/d

private theorem left_bounds (hd : 0<d) (hq : 0<q) :
    0<left q d ∧ q≤d*left q d ∧ d*left q d<q+d := by
  have h₀ := Nat.mul_div_le (q+d-1) d
  have h₁ := Nat.lt_mul_div_succ (q+d-1) hd
  rw [mul_add,mul_one] at h₁
  have h₂ : q≤d*left q d := by unfold left; omega
  exact ⟨Nat.pos_of_mul_pos_left (hq.trans_le h₂),h₂,by unfold left; omega⟩

private theorem right (hp : 101≤p) (hq : 0<q) (hd : 0<d) (ht : 2*d≤q) :
    ∃ x, 0<x ∧ ¬2∣x ∧ x*d*left q d < 2*p*q ∧ 197*(p*q)≤100*(x*d*left q d) := by
  let a := d*left q d
  have hb := left_bounds hd hq
  have ha : 0<a := hq.trans_le hb.2.1
  have hl : 2*a≤3*q := by unfold a;omega
  have hm : 200*a≤3*(p*q) := by
    have := Nat.mul_le_mul_right q hp
    nlinarith only [hl,this]
  have hw : a<2*p*q := by nlinarith only [hm,ha]
  let u := (2*p*q-a-1)/(2*a)
  have h₀ := Nat.mul_div_le (2*p*q-a-1) (2*a)
  have h₁ := Nat.lt_mul_div_succ (2*p*q-a-1) (show 0<2*a by omega)
  rw [mul_add,mul_one] at h₁
  have h₂ : 2*a*u≤2*p*q-a-1 := h₀
  have h₃ : 2*p*q-a-1<2*a*u+2*a := h₁
  refine ⟨2*u+1,by omega,by omega,?_,?_⟩
  · rw [mul_assoc,show (2*u+1)*(d*left q d)=2*a*u+a by unfold a;ring]
    omega
  rw [mul_assoc (2*u+1),show (2*u+1)*(d*left q d)=2*a*u+a by unfold a;ring]
  rw [mul_assoc 2 p] at hw h₂ h₃
  omega

theorem interval_at (hp : 101≤p) (ho : ¬2∣p) (hq : 0<q) (hd : 0<d) (ht : 2*d≤q)
    (hr : 1<r) (he : ¬Decrease (2*(p*q*r)))
    (hb : Bound (2*(p*q*r)) p q r G C) :
    ∃ v, 197*(p*q*r) ≤ 100*d*v ∧ v<2*(p*q*r) ∧
      G*a v ≤ C*a (p*left q d*r) := by
  obtain ⟨x,hx,ho',h₁,h₂⟩ := right hp hq hd ht
  obtain ⟨hl,hl₀,hl₁⟩ := left_bounds hd hq
  have hr' : 0<r := by omega
  have h₃ : x*d*left q d*r<2*(p*q*r) := by
    rw [←mul_assoc 2,←mul_assoc 2]
    exact Nat.mul_lt_mul_of_pos_right h₁ hr'
  refine ⟨x*left q d*r,?_,?_,?_⟩
  · convert Nat.mul_le_mul_right r h₂ using 1 <;> ring
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hd))).trans_lt h₃
  have h₄ : left q d<2*q := (Nat.le_mul_of_pos_left _ hd).trans_lt (hl₁.trans_le (by omega))
  exact interval he hb (by omega) hr hl hx hd (.inl ho) (.inl ho') (by
    rw [←mul_assoc 2,←mul_assoc 2,mul_comm 2 p,mul_assoc p 2]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h₄ (by omega)) hr')
    h₃ hl₀

end A211384Short.Mid
#print axioms A211384Short.Mid.interval_at
