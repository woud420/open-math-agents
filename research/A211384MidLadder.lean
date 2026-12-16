import A211384MidCeiling

/-!
# Arbitrary earlier quotients in one interval
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

def scales (l : List (ℕ × ℕ)) := (l.map Prod.fst).prod

def quotients (l : List (ℕ × ℕ)) := (l.map (fun j => mult j.1 j.2)).prod

def small_rows (l : List (ℕ × ℕ)) (H n : ℕ) : Prop :=
  ∀ j ∈ l, 2 ≤ j.1 ∧ 1 < j.2 ∧ 40*H*j.2 ≤ n

private theorem advance (hh : 2≤ i)
    (hs : i*G≤H) (hu : 20*H*x + 2*n < 12*G*n)
    (hy : 1<y) (hr : 40*H*y ≤ n) :
    ∃ z, 0<z ∧ ¬2∣z ∧ x≤z*y ∧ 20*H*(i*(z*y)) + 2*n < 12*(i*G)*n ∧
      i*(z*y)<2*n := by
  let z := 2*((x+y)/(2*y))+1
  have hb : x≤z*y ∧ z*y≤x+2*y := by
    have hl : 2*y*((x+y)/(2*y)) ≤ x+y := Nat.mul_div_le (x+y) (2*y)
    have hu' := Nat.lt_mul_div_succ (x+y) (show 0<2*y by omega)
    rw [mul_add,mul_one] at hu'
    rw [show z*y=2*y*((x+y)/(2*y))+y by unfold z;ring]
    constructor <;> omega
  have hg' : 20*H*(z*y)+n < 12*G*n := by
    have hi := Nat.mul_le_mul_left (20*H) hb.2
    rw [mul_add,show 20*H*(2*y)=40*H*y by ring] at hi
    omega
  have hh' : 20*H*(i*(z*y)) + 2*n < 12*(i*G)*n := by
    have hi := Nat.mul_lt_mul_of_pos_left hg' (show 0< i by omega)
    rw [mul_add,←mul_assoc i (12*G),mul_left_comm i 12,mul_left_comm i (20*H)] at hi
    have ht := Nat.mul_le_mul_right n hh
    omega
  refine ⟨z,by unfold z;omega,by unfold z;omega,hb.1,hh',?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=20*H)
  have h₁ := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 12 hs)
  rw [show 20*H*(2*n)=40*(H*n) by ring]
  rw [mul_assoc 12 H] at h₁
  omega

theorem ladder (hu : 2*H*u<n) (he : ¬Decrease (2*n))
    {l : List (ℕ × ℕ)} (hs : scales l ≤ H) (hr : small_rows l H n) :
    ∃ w, 20*H*w + 2*n < 12*scales l*n ∧ quotients l * a u ≤ a w := by
  induction l with
  | nil =>
    simp [scales,quotients]
    exact ⟨u,by rw [show 20*H*u=10*(2*H*u) by ring];omega,le_rfl⟩
  | cons j l ih =>
    obtain ⟨i,y⟩ := j
    obtain ⟨hi,hy,ht⟩ := hr (i,y) (by simp)
    have hi : 2≤ i := hi
    have hj : 0< i := by omega
    have hs' : scales l ≤ H := (Nat.le_mul_of_pos_left _ hj).trans
      (by simpa [scales] using hs)
    have hr' : small_rows l H n := fun j hj' => hr j (List.mem_cons_of_mem _ hj')
    obtain ⟨x,h₁,h₂⟩ := ih hs' hr'
    obtain ⟨z,hz,ho,h₃,h₄,h₅⟩ := advance hi
      (by simpa [scales] using hs : i*scales l ≤ H) h₁ hy ht
    refine ⟨i*(z*y),by simpa [scales] using h₄,?_⟩
    have h₆ := mono_product he hj hy hz (.inr ho) (by rwa [mul_assoc])
    rw [mult_eq i (z*y),show quotients ((i,y)::l)=mult i y*quotients l by simp [quotients],
      mul_assoc]
    exact Nat.mul_le_mul h₆ (h₂.trans (increasing.monotone h₃))


theorem ladder_bound (hp : 4*(2*2^k+1)^2≤p)
    (hq : p≤q) (ho : ¬2∣p) (hr : 1<r) (he : ¬Decrease (2*(p*q*r)))
    (hb : Bound (2*(p*q*r)) p q r G C) (hg : 0<G)
    {l : List (ℕ × ℕ)} (hs : scales l ≤ 2^k) (ht : small_rows l (2^k) (p*q*r)) :
    G^(k+1)*quotients l < C^(k+1) := by
  obtain ⟨u,v,hu,h₁,h₂,_,h₃⟩ := ceiling hp hq ho hr he hb
  obtain ⟨w,h₄,h₅⟩ := ladder h₁ he hs ht
  have hw : w<v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=20*2^k)
    have hi := Nat.mul_le_mul_right (p*q*r) (Nat.mul_le_mul_left 12 hs)
    have hj : 12*2^k*(p*q*r)<20*2^k*v := by
      convert Nat.mul_lt_mul_of_pos_left h₂ (show 0<4*2^k by positivity) using 1 <;> ring
    omega
  apply Nat.lt_of_mul_lt_mul_right (a:=a u)
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left (h₅.trans_lt (increasing hw)) (pow_pos hg _)).trans_le h₃

end A211384Short.Mid
#print axioms A211384Short.Mid.ladder
#print axioms A211384Short.Mid.ladder_bound
