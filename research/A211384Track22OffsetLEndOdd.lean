import A211384Track22OffsetLEndCost

/-!
# Two odd rows admit complementary square placements
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s C : Nat}

theorem end_odd_choice (hp : 3≤p) (hs : p+2≤s) :
    ∃ i, 2≤i ∧ 2*s+1≤(2*p-1)*i ∧ p*i<2*s := by
  induction hs with
  | refl =>
    by_cases hh : p=3
    · exact ⟨3,by omega,by omega,by omega⟩
    exact ⟨2,by omega,by omega,by omega⟩
  | @step s hs ih =>
    obtain ⟨i,hi,hl,hu⟩ := ih
    by_cases hh : 2*(s+1)+1≤(2*p-1)*i
    · exact ⟨i,hi,hh,by omega⟩
    have h₁ := Nat.mul_le_mul_left (p-1) hi
    have h₂ : (2*p-1)*i=p*i+(p-1)*i := by rw [←Nat.add_mul,show p+(p-1)=2*p-1 by omega]
    exact ⟨i+1,by omega,by rw [Nat.mul_succ (2*p-1) i];omega,by rw [Nat.mul_succ p i];omega⟩

theorem end_odd_room (hp : 3≤p) (hs : p+2≤s) (hx : 8*p≤x)
    (hl : 2*s+1≤(2*p-1)*i) (hd : (2*p-1)*d<s*x+(2*p-1)) :
    (2*p-1)*(2*d)+x/2≤(2*p-1)*(i*x) ∧
    (2*p-1)*((2*p-1)*d)<2*(p*(s*x)) := by
  have h₁ := Nat.mul_le_mul_right x hl
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at h₁
  have h₂ := Nat.mul_le_mul (by omega : 2*p-1≤2*s) (by omega : 2*p-1≤2*p)
  have h₃ := Nat.mul_le_mul_left s (by omega : 4*p≤x)
  rw [show (2*s)*(2*p)=s*(4*p) by rw [show 4=2*2 by decide];ac_rfl] at h₂
  have h₄ : 2*(p*(s*x))=(2*p-1)*(s*x)+s*x := by
    rw [←Nat.succ_mul,show (2*p-1).succ=2*p by omega,Nat.mul_assoc]
  rw [Nat.mul_left_comm _ 2 d]
  refine ⟨by omega,Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hd (by omega)) ?_⟩
  rw [Nat.mul_add (2*p-1)]
  omega

theorem EndCost.odd (he : EndCost p s x C) (h : Prior (2*(p*(s*x))))
    (hp : 3≤p) (ho : ¬2∣p) (hs : p+2≤s) (hx : 8*p≤x) :
    ∃ d y, x≤2*d ∧ (12*s+1)*d≤6*s*y ∧ a y≤C^2*a d := by
  obtain ⟨i,hi,hl,hu⟩ := end_odd_choice hp hs
  obtain ⟨d,hd,h₁,h₂⟩ := ceil_mul (by omega : 0<2*p-1)
    (Nat.mul_pos (by omega : 0<s) (by omega : 0<x))
  rw [Nat.mul_comm d] at h₁ h₂
  obtain ⟨ha,hb⟩ := end_odd_room hp hs hx hl h₂
  have hv : x≤2*d := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<s)
    rw [←Nat.mul_assoc]
    exact Nat.le_trans h₁ (Nat.mul_le_mul_right _ (by omega))
  have ht := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right hu (by omega : 0<x)) (by omega : 0<p)
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm p 2] at ht
  have hm := Nat.le_mul_of_pos_left (i*x) (by omega : 0<p)
  have hm' := Nat.le_mul_of_pos_left (p*(i*x)) (by omega : 0<p)
  refine ⟨d,i*x,hv,?_,he.compare (by omega) (by omega) (by omega)
    (h.end_repeat ho (by omega) (by omega) (Nat.le_refl _) ht)
    (h.end_square (by omega) (by omega) h₁ hb)⟩
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*p-1)
  have hf := Nat.mul_le_mul_left (6*s) ha
  have hj := Nat.mul_le_mul_left s (by omega : 2*x≤6*(x/2))
  have hh := Nat.le_mul_of_pos_left x (by omega : 0<s)
  rw [Nat.mul_left_comm s 2, Nat.mul_left_comm s 6] at hj
  rw [Nat.mul_add,Nat.mul_left_comm (2*p-1) 2 d,Nat.mul_left_comm (6*s) 2] at hf
  rw [Nat.mul_left_comm (2*p-1) 2 d] at ha
  rw [Nat.mul_assoc 6 s (x/2)] at hf
  rw [Nat.mul_left_comm (2*p-1) (12*s+1),Nat.mul_left_comm (2*p-1) (6*s),
    Nat.add_mul,Nat.one_mul,show 12*s=2*(6*s) by omega,Nat.mul_assoc]
  omega

end A211384Rounding
#print axioms A211384Rounding.end_odd_choice
#print axioms A211384Rounding.end_odd_room
#print axioms A211384Rounding.EndCost.odd
