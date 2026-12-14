import A211384GreedyRewind

/-!
# Checking whole intervals of candidate unit steps
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


def recover (n : ℕ) (I : Bounds) : ℕ → Bounds
  | 0 => ⟨I.lo-1,I.hi-1⟩
  | t+1 => back (n-1-t) (recover n I t)

theorem range_sound {n : ℕ} {I : Bounds} (hu : Bad n) (hm : ¬Earlier n)
    (hx : I.contains (a n)) {t : ℕ} (ht : 25+t<n) :
    (recover n I t).contains (a (n-1-t)) := by
  induction t with
  | zero =>
    rw [recover,Nat.sub_zero]
    unfold Bounds.contains at *
    have := hu.2.2.2.2
    dsimp
    omega
  | succ t ih =>
    rw [recover,show n-1-(t+1)=n-1-t-1 by omega]
    exact (back_step (by omega : 26≤n-1-t) (ih (by omega))).resolve_left
      (fun h => hm ⟨_,by omega,h⟩)

def forward (i j : ℕ) : Bounds :=
  ⟨a i+(j-i)+(j/2-i/2),a i+cost i (j-i)⟩

def disjoint (I J : Bounds) : Prop :=
  I.hi < I.lo ∨ I.hi < J.lo ∨ J.hi < I.lo

def rejects (i n : ℕ) (I : Bounds) (t : ℕ) : Prop :=
  i+t<n ∧ disjoint (recover n I t) (forward i (n-1-t))

theorem forward_sound {i j n : ℕ} (hi : 26≤ i) (hl : i ≤ j) (hj : j<n)
    (hm : ¬Earlier n) : (forward i j).contains (a j) := by
  have h₁ := jump_count hi hm (l:=j-i) (by omega)
  have h₂ := cost_bound (show 2≤ i by omega) (j-i)
  rw [Nat.add_sub_of_le hl] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem range_descent {n i t : ℕ} {I : Bounds} (hi : 26≤ i) (hu : Bad n)
    (hx : I.contains (a n)) (hf : rejects i n I t) : Earlier n := by
  by_contra hm
  obtain ⟨ht,he⟩ := hf
  have h := range_sound hu hm hx (show 25+t<n by omega)
  have h' := forward_sound hi (show i ≤ n-1-t by omega) (by omega) hm
  unfold Bounds.contains at h h'
  unfold disjoint at he
  omega

#print axioms range_sound
#print axioms range_descent
end A211384Greedy
