import A211384Track22RecoverStepBlock

/-!
# Translate the full period without changing its count
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {N J m B : ℕ}

def hit (k l J p : ℕ) : ℕ := if stepHit k l J p then 1 else 0

theorem hit_le (k l J p : ℕ) : hit k l J p ≤ 1 := by
  unfold hit
  split <;> omega

theorem hit_mod (he : x ≡ y [MOD 12*l]) :
    hit k l J x = hit k l J y := by
  have hh : (k*x+3*l)%(12*l) = (k*y+3*l)%(12*l) := (he.mul_left k).add_right _
  have : stepHit k l J x ↔ stepHit k l J y := by unfold stepHit;rw [hh]
  simp only [hit,this]

theorem step_translate (hn : 0 < N) (f : ℕ → ℕ) (hh : ∀ p, f (p%N) = f p)
    (t : ℕ) : ∑ p ∈ range N, f (p+t) = ∑ p ∈ range N, f p := by
  refine Eq.trans (sum_congr rfl ?_) (step_perm (A:=t) hn (Nat.coprime_one_right _) f)
  intro i _
  rw [hh,Nat.one_mul,Nat.add_comm]

theorem hit_period (hl : 12*l ∣ N) (p : ℕ) :
    hit k l J (p%N) = hit k l J p :=
  hit_mod ((Nat.mod_modEq p N).of_dvd hl)

theorem hit_run (hd : 0 < d) (hm : 0 < m) (hj : 0 < J)
    (he : 12*l=m*d) (hc : d.Coprime (k*B)) (p : ℕ) :
    let S := ∑ i ∈ range d, hit k l J (p+m*B*i)
    d ≤ J*S+J ∧ J*S ≤ d+J := by
  have hx (i : ℕ) : k*(p+m*B*i)+3*l=k*p+3*l+m*(k*B)*i := by ring
  unfold hit stepHit
  simp only [hx,he]
  exact step_block hd hm hj hc (k*p+3*l)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.hit_le
#print axioms A211384Rounding.LastFall.hit_mod
#print axioms A211384Rounding.LastFall.step_translate
#print axioms A211384Rounding.LastFall.hit_period
#print axioms A211384Rounding.LastFall.hit_run
