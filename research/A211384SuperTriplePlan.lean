import A211384SuperTripleSmooth

/-!
# Two overlapping rows with 7-smooth multipliers
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Seven

theorem row (ht : 0<t) (hb : 0<B) (he : ¬Small N r B) (h : Bound t B N p q r G C)
    (hp : Smooth p) (hr : t≤r) (hl : Smooth l) (hx : Smooth x) (hy : Smooth y)
    (ho : ¬2∣p ∨ ¬2∣l) (ho' : ¬2∣x ∨ ¬2∣y)
    (h₀ : p*l*r<N) (h₁ : x*y*l*r<N) (h₂ : q≤y*l) :
    G*W t B (x*l*r) ≤ C*W t B (p*l*r) := by
  have hh := product he hr ht hb hp hl (dvd_refl r) (by omega) ho h₀
  have hh' := product he hr ht hb hx hy (dvd_mul_left r l) (Nat.mul_pos hl.1 (by omega)) ho' (by rwa [←mul_assoc])
  have hy₀ := Nat.mul_pos (Nat.mul_pos hy.1 hl.1) (show 0<r by omega)
  have hy₁ := wmono (t:=t) hb (Nat.mul_le_mul_right r h₂)
  rw [←mul_assoc x l,←mul_assoc y l,←mul_assoc (x*y) l] at hh'
  have hh₁ := (hh'.trans (Nat.mul_le_mul_right _ (wmono (t:=t) hb h₁.le)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (wpos (t:=t) hb (Nat.mul_pos hp.1 (by omega : 0<r)))
    (Nat.mul_pos (wpos (t:=t) hb hy₀)
      (wpos (t:=t) hb (by omega : 0<r))))
  calc
    _ = G*(W t B (x*l*r)*W t B (y*l*r))*(W t B (p*r)*W t B r) := by ring
    _ ≤ G*(W t B N*W t B (l*r))*(W t B (p*r)*W t B r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh₁)
    _ = G*(W t B N*W t B r)*(W t B (p*r)*W t B (l*r)) := by ring
    _ ≤ C*(W t B (p*r)*W t B (q*r))*(W t B (p*l*r)*W t B r) := Nat.mul_le_mul h hh
    _ ≤ C*(W t B (p*r)*W t B (y*l*r))*(W t B (p*l*r)*W t B r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy₁))
    _ = _ := by ring


variable {A i j u v : ℕ}

structure Fit (p q A i j x y u v : ℕ) : Prop where
  sa : Smooth A
  si : Smooth i
  sj : Smooth j
  sx : Smooth x
  sy : Smooth y
  su : Smooth u
  sv : Smooth v
  oi : ¬2∣A ∨ ¬2∣ i
  oj : ¬2∣A ∨ ¬2∣j
  ox : ¬2∣x ∨ ¬2∣y
  ou : ¬2∣u ∨ ¬2∣v
  le : p ≤ A
  low : q ≤ y*i
  low' : q ≤ v*j
  hi : A*i < 2*p*q
  hi' : A*j<2*p*q
  top : x*y*i < 2*p*q
  top' : u*v*j<2*p*q
  meet : A*j≤x*i
  endgap : 2*(A*i)<u*j

def Plan (p q : ℕ) := ∃ A i j x y u v, Fit p q A i j x y u v

theorem force (ht : 0<t) (hb : 0<B) (hr : t≤r)
    (h : Bound t B (2*(p*q*r)) p q r 1 C)
    (hg : Growth (2*(p*q*r)) r t B C) (hf : Plan p q) :
    Small (2*(p*q*r)) r B := by
  obtain ⟨A,i,j,x,y,u,v,hf⟩ := hf
  by_contra he
  rw [←mul_assoc 2,←mul_assoc 2] at h hg he
  have h' : Bound t B (2*p*q*r) A q r 1 C := h.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (wmono (t:=t) hb (Nat.mul_le_mul_right _ hf.le))))
  have hr₀ : 0<r := by omega
  have h₁ := row ht hb he h' hf.sa hr hf.si hf.sx hf.sy hf.oi hf.ox
    (Nat.mul_lt_mul_of_pos_right hf.hi hr₀) (Nat.mul_lt_mul_of_pos_right hf.top hr₀) hf.low
  have h₂ := row ht hb he h' hf.sa hr hf.sj hf.su hf.sv hf.oj hf.ou
    (Nat.mul_lt_mul_of_pos_right hf.hi' hr₀) (Nat.mul_lt_mul_of_pos_right hf.top' hr₀) hf.low'
  rw [one_mul] at h₁ h₂
  refine conflict hb hg h₁ h₂ (Nat.mul_pos hf.sa.1 hf.si.1) hf.meet hf.endgap ?_
  apply Nat.mul_lt_mul_of_pos_right _ hr₀
  exact (Nat.mul_le_mul_right j (Nat.le_mul_of_pos_right _ hf.sv.1)).trans_lt hf.top'

end Seven

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Seven.force
