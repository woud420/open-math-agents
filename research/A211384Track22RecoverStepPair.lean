import A211384Track22RecoverStepWeight

/-!
# Relative errors for single and paired fits
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {N J D k' l' : ℕ}

def Spaced (k l B R : ℕ) : Prop :=
  ∃ d m c, R ≤ d ∧ 12*l=m*d ∧ d.Coprime (k*c) ∧ B ∣ m*c

theorem Spaced.of_dvd {B : ℕ} (hr : r ≤ d) (hd : d ∣ 12*l)
    (hc : d.Coprime (k*B)) : Spaced k l B r := by
  obtain ⟨m,he⟩ := hd
  exact ⟨d,m,B,hr,he.trans (Nat.mul_comm _ _),hc,Nat.dvd_mul_left ..⟩

theorem Spaced.one (h : Spaced k l x r) : Spaced k l 1 r := by
  obtain ⟨d,m,c,hr,he,hc,_⟩ := h
  exact ⟨d,m,c,hr,he,hc,one_dvd _⟩

theorem Spaced.single (h : Spaced k l 1 (D*J))
    (hN : 0 < N) (hl : 12*l ∣ N) (hj : 0 < J) :
    D*N ≤ D*J*(∑ p ∈ range N, hit k l J p) + N := by
  obtain ⟨d,m,c,hr,he,hc,hb⟩ := h
  have hh := Nat.pos_of_dvd_of_pos hl hN
  have hd := Nat.pos_of_mul_pos_left (show 0 < m*d by omega)
  have hm := Nat.pos_of_mul_pos_right (show 0 < m*d by omega)
  have hu := (hit_weight hN hl hd hm hj hr he hc (fun _ => 1) (fun _ => rfl)
    (fun _ _ => rfl)).1
  simpa only [Nat.one_mul,sum_const,smul_eq_mul,card_range,Nat.mul_one] using hu

theorem Spaced.pair (h : Spaced k l (12*l') (D*J))
    (hN : 0 < N) (hl : 12*l ∣ N) (hl' : 12*l' ∣ N) (hj : 0 < J) :
    D*J*(∑ p ∈ range N, hit k' l' J p * hit k l J p) ≤
      (D+1)*(∑ p ∈ range N, hit k' l' J p) := by
  obtain ⟨d,m,c,hr,he,hc,hb⟩ := h
  have hh := Nat.pos_of_dvd_of_pos hl hN
  have hd := Nat.pos_of_mul_pos_left (show 0 < m*d by omega)
  have hm := Nat.pos_of_mul_pos_right (show 0 < m*d by omega)
  refine (hit_weight hN hl hd hm hj hr he hc (hit k' l' J) (hit_period hl') ?_).2
  intro p i
  apply hit_mod
  obtain ⟨v,hv⟩ := hb
  rw [hv,Nat.mul_assoc]
  exact Nat.add_mul_mod_self_left ..

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Spaced.of_dvd
#print axioms A211384Rounding.LastFall.Spaced.one
#print axioms A211384Rounding.LastFall.Spaced.single
#print axioms A211384Rounding.LastFall.Spaced.pair
