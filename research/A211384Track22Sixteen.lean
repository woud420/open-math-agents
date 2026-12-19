import A211384Track22High

/-!
# Two neighbors from the even part of a prime successor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Prior.square_binary (h : Prior n) (hp : IsPrime p) (hh : 20≤p)
    (hn : 2*p^2<n) (hc : Q 2 (p^2-1)≤b) (hr : p%12=7)
    (he : p+1=k*u) (ho : ¬2∣u) :
    Q 2 (2*(p+1))≤b ∧ ∃ y, 3*y=k*(p-1) ∧ Q 2 y≤b := by
  have hu : ¬2∣((p-1)/2) := by omega
  have hv : p^2-1=2*((p-1)/2)*(p+1) := by
    rw [square_split hp.large,show 2*((p-1)/2)=p-1 by omega]
  refine ⟨h.split_two hu (by omega) (by omega) hv (by omega) hc,?_⟩
  have hs : 0<k := Nat.pos_of_mul_pos_right (by omega : 0<k*u)
  have ht : 3∣p-1 := by omega
  obtain ⟨d,hd⟩ := ht
  have hx : p^2-1=u*3*(k*d) := by
    rw [square_split hp.large,he,hd,Nat.mul_comm k u,Nat.mul_mul_mul_comm u 3 k d,
      Nat.mul_comm (3*d)]
  rw [hx] at hc
  have hl := Nat.le_mul_of_pos_left d hs
  have hm : 2*(u*3*(k*d))<n := by rw [←hx];omega
  exact ⟨k*d,by rw [hd,Nat.mul_left_comm],Nat.le_trans (h.scale twoPrime
    (by omega) (by omega) (.inr (odd_mul_three ho)) hm) hc⟩

theorem TripleGrowth.square_sixteen (hg : TripleGrowth) (b : Nat) :
    ∃ t, ∀ n x p, Prior n → t≤p → IsPrime p → ¬2∣x → p^2∣x →
      2*x<n → Q 2 x≤b → p%48=31 := by
  obtain ⟨w,hw⟩ := hg.isolated b
  obtain ⟨u,hu⟩ := hg b
  obtain ⟨v,hv⟩ := hg.square_class b
  refine ⟨20+w+u+v,?_⟩
  intro n x p h hp hpr ho hd hl hc
  have hr := square_lower (by omega : 20≤p)
  have hx := Nat.le_of_dvd (by omega : 0<x) hd
  have hs := hv n x p h (by omega) hpr ho hd hl hc
  have h₁ := Nat.le_trans (h.odd_divisor (by omega : 1<p) ho
    (Nat.dvd_trans (by rw [Nat.pow_two];exact Nat.dvd_mul_right .. : p∣p^2) hd) hl) hc
  have h₂ := Nat.le_trans (h.odd_divisor (by omega : 1<p^2) ho hd hl) hc
  have hb : Q 2 (p^2-1)≤b := by
    rw [Nat.pow_succ'] at h₂ ⊢
    exact back_power hpr (by omega) h₂ (hu _ (by rw [Nat.pow_one];omega))
  have hn (k u : Nat) := h.square_binary (k:=k) (u:=u) hpr (by omega) (by omega) hb hs
  by_cases h₄ : ¬8∣p+1
  · obtain ⟨_,y,hy,ha⟩ := hn (k:=4) (u:=(p+1)/4) (by omega) (by omega)
    exact False.elim (hw n p y h (by omega) (by omega) (by omega) (by omega) h₁ ha)
  by_cases h₈ : ¬16∣p+1
  · obtain ⟨hf,y,hy,ha⟩ := hn (k:=8) (u:=(p+1)/8) (by omega) (by omega)
    exact False.elim (hw n (2*(p+1)) y h (by omega) (by omega) (by omega)
      (by omega) hf ha)
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.square_binary
#print axioms A211384Rounding.TripleGrowth.square_sixteen
