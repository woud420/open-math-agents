import A211384Track22FiniteTieSlicePair

/-!
# Two incomparable earlier stages forced by nearby prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieLargeMod (p x b i : Nat) :=
  1< i ∧ i∣x ∧ p*i<x ∧ ¬a (p*i)∣a x ∧ b<multiplier (p*i) ∧
    b*a (p*i)≤(b+1)*a (p*i-1)

def TieModPair (d b : Nat) := ∃ p x r s i j,
    d=p*x ∧ TieLeast p d ∧ IsPrime r ∧ IsPrime s ∧ p<r ∧ r<s ∧ s<p*r ∧
    TieLargeMod p x b i ∧ TieLargeMod p x b j ∧
    i∣x/r ∧ ¬i∣x/s ∧ j∣x/s ∧ ¬j∣x/r ∧
    (∀ k, s^k∣x → s^k∣i) ∧ (∀ k, r^k∣x → r^k∣j)

theorem TieModActive.contributes (h : TieModActive p x (Nat.factorial b) i)
    (hp : 1<p) (hr : p<r) (he : x=r*d) (hi : i∣d) (_hb : 3≤b)
    (hj : 1< i) : TieLargeMod p x b i := by
  have hh := Nat.mul_le_mul_right i hp
  have hm : b<multiplier (p*i) := Nat.lt_of_not_ge fun ht=>h.2.2.2.2
    (Nat.dvd_factorial (mul_pos_of_step (by omega)) ht)
  have hd := Nat.pos_of_mul_pos_left (by have := h.1;have := h.2.1;omega : 0<r*d)
  have hv := Nat.mul_lt_mul_of_lt_of_le hr (Nat.le_of_dvd hd hi) (by omega)
  exact ⟨hj,h.2.2.1,by omega,h.2.2.2.1,hm,shift_mult_le (by omega) hm⟩

theorem tie_full_power (hr : IsPrime r) (he : x=r*d) (hi : i∣x) (hh : ¬i∣d)
    (hu : r^k∣x) : r^k∣i := by
  apply tie_row_power hr hi _ hu
  rintro ⟨c,hc⟩
  have ht := Nat.div_mul_cancel hi
  rw [hc,Nat.mul_assoc,he] at ht
  exact hh (by rw [←Nat.mul_left_cancel (by have := hr.large;omega : 0<r) ht];exact Nat.dvd_mul_left ..)

theorem TieModMinimal.pair {l : List Nat} (h : TieModMinimal p x (Nat.factorial b) l)
    (hp : TieLeast p (p*x)) (hx : 0<x) (hb : 3≤b)
    (hd : d∈l) (hj : j∈l) (hjd : j<d) (hv : d<p*j) :
    TieModPair (p*x) b := by
  obtain ⟨r,hr,hr',he⟩ := h.deleted d hd
  obtain ⟨s,hs,hs',hf⟩ := h.deleted j hj
  have h₁ := hp.2 r ⟨hr,Nat.dvd_mul_left_of_dvd ⟨d,he⟩ _⟩
  have h₂ := span_remove_lt hx he hf hjd
  have h₃ := hp.1.large
  have h₄ := Nat.pos_of_mul_pos_left (by omega : 0<r*d)
  have h₅ := Nat.pos_of_mul_pos_left (by omega : 0<s*j)
  have h₆ : s<p*r := by
    apply Nat.lt_of_mul_lt_mul_right (a:=j)
    rw [Nat.mul_comm p r,Nat.mul_assoc,←hf,he]
    exact Nat.mul_lt_mul_of_pos_left hv (by omega)
  obtain ⟨i,hi,hi',hi''⟩ := h.unique hd
  obtain ⟨u,hu,hu',hu''⟩ := h.unique hj
  have ih := hi'' j hj (by omega)
  have uh := hu'' d hd (by omega)
  have h₇ : 1< i := Nat.lt_of_le_of_ne hi.1 (fun h₈=>ih (by rw [←h₈];exact Nat.one_dvd _))
  have h₈ : 1<u := Nat.lt_of_le_of_ne hu.1 (fun h₉=>uh (by rw [←h₉];exact Nat.one_dvd _))
  refine ⟨p,x,r,s,i,u,rfl,hp,hr,hs,by omega,h₂,h₆,
    hi.contributes h₃ (by omega) he hi' hb h₇,hu.contributes h₃ (by omega) hf hu' hb h₈,?_⟩
  rw [show x/r=d by rw [he,Nat.mul_div_cancel_left _ (by omega : 0<r)],
    show x/s=j by rw [hf,Nat.mul_div_cancel_left _ (by omega : 0<s)]]
  exact ⟨hi',ih,hu',uh,fun _ hx'=>tie_full_power hs hf hi.2.2.1 ih hx',
    fun _ hx'=>tie_full_power hr he hu.2.2.1 uh hx'⟩

end A211384Rounding
#print axioms A211384Rounding.TieModActive.contributes
#print axioms A211384Rounding.tie_full_power
#print axioms A211384Rounding.TieModMinimal.pair
