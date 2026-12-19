import A211384Track22FourBoundOneShift

/-!
# Using low predecessors at all but the smallest deleted center
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

structure SinglePure (n b p A t : Nat) extends SingleSet n b p A where
  one : (p*A)%3=1
  res : p%3=1
  large : 10000≤t
  bound : p≤t
  sparse : ∀ x z, t≤x → x+4≤z → z≤2*x → 2*z<n → Q 2 x≤b → Q 2 z≤b → False
  back : ∀ d, d∣p*A → t≤d → d<p*A → d%3=1 → Q 2 (d-1)≤b
  later : ∀ q r, Factor A q → Factor A r → p<q → q<r → q%3=1

theorem SinglePure.gap (f : SinglePure n b p A t)
    (hi : i∣p*A) (hj : j∣p*A) (hu : u∣i) (hv : u∣j)
    (hh : 17≤u) (ht : 2*t≤i) (hl : 2*i+100≤j)
    (hf : j<p*A) (he : j%3=1) :
    halfQ i^2≤b^2*halfQ j := by
  have hw := f.large
  have h₁ := f.part hi (by omega)
  have h₂ := f.part hj (by omega)
  have hn := h₂.2.1
  have hb := f.before.low_div (by omega : 3∣j-1) (by decide)
    (by omega) (by omega) (f.back _ hj (by omega) hf he)
  have away (v : Nat) (ha : u∣v) (hd : 3∣v) : v+17≤j ∨ j+17≤v := by
    obtain ⟨r,hr⟩ := ha
    obtain ⟨s,hs⟩ := hv
    rcases Nat.lt_trichotomy r s with h|h|h
    · have := Nat.mul_le_mul_left u (show r+1≤s from h)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
    · rw [hr,h,←hs] at hd
      omega
    have := Nat.mul_le_mul_left u (show s+1≤r from h)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  have h₃ : 3*i+17≤j := by
    rcases away (3*i) (Nat.dvd_mul_left_of_dvd hu _) (by omega) with h|h
    · exact h
    exact (f.sparse ((j-1)/3) i (by omega) (by omega) (by omega) h₁.2.1 hb h₁.2.2).elim
  apply f.before.single_half_square (by omega) _ hn hb h₂.2.2
  rcases away (6*i) (Nat.dvd_mul_left_of_dvd hu _) (by omega) with h|h
  · omega
  exact (f.sparse i ((j-1)/3) (by omega) (by omega) (by omega) (by omega) h₁.2.2 hb).elim

theorem SinglePure.step (f : SinglePure n b p A t)
    (hd : Removed p A d) (hy : Removed p A y) (hl : d<y) (ht : t≤d) :
    halfQ (p*d)^2≤b^2*halfQ (p*y) := by
  have h₀ := f.lo
  have h₁ := (f.separate hd hy hl).1
  have h₂ := Nat.mul_le_mul_left p h₁
  rw [Nat.mul_add,Nat.mul_left_comm] at h₂
  have h₃ := Nat.le_mul_of_pos_left 100 (by omega : 0<p)
  apply f.gap (Nat.mul_dvd_mul_left p hd.dvd) (Nat.mul_dvd_mul_left p hy.dvd)
    (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..) h₀
    (Nat.mul_le_mul (by omega) ht) (by omega)
    (Nat.mul_lt_mul_of_pos_left (hy.lt f.pos) (by omega))
  obtain ⟨r,hr,_,he⟩ := hd
  obtain ⟨q,hq,hne,hf⟩ := hy
  have hq' : Factor A q := ⟨hq,⟨y,hf⟩⟩
  have h₄ := f.first q ⟨hq,Nat.dvd_mul_left_of_dvd hq'.dvd p⟩
  have h₅ : q<r := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d h)
      (Nat.mul_lt_mul_of_pos_left hl (by have := hq.large;omega))
    omega
  have hv := f.later q r hq' ⟨hr,⟨d,he⟩⟩ (by omega) h₅
  have := f.one
  rwa [hf,Nat.mul_left_comm,Nat.mul_mod,hv,Nat.one_mul,Nat.mod_mod] at this

theorem SinglePure.last (f : SinglePure n b p A t) (hd : Removed p A d) (ht : t≤d) :
    halfQ (p*d)^2≤b^2*halfQ A := by
  have h₀ := f.lo
  have h₁ := f.large
  apply f.gap (Nat.mul_dvd_mul_left p hd.dvd) (Nat.dvd_mul_left ..)
    (Nat.dvd_mul_left ..) hd.dvd (by omega) (Nat.mul_le_mul (by omega) ht)
    (f.top hd (by omega)) (lt_index f.prime.large f.pos)
  have := f.one
  rwa [Nat.mul_mod,f.res,Nat.one_mul,Nat.mod_mod] at this

end A211384Rounding
#print axioms A211384Rounding.SinglePure.gap
#print axioms A211384Rounding.SinglePure.step
#print axioms A211384Rounding.SinglePure.last
