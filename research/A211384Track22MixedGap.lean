import A211384Track22FourOddStretch
import A211384Track22ThreeAll
import A211384Track22FourBoundElevenSpace
import A211384Track22OddBand

/-!
# From prime ratios to a bound on the size of an odd reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure OtherSpacing (p k x : Nat) : Prop where
  big : ∀ r, Factor x r → r≠p → k≤r
  sep : ∀ r s, Factor x r → Factor x s → r≠p → s≠p → r<s → k*r≤s

theorem OtherSpacing.restrict (h : OtherSpacing p k x) (hd : y∣x) : OtherSpacing p k y :=
  let f : ∀ r, Factor y r → Factor x r := fun _ hr => ⟨hr.prime,Nat.dvd_trans hr.dvd hd⟩
  ⟨fun r hr => h.big r (f r hr), fun r s hr hs => h.sep r s (f r hr) (f s hs)⟩

theorem OtherSpacing.ratio (h : OtherSpacing p k x) (hx : 0<x) (hd : Removed p x d)
    (hy : Removed p x y ∨ y=x) (hl : d<y) : k*d≤y := by
  rcases hy with hy|rfl
  · obtain ⟨r,s,t,hr,hs,hi,hj,_,hu,hv,hw⟩ := hd.common hy hx hl
    rw [hu,hv] at hl ⊢
    have h₁ : Factor x r := ⟨hr,Nat.dvd_trans (by rw [hu];exact Nat.dvd_mul_right ..) hd.dvd⟩
    have h₂ : Factor x s := ⟨hs,by rw [hw];exact Nat.dvd_mul_left ..⟩
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (h.sep r s h₁ h₂ hi hj (Nat.lt_of_mul_lt_mul_right hl))
  obtain ⟨r,hr,hi,he⟩ := hd
  have := h.big r ⟨hr,_,he⟩ hi
  rw [he]
  exact Nat.mul_le_mul_right _ this

def OddSquare (p k b t u : Nat) :=
  ∀ n d y, OddBand n b (p*y) → OddBand n b (p*d) → t≤d → k*d≤y → Q p d^2≤u*Q p y

theorem OddBand.inside (h : OddBand n b x) (hd : y∣x) (hv : 1<y) :
    OddBand n b y := ⟨h.before,h.part hd hv,fun he => h.odd (Nat.dvd_trans he hd)⟩

theorem OddSquare.size (hh : OddSquare p k b t u) (hg : AboveTwo) (hp : IsPrime p)
    (hi : 3≤p) (c : Nat) :
    ∃ w, ∀ n x, OddBand n b (p*x) → OtherSpacing p k x →
      a (p*x)≤c*modulus (p*x) → x<w := by
  let B := a (p*t)
  let D := 1+u+B*B
  obtain ⟨w,hw⟩ := hg.deletion_size hp hi c D (by unfold D;omega)
  refine ⟨w,?_⟩
  intro n x h hs
  have hx := Nat.pos_of_mul_pos_left (Nat.lt_trans Nat.zero_lt_one h.low.1)
  apply hw
  apply all_links hx
  intro i hi' d y hd hy hl
  have he := Nat.pos_of_dvd_of_pos hi' hx
  have hf := Nat.pos_of_dvd_of_pos hd.dvd he
  by_cases ht : d<t
  · have hu := bounded_transfer (p:=p) hf (Nat.le_of_lt ht)
    have hv := Nat.le_mul_of_pos_right D (q_pos (by omega : 0<p) (by omega : 0<y))
    exact Nat.le_trans (Nat.mul_le_mul hu hu)
      (Nat.le_trans (by unfold D B;omega : a (p*t)*a (p*t)≤D) hv)
  have hg' := (hs.restrict hi').ratio he hd hy hl
  have h₁ : y∣i := hy.elim (fun e => e.dvd) (fun e => by rw [e];exact Nat.dvd_refl _)
  have h₂ := h.inside (Nat.mul_dvd_mul_left p (Nat.dvd_trans h₁ hi'))
    (Nat.lt_of_lt_of_le hp.large (Nat.le_mul_of_pos_right p (by omega : 0<y)))
  have h₃ := h.inside (Nat.mul_dvd_mul_left p (Nat.dvd_trans hd.dvd hi'))
    (Nat.lt_of_lt_of_le hp.large (Nat.le_mul_of_pos_right p hf))
  rw [← Nat.pow_two]
  exact Nat.le_trans (hh n d y h₂ h₃ (by omega) hg')
    (Nat.mul_le_mul_right _ (by unfold D;omega : u≤D))

end A211384Rounding
#print axioms A211384Rounding.OtherSpacing.ratio
#print axioms A211384Rounding.OddSquare.size
