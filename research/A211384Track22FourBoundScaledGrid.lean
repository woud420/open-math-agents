import A211384Track22FourBoundScaledCost
import A211384Track22FourListUpper

/-!
# The low grid and the deletion inequality at arbitrary multiplicities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

structure FbScaled (n b p q r s x : Nat) : Prop where
  before : Prior n
  hp : IsPrime p
  hq : IsPrime q
  hr : IsPrime r
  hs : IsPrime s
  hp₀ : 7≤p
  hi : p<q
  hj : q<r
  hk : r<s
  hx : 0<x
  grid : FoGrid n b p q r s
  first : Q 2 (q*(r*x))≤b
  mid : Q 2 (q*(s*x))≤b
  last : Q 2 (r*(s*x))≤b
  top : Q 2 (q*(r*(s*x)))≤b
  pmid : Q 2 (p*(q*(s*x)))≤b
  plast : Q 2 (p*(r*(s*x)))≤b
  endpoint : Q 2 (p*(q*(r*(s*x))))≤b
  small : Q 2 (s*x)≤b
  psmall : Q 2 (p*(s*x))≤b
  below : 2*(p*(q*(r*(s*x))))<n
  price : Q p (q*(r*(s*x)))≤b*(Q p (r*(s*x))*(Q p (q*(s*x))*Q p (q*(r*x))))

theorem OddBand.fb_scaled (h : OddBand n b (p*(q*(r*(s*x)))))
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hh : 7≤p) (hi : p<q) (hj : q<r) (hk : r<s)
    (hf : FourSupport p q r s x)
    (hm : a (p*(q*(r*(s*x))))≤b*modulus (p*(q*(r*(s*x))))) :
    FbScaled n b p q r s x := by
  have hy := h.low.1
  have hx : 0<x := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (by omega : 0<p*(q*(r*(s*x)))))))
  have h₁ := Nat.le_mul_of_pos_right s hx
  have h₂ := Nat.le_mul_of_pos_right r hx
  have h₃ := Nat.le_mul_of_pos_left (r*x) (by omega : 0<q)
  have h₄ := Nat.le_mul_of_pos_left (s*x) (by omega : 0<q)
  have h₅ := Nat.le_mul_of_pos_left (s*x) (by omega : 0<r)
  have h₆ := Nat.le_mul_of_pos_left (r*(s*x)) (by omega : 0<q)
  have h₇ := Nat.le_mul_of_pos_left (q*(s*x)) (by omega : 0<p)
  have h₈ := Nat.le_mul_of_pos_left (r*(s*x)) (by omega : 0<p)
  have h₉ := Nat.le_mul_of_pos_left s (by omega : 0<r)
  have h₁₀ := Nat.le_mul_of_pos_left (r*s) (by omega : 0<q)
  have h₁₁ := Nat.le_mul_of_pos_left (q*(r*s)) (by omega : 0<p)
  have h₁₂ := Nat.le_mul_of_pos_left (s*x) (by omega : 0<p)
  have hg := h.part (show p*(q*(r*s))∣p*(q*(r*(s*x))) from ⟨x,by ac_rfl⟩) (by omega)
  refine ⟨h.before,hp,hq,hr,hs,hh,hi,hj,hk,hx,
    h.before.fo_grid hp hq hr hs hh hi hj hk hg.2.1 hg.2.2,?_,?_,?_,?_,?_,?_,
    h.low.2.2,?_,?_,h.low.2.1,four_list_upper hp hq hr hs hx hf hi hj hk hm⟩
  · exact (h.part (show q*(r*x)∣_ from ⟨p*s,by ac_rfl⟩) (by omega)).2.2
  · exact (h.part (show q*(s*x)∣_ from ⟨p*r,by ac_rfl⟩) (by omega)).2.2
  · exact (h.part (show r*(s*x)∣_ from ⟨p*q,by ac_rfl⟩) (by omega)).2.2
  · exact (h.part (show q*(r*(s*x))∣_ from ⟨p,by ac_rfl⟩) (by omega)).2.2
  · exact (h.part (show p*(q*(s*x))∣_ from ⟨r,by ac_rfl⟩) (by omega)).2.2
  · exact (h.part (show p*(r*(s*x))∣_ from ⟨q,by ac_rfl⟩) (by omega)).2.2
  · exact (h.part (show s*x∣_ from ⟨p*(q*r),by ac_rfl⟩) (by omega)).2.2
  · exact (h.part (show p*(s*x)∣_ from ⟨q*r,by ac_rfl⟩) (by omega)).2.2

end A211384Rounding
#print axioms A211384Rounding.OddBand.fb_scaled
