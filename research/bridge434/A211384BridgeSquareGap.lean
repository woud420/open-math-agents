import A211384BridgeSquarePower

/-!
# Separation from short rational multiples of the square

With H+1=rt and K=rj, a sufficiently close approximation vj≈ur
turns the congruence modulo H−1 into an equality. The error must
have a prescribed sign. At u=v the equality factors into two
factors each too small to contain the prime r.
-/

namespace A211384Bridge.SharedSquare
open A211384ABC
set_option maxHeartbeats 2400000

variable {H X D A B c f r j t u v : ℕ}

theorem close_eq (z : Twisted H X D A B c f) (hx : X+r*j=r*j*r^2+1)
    (ht : H+1=r*t)
    (h₁ : D*(v*t^3+8*v*j+2*t^2*(u*r-v*j))<H-1)
    (h₂ : D*(4*u*t+2*t^2*(v*j-u*r))<H-1) :
    v*t^3+8*v*j+2*t^2*(u*r-v*j)=4*u*t+2*t^2*(v*j-u*r) := by
  have h₀ : H ≡ 1 [MOD H-1] := ((Nat.modEq_iff_dvd' z.hh.le).mpr dvd_rfl).symm
  have h₃ : r*t ≡ 2 [MOD H-1] := by rw [←ht];exact h₀.add_right 1
  have h₄ := ((congruence z hx ht).mul_left v).add (h₃.mul_left (D*(2*u*t)))
  have h₅ : u*r+(v*j-u*r)=v*j+(u*r-v*j) := by omega
  have h₆ : v*(D*(t^3+8*j))+D*(2*u*t)*(r*t)+D*(2*t^2*(v*j-u*r)) =
      D*(v*t^3+8*v*j+2*t^2*(u*r-v*j))+D*(2*t^2*(v*j)) := by
    linarith only [congrArg (fun a => D*(2*t^2*a)) h₅]
  have h₇ := h₄.add_right (D*(2*t^2*(v*j-u*r)))
  rw [h₆,show v*(D*(2*t^2*j))+D*(2*u*t)*2+D*(2*t^2*(v*j-u*r))=
    D*(4*u*t+2*t^2*(v*j-u*r))+D*(2*t^2*(v*j)) by ring] at h₇
  exact Nat.eq_of_mul_eq_mul_left z.hd ((Nat.ModEq.add_right_cancel' _ h₇).eq_of_lt_of_lt h₁ h₂)

theorem prime_obstruction (hr : r.Prime) (ht : 4≤t) (ht' : t^2<r)
    (he : 1*t^3+8*1*j+2*t^2*(1*r-1*j)=4*1*t+2*t^2*(1*j-1*r)) : False := by
  have h₁ : t^3+8*j+2*t^2*r=4*t+2*t^2*j := by
    simp only [one_mul,mul_one] at he
    linarith only [he,congrArg (fun a => 2*t^2*a) (show r+(j-r)=j+(r-j) by omega)]
  have h₂ := Nat.pow_le_pow_left ht 2
  have h₃ : t^2-4 ∣ 8*r := by
    have h₄ : (t^2-4)*(2*j)=(t^2-4)*(2*r+t)+8*r := by
      have h₅ := Nat.sub_add_cancel (show 4≤t^2 by omega)
      linarith only [h₁,congrArg (·*(2*j)) h₅,congrArg (·*(2*r+t)) h₅]
    exact (Nat.dvd_add_right (dvd_mul_right (t^2-4) (2*r+t))).mp (by rw [←h₄];exact dvd_mul_right ..)
  have h₄ : ¬r ∣ t^2-4 := fun hn => by
    have h₅ := Nat.le_of_dvd (show 0<t^2-4 by omega) hn
    omega
  have h₅ := Nat.le_of_dvd (by decide : 0<8)
    ((hr.coprime_iff_not_dvd.mpr h₄).symm.dvd_of_dvd_mul_right h₃)
  omega

private theorem log_safety {s : ℕ} (h : 1<H) (hs : 0<s)
    (hl : 100000*L 2≤L H) (hw : 100*L s ≤ 99*L H) : 2^5*s<H-1 := by
  by_contra! hn
  have h₁ := lmono (show 0<H by omega) (show H≤2^6*s by omega)
  rw [lmul (by decide) hs,lpow] at h₁
  norm_num at h₁
  linarith only [hw,hl,h₁,lpos h]

private theorem log_close {x y n : ℕ} (h : 1<H) (hx : 0<x) (hy : 0<y)
    (hl : 100000*L 2≤L H) (hn : 0<n) (hn' : 5*L n ≤ 2*L H)
    (hy' : 50*L H≤100*L y) (hxy : x+n≥y) :
    L y≤L 2+L x := by
  have hn₀ : 2*n<y := by
    by_contra! hy₀
    have h₁ := lmono hy hy₀
    rw [lmul (by decide) hn] at h₁
    linarith only [h₁,hn',hy',hl,lpos h]
  have h₁ := lmono hy (show y≤2*x by omega)
  rwa [lmul (by decide) hx] at h₁

theorem narrow_eq {n : ℕ} (z : Twisted H X D A B c f)
    (hx : X+r*j=r*j*r^2+1) (ht : H+1=r*t) (hj : 0<j) (hr : 1<r)
    (hl : 100000*L 2≤L H) (hx₀ : 999*L H < 334*L X) (hx₁ : 332*L X < 1000*L H)
    (hu : 0<u) (hv : 0<v) (hn : 0<n)
    (hu' : 100*L u≤L H) (hv' : 100*L v≤L H) (hn' : 5*L n≤2*L H)
    (hd₁ : u*r≤v*j+n) (hd₂ : v*j≤u*r+n) :
    4≤t ∧ t^2<r ∧ 8*u≤t^2 ∧
    v*t^3+8*v*j+2*t^2*(u*r-v*j)=4*u*t+2*t^2*(v*j-u*r) := by
  have h₀ := z.hh
  have ht' := Nat.pos_of_mul_pos_left (show 0<r*t by omega)
  have hr' : 0<r := by omega
  have hD := z.hd
  have hX := z.pos.1
  obtain ⟨ht₀,_,_,hj₀⟩ := logs z hx ht hj hr hl hx₀ hx₁
  have h₁ := lmono (pow_pos hD 100) z.ht
  rw [lpow] at h₁
  norm_num at h₁
  have h₂ := lmono (show 0<X by omega)
    (show X≤r*j*r^2 by have := Nat.mul_pos hr' hj;omega)
  have h₃ : r*j*r^2≤2*X := by
    have h₄ := Nat.mul_le_mul_left (r*j) (show 2≤r^2 from hr.trans_le (Nat.le_self_pow (by decide) _))
    omega
  have h₄ := lmono (by positivity) h₃
  rw [lmul (by positivity) (by positivity),lmul hr' hj,lpow] at h₂ h₄
  rw [lmul (by decide) (by omega)] at h₄
  norm_num at h₂ h₄
  have h₅ := lmono (Nat.mul_pos hr' ht') (show r*t≤2*H by omega)
  rw [lmul hr' ht',lmul (by decide) (by omega)] at h₅
  have h₆ : 50*L H≤100*L (v*j) :=
    (show 50*L H≤100*L j by linarith only [hj₀,lpos h₀]).trans
      (by gcongr;exact lmono hj (Nat.le_mul_of_pos_left _ hv))
  have h₇ := log_close h₀ (Nat.mul_pos hu hr') (Nat.mul_pos hv hj) hl hn hn' h₆ hd₂
  rw [lmul hv hj,lmul hu hr'] at h₇
  have h₈ : 0≤L v := by simpa [L] using lmono (by decide : 0<(1:ℕ)) hv
  have h₉ : 74*L H≤100*L r := by linarith only [h₂,h₇,h₈,hx₀,hl,hu',lpos h₀]
  have ha : 100*L t≤27*L H := by linarith only [h₉,h₅,hl,lpos h₀]
  have hb : 100*L j≤80*L H := by linarith only [h₉,h₄,hx₁,hl,lpos h₀]
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hh
    have hc := lmono ht' (show t≤2^2 by omega)
    rw [lpow] at hc
    norm_num at hc
    linarith only [ht₀,hl,hc,lpos h₀]
  · by_contra! hh
    have hc := lmono hr' hh
    rw [lpow] at hc
    norm_num at hc
    linarith only [h₉,ha,hc,lpos h₀]
  · by_contra! hh
    have hc := lmono (pow_pos ht' 2) (show t^2≤2^3*u by omega)
    rw [lpow,lmul (by decide) hu,lpow] at hc
    norm_num at hc
    linarith only [ht₀,hu',hl,hc,lpos h₀]
  have hc : 2^5*(D*(v*t^3))<H-1 := by
    apply log_safety h₀ (by positivity) hl
    rw [lmul hD (by positivity),lmul hv (by positivity),lpow]
    norm_num
    linarith only [h₁,ha,hv',lpos h₀]
  have hd : 2^5*(D*(v*j))<H-1 := by
    apply log_safety h₀ (by positivity) hl
    rw [lmul hD (by positivity),lmul hv hj]
    linarith only [h₁,hb,hv',lpos h₀]
  have he : 2^5*(D*(u*t))<H-1 := by
    apply log_safety h₀ (by positivity) hl
    rw [lmul hD (by positivity),lmul hu ht']
    linarith only [h₁,ha,hu',lpos h₀]
  have hf : 2^5*(D*(t^2*n))<H-1 := by
    apply log_safety h₀ (by positivity) hl
    rw [lmul hD (by positivity),lmul (by positivity) hn,lpow]
    norm_num
    linarith only [h₁,ha,hn',lpos h₀]
  apply close_eq z hx ht
  · linarith only [hc,hd,hf,Nat.mul_le_mul_left (D*t^2) (show u*r-v*j≤n by omega),
      show 0<H-1 by omega]
  linarith only [he,hf,Nat.mul_le_mul_left (D*t^2) (show v*j-u*r≤n by omega),
    show 0<H-1 by omega]

theorem one_sided {n : ℕ} (z : Twisted H X D A B c f)
    (hx : X+r*j=r*j*r^2+1) (ht : H+1=r*t) (hj : 0<j) (hr : 1<r)
    (hl : 100000*L 2≤L H) (hx₀ : 999*L H < 334*L X) (hx₁ : 332*L X < 1000*L H)
    (hu : 0<u) (hv : 0<v) (hn : 0<n)
    (hu' : 100*L u≤L H) (hv' : 100*L v≤L H) (hn' : 5*L n≤2*L H)
    (hd₁ : u*r≤v*j+n) (hd₂ : v*j≤u*r+n) :
    4*(u*r)+t < 4*(v*j) := by
  obtain ⟨ht₀,_,ht₁,he⟩ := narrow_eq z hx ht hj hr hl hx₀ hx₁ hu hv hn hu' hv' hn' hd₁ hd₂
  by_contra! h
  have h₁ := Nat.mul_le_mul_left (t^2) (show 4*(v*j-u*r)≤t by omega)
  have h₂ := Nat.mul_le_mul_right t ht₁
  have h₃ := Nat.le_mul_of_pos_left (t^3) hv
  linarith only [he,h₁,h₂,h₃,Nat.mul_pos hv hj,show 0≤t^2*(u*r-v*j) by omega]

theorem apart {n : ℕ} (z : Twisted H X D A B c f)
    (hx : X+r*j=r*j*r^2+1) (ht : H+1=r*t) (hj : 0<j) (hr : r.Prime)
    (hl : 100000*L 2≤L H) (hx₀ : 999*L H < 334*L X) (hx₁ : 332*L X < 1000*L H)
    (hn : 0<n) (hn' : 5*L n≤2*L H) :
    j+n<r ∨ r+n<j := by
  by_contra! h
  have h₀ : 100*L 1≤L H := by simpa [L] using (lpos z.hh).le
  obtain ⟨ht₀,ht₁,_,he⟩ := narrow_eq z hx ht hj hr.one_lt hl hx₀ hx₁
    (by decide : 0<1) (by decide : 0<1) hn h₀ h₀ hn' (by omega) (by omega)
  exact prime_obstruction hr ht₀ ht₁ he

end A211384Bridge.SharedSquare

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2000000

theorem Early.square_gap {p q r H : ℕ} (h : Early p H) (hp : p.Prime)
    (hq : q.Prime) (hq₀ : 3≤q) (hpq : p+1=2*q) (hr : r.Prime) (he : a q=r^2)
    (hl : 100000*L 2≤L H) (hd : r ∣ a (p-1)) (ht : r ∣ H+1) :
    let K := a (p-1)/a (q-1)
    ∀ n : ℕ, 0<n → n^5≤H^2 → K+r*n<a q ∨ a q+r*n<K := by
  intro K n hn hn'
  obtain ⟨t,ht⟩ := ht
  obtain ⟨j,hj,hx,hK⟩ := SharedSquare.split hp hq hq₀ hpq hr he hd
  obtain ⟨_,_,_,_,_,z⟩ := h.twist
  have h₀ := lmono (pow_pos hn 5) hn'
  rw [lpow,lpow] at h₀
  norm_num at h₀
  rcases SharedSquare.apart z hx ht hj hr hl h.upper h.lower hn h₀ with h₁|h₁
  · left
    rw [he,sq,show K=r*j from hK,←mul_add]
    exact Nat.mul_lt_mul_of_pos_left h₁ hr.pos
  right
  rw [he,sq,show K=r*j from hK,←mul_add]
  exact Nat.mul_lt_mul_of_pos_left h₁ hr.pos

#print axioms SharedSquare.one_sided
#print axioms Early.square_gap

end A211384Bridge
