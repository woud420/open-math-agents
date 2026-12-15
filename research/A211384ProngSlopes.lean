import A211384ProngReverse

/-!
# An elementary count of close nested crossings

For nested [kt,(k+1)(t−1)] and [fr,(f+1)(r−1)], set h=k−f,
δ=r−t. Then 0<ht−fδ<h+δ. On p<t<r≤2p we have δ≤6h and h≤δ.
Accordingly (δ,h,t mod 7) determines t, since f decreases with r.
-/

namespace A211384Prong
set_option maxHeartbeats 2000000

theorem cross_mono {p t r k f : ℕ} (hpt : p<t) (htr : t≤r)
    (hl : p*(p-1)≤k*t) (hr : f*r<p^2) : f≤k := by
  by_contra! h
  have h₀ := Nat.mul_le_mul (show k+1≤f by omega) htr
  rw [add_mul,one_mul] at h₀
  rw [Nat.mul_sub,mul_one,←sq] at hl
  omega

theorem slopes {p t r k f : ℕ} (hp : 3≤p) (hpt : p<t) (htr : t<r)
    (hr : r≤2*p)
    (hl : p*(p-1)≤f*r) (hu : f*r<p^2)
    (h₀ : f*r<k*t) (h₁ : (k+1)*(t-1)<(f+1)*(r-1)) :
    let δ := r-t
    let h := k-f
    0<h ∧ h≤δ ∧ δ≤6*h ∧ f*δ<h*t ∧ h*t<f*δ+7*h := by
  intro δ h
  have h₂ : f<k := Nat.lt_of_mul_lt_mul_right
    (show f*t<k*t from (Nat.mul_le_mul_left _ htr.le).trans_lt h₀)
  have h₃ : f<p := by
    by_contra! hn
    have := Nat.mul_le_mul hn (show p≤r by omega)
    rw [←sq] at this
    omega
  have h₄ : p≤3*f := by
    have h' := Nat.mul_le_mul_left f hr
    have h'' : p-1≤2*f := Nat.le_of_mul_le_mul_left
      (show p*(p-1)≤p*(2*f) by rw [show p*(2*f)=f*(2*p) by ring];omega) (by omega)
    omega
  have hft := Nat.mul_le_mul_left f htr.le
  have hkt := Nat.mul_le_mul_right t h₂.le
  have hfr := Nat.le_mul_of_pos_right f (show 0<r by omega)
  have hkkt := Nat.le_mul_of_pos_right k (show 0<t by omega)
  have h₅ : f*δ<h*t := by
    unfold h δ
    rw [Nat.mul_sub,Nat.sub_mul];omega
  have h₆ : h*t<f*δ+δ+h := by
    unfold h δ
    rw [Nat.mul_sub,Nat.sub_mul]
    rw [Nat.mul_sub,Nat.mul_sub] at h₁
    simp only [one_mul,add_mul,mul_one] at h₁
    omega
  have h₇ : h≤δ := by
    by_contra! hn
    have h₈ := Nat.mul_le_mul (show δ+1≤h by omega) (show f+1≤t-1 by omega)
    rw [Nat.mul_sub,mul_one,add_mul,mul_add,mul_one,mul_comm δ f] at h₈
    omega
  have h₈ : δ≤6*h := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<f)
    have h₉ := Nat.mul_le_mul_left h (show t≤6*f by omega)
    rw [show h*(6*f)=f*(6*h) by ring] at h₉
    omega
  exact ⟨Nat.sub_pos_of_lt h₂,h₇,h₈,h₅,by omega⟩

theorem slopes_inj {p t r k f u v B C : ℕ} (hp : 3≤p) (hpt : p<t)
    (htr : t<r) (hr : r≤2*p)
    (hl : p*(p-1)≤f*r) (hu : f*r<p^2)
    (h₀ : f*r<k*t) (h₁ : (k+1)*(t-1)<(f+1)*(r-1))
    (hpu : p<u) (huv : u<v) (hv : v≤2*p)
    (hl' : p*(p-1)≤C*v) (hu' : C*v<p^2)
    (h₀' : C*v<B*u) (h₁' : (B+1)*(u-1)<(C+1)*(v-1))
    (he : r-t=v-u) (he' : k-f=B-C) (he'' : t%7=u%7) (ht : t≤u) :
    t=u := by
  obtain ⟨h,_,_,h₂,_⟩ := slopes hp hpt htr hr hl hu h₀ h₁
  obtain ⟨_,_,_,_,h₃⟩ := slopes hp hpu huv hv hl' hu' h₀' h₁'
  have h₄ := cross_mono (show p<r by omega) (show r≤v by omega) hl hu'
  rw [←he',←he] at h₃
  have h₅ := Nat.mul_le_mul_right (r-t) h₄
  have h₆ : u<t+7 := Nat.lt_of_mul_lt_mul_left (show (k-f)*u<(k-f)*(t+7) by
    rw [mul_add,mul_comm (k-f) 7];omega)
  have h₇ := Nat.div_add_mod t 7
  have h₈ := Nat.div_add_mod u 7
  omega

#print axioms slopes
#print axioms slopes_inj
end A211384Prong
