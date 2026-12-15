import A211384ProngNested

/-!
# A nonconstant short interval with a prime step has a high plateau

No power or factorization hypothesis on the term at p² is used.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem high {x y X Y u v : ℕ}
    (hX : 0<Y) (hY : Y<X) (h : y≤x+Y)
    (hb : u*x+Y=v*y) (hu : v<u) (hl : Y*X≤u*x) :
    Y<v^2 := by
  have h₀ := Nat.mul_le_mul_right x (show v+1≤u by omega)
  have h₁ := Nat.mul_le_mul_left v h
  rw [add_mul,one_mul] at h₀
  rw [mul_add] at h₁
  have h₂ : y≤v*Y := by omega
  have h₃ := Nat.mul_le_mul_left v h₂
  rw [←mul_assoc,←sq] at h₃
  have h₄ : Y<X := hY
  have h₅ : X<v^2 := Nat.lt_of_mul_lt_mul_right (show X*Y<v^2*Y by rw [mul_comm X];omega)
  omega

theorem upper_plateau {p j i s : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hs : s.Prime) (hps : p<s)
    (hl : p*j≤ i*(s-1)) (hr : i*s≤p*j+j)
    (hsize : a (p^2)≤a (s-1)^2) :
    ∃ d, a (p-1)<d^2 ∧ ∀ n, i*(s-1)≤n → n≤ i*s → mult 2 n=d := by
  let b := p*j
  let e := b+j
  let u := mult 2 b
  let v := mult 2 e
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  have h₁ := hu.2.2.2.2
  have h₂ : p≤b := Nat.le_mul_of_pos_right p (by omega)
  have h₃ := increasing (show p-1<b by omega)
  obtain ⟨hb,he,_⟩ := half_indices hp₀ hj
  change 2*b=p*(p-1) at hb
  change 2*e=p^2-1 at he
  change u≠v at hne
  change a e-a b≤a (p-1) at hs'
  change b≤ i*(s-1) at hl
  change i*s≤e at hr
  have h₄ : a (2*b)+a (p-1)=a (2*e) := by rw [hb,he];omega
  have h₅ (m n : ℕ) (hm : b≤ m) (hmn : m≤n) (hn : n≤e) : mult 2 n≤ mult 2 m := by
    rcases hmn.eq_or_lt with rfl|hmn
    · exact le_rfl
    have h₆ := increasing.monotone (Nat.mul_le_mul_left 2 hm)
    have h₇ := increasing.monotone (Nat.mul_le_mul_left 2 hn)
    have h₈ := increasing (show p-1<n by omega)
    exact narrow_decrease hmn (by omega) (by decide) (by omega)
  have h₆ : b<e := by unfold e;omega
  have h₇ : v<u := lt_of_le_of_ne (h₅ b e le_rfl h₆.le le_rfl) (Ne.symm hne)
  have h₈ : a (p-1)*a p≤u*a b := by
    obtain ⟨hX,hX'⟩ := scale_eq hp hp₀ hu
    have ht : a (p*(p-1))=a (p-1)*(a p*scale p) := by
      rw [mul_add,mul_one] at hX';omega
    unfold u;rw [←mult_eq,hb,ht]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hX)
  have h₉ : a (p-1)<v^2 := by
    apply high (x:=a b) (y:=a e) (u:=u) (X:=a p) (pos _ (by omega))
      (by omega) (by omega) _ h₇ h₈
    unfold u v;rw [←mult_eq,←mult_eq];exact h₄
  have hi : 0< i := Nat.pos_of_mul_pos_right (show 0< i*(s-1) by omega)
  have hm : i*(s-1)< i*s := Nat.mul_lt_mul_of_pos_left (by omega) hi
  have h₁₀ : mult 2 (i*s)≤a (s-1) := by
    have h₁₁ := increasing (show 2*(i*s)<p^2 by omega)
    have h₁₂ := increasing (show s-1< i*s by
      have := Nat.le_mul_of_pos_left s hi;omega)
    rw [mult_eq 2 (i*s)] at h₁₁
    rw [sq (a (s-1))] at hsize
    by_contra! h
    have := Nat.mul_le_mul h.le h₁₂.le
    omega
  have h₁₁ : mult 2 (i*s)=mult 2 (i*(s-1)) := by
    refine le_antisymm (h₅ _ _ hl hm.le hr) ?_
    by_contra! h
    have h₁₂ := increasing (show p-1<s by omega)
    exact (aligned_jump (i:=i) (t:=s) (by omega) (by omega) hl hr
      (by omega) h).2.2.2 h₁₀ hs
  refine ⟨mult 2 (i*s),h₉.trans_le (Nat.pow_le_pow_left
    (h₅ _ _ (hl.trans hm.le) hr le_rfl) _),?_⟩
  intro n hn hn'
  have h₁₂ := h₅ _ _ hl hn (hn'.trans hr)
  have h₁₃ := h₅ _ _ (hl.trans hn) hn' hr
  omega

#print axioms upper_plateau
end A211384Prong
