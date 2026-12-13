import A211384TightStable

/-!
# Nested quotients in a narrow interval

Write Q(k,x) = a(kx)/a(x). When the total variation at scale lj is at
most a(u), the outer quotient Q(l,jx) cannot increase. A drop at a prime
can be charged to a divisor of the multiplier Q(lj,x), which is itself
a multiple of a(lj). The number of distinct charges depends on the
number of divisors of a(lj), not its size.
-/

namespace A211384Product.Packing
open Finset SuperGrowth OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 1400000

variable {u v x y j l t C : ℕ}

theorem pos {i : ℕ} (hi : 0 < i) : 0<a i := hi.trans_le (increasing.id_le _)

theorem qpos (hj : 0<j) (ht : 0<t) : 0<Q j t := by
  exact Nat.pos_of_mul_pos_right (show 0<Q j t*a t by rw [mul_Q];exact pos (Nat.mul_pos hj ht))

theorem combine (ht : 0<t) : Q (l*j) t = Q l (j*t)*Q j t := by
  apply Nat.eq_of_mul_eq_mul_right (pos ht)
  rw [mul_assoc,mul_Q,mul_Q,mul_assoc,mul_Q]

theorem decreasing (hw : a (l*v) ≤ a (l*u)+a u)
    (hx : u≤x) (hxy : x≤y) (hy : y≤v) : Q l y ≤ Q l x := by
  rcases hxy.eq_or_lt with rfl|hxy
  · exact le_rfl
  have h₀ := increasing.monotone (Nat.mul_le_mul_left l hx)
  have h₁ := increasing.monotone (Nat.mul_le_mul_left l hy)
  have h₂ := increasing (hx.trans_lt hxy)
  have h₃ := increasing hxy
  by_contra! h
  have h₄ := Nat.mul_le_mul_right (a y) h
  rw [Nat.succ_mul,mul_Q] at h₄
  have h₅ := Nat.mul_le_mul_left (Q l x) h₃.le
  rw [mul_Q] at h₅
  omega

theorem small (hu : 0<u) (hsize : a (l*v) ≤ (a u)^2) (ht : u<t) (ht' : t≤v) :
    Q l t < a (t-1) := by
  have h₀ := increasing ht
  have h₁ := increasing.monotone (show u≤t-1 by omega)
  by_contra! h
  have h₂ := Nat.mul_lt_mul_of_pos_left h₀ (pos hu)
  rw [sq] at hsize
  have h₃ := Nat.mul_le_mul_right (a t) (h₁.trans h)
  rw [mul_Q] at h₃
  exact (h₂.trans_le (h₃.trans ((increasing.monotone
    (Nat.mul_le_mul_left l ht')).trans hsize))).false

theorem prime_stable (hu : 2≤u) (hl : 0<l)
    (hw : a (l*v) ≤ a (l*u)+a u) (hsize : a (l*v) ≤ (a u)^2)
    (hp : t.Prime) (ht : u<t) (ht' : t≤v) :
    Q l t = Q l (t-1) ∧ a l ∣ Q l t := by
  apply stable hl (by omega) (OMA.A211384.prime_increment t (by omega) hp)
    (small (by omega) hsize ht ht')
  exact (increasing.monotone (Nat.mul_le_mul_left l ht')).trans_lt (hw.trans_lt
    (Nat.add_lt_add_of_le_of_lt (increasing.monotone (Nat.mul_le_mul_left l
      (by omega : u≤t-1))) (increasing ht)))

theorem count {S : Finset ℕ} (hu : 2≤u) (hj : 0<j) (hl : 0<l)
    (hw : a (l*j*v) ≤ a (l*j*u)+a u) (hsize : a (l*j*v) ≤ (a u)^2)
    (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v)
    (hc : Q (l*j) u < C*a (l*j)) (hbad : ∀ t∈S, Q j t ≠ Q j (t-1)) :
    #S ≤ #(a (l*j)).divisors * (C-1) := by
  have h₁ : 0<l*j := Nat.mul_pos hl hj
  have hw' : a (l*(j*v)) ≤ a (l*(j*u))+a (j*u) := by
    rw [←mul_assoc,←mul_assoc]
    exact hw.trans (Nat.add_le_add_left (increasing.monotone (Nat.le_mul_of_pos_left _ hj)) _)
  have hdrop (t : ℕ) (ht : t∈S) : Q l (j*t) < Q l (j*(t-1)) := by
    obtain ⟨hp,ht₁,ht₂⟩ := hS t ht
    have hs := (prime_stable hu h₁ hw hsize hp ht₁ ht₂).1
    have hmono := decreasing hw' (Nat.mul_le_mul_left j
      (by omega : u≤t-1)) (Nat.mul_le_mul_left j (Nat.sub_le t 1)) (Nat.mul_le_mul_left j ht₂)
    refine lt_of_le_of_ne hmono (fun he => hbad _ ht ?_)
    rw [combine hp.pos, combine (by omega : 0<t-1),←he] at hs
    exact Nat.eq_of_mul_eq_mul_left (qpos hl (Nat.mul_pos hj hp.pos)) hs
  have hstrict {t r : ℕ} (ht : t∈S) (hr : r∈S) (htr : t<r) : Q l (j*r) < Q l (j*t) := by
    exact (hdrop r hr).trans_le (decreasing hw'
      (Nat.mul_le_mul_left j (hS t ht).2.1.le) (Nat.mul_le_mul_left j (by omega : t≤r-1))
      (Nat.mul_le_mul_left j ((Nat.sub_le r 1).trans (hS r hr).2.2)))
  let B := (a (l*j)).divisors ×ˢ Ico 1 C
  let f : ℕ × ℕ → ℕ := fun z => z.1*z.2
  have hsub : S.image (fun t => Q l (j*t)) ⊆ B.image f := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    obtain ⟨hp,ht₁,ht₂⟩ := hS t ht
    obtain ⟨s,hs⟩ := (prime_stable hu h₁ hw hsize hp ht₁ ht₂).2
    have hs' : s<C := by
      have h := (decreasing hw le_rfl ht₁.le ht₂).trans_lt hc
      rw [hs,mul_comm C] at h
      exact Nat.lt_of_mul_lt_mul_left h
    have hd : Q l (j*t) ∣ a (l*j)*s := by rw [←hs,combine hp.pos]; exact dvd_mul_right ..
    obtain ⟨b,c,hb,hd',he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have hcs : 0<s := Nat.pos_of_mul_pos_left (hs ▸ qpos h₁ hp.pos : 0<a (l*j)*s)
    have hc' : 0<c := Nat.pos_of_mul_pos_left (he ▸ qpos hl (Nat.mul_pos hj hp.pos) : 0<b*c)
    exact mem_image.mpr ⟨(b,c),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hb,(pos h₁).ne'⟩,
      mem_Ico.mpr ⟨hc',(Nat.le_of_dvd hcs hd').trans_lt hs'⟩⟩,he.symm⟩
  have hinj : Set.InjOn (fun t => Q l (j*t)) S := by
    intro t ht r hr h
    rcases lt_trichotomy t r with htr|htr|htr
    · exact (hstrict ht hr htr).ne h.symm |>.elim
    · exact htr
    · exact (hstrict hr ht htr).ne h |>.elim
  rw [← card_image_of_injOn hinj]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [show B=(a (l*j)).divisors ×ˢ Ico 1 C from rfl,card_product,Nat.card_Ico]


theorem prime_square (hu : 2≤u) (hj : 2≤j)
    (hw : a (j*j*v) ≤ a (j*j*u)+a u) (hsize : a (j*j*v) ≤ (a u)^2)
    {S : Finset ℕ} (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v)
    (hp : (Q j j).Prime) (hc : (a j).Coprime (Q j j))
    (hcard : #(a (j*j)).divisors * (j-1) < #S) :
    j*a (j*j) ≤ Q (j*j) u := by
  have hj' : 0<j := by omega
  have h₁ : 0<j*j := Nat.mul_pos hj' hj'
  by_contra! h
  apply hcard.not_ge
  refine count hu hj' hj' hw hsize hS h ?_
  intro t ht hq
  obtain ⟨hpt, ht₁,ht₂⟩ := hS _ ht
  have he := OMA.A211384.prime_increment t (by omega) hpt
  have h₃ := prime_stable hu h₁ hw hsize hpt ht₁ ht₂
  have h₄ := small (by omega) hsize ht₁ ht₂
  have h₅ : a j ∣ Q j t := by
    have hd : a j ∣ a (j*t)-a (j*(t-1)) :=
      Nat.dvd_sub (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_right ..))
    rwa [←mul_Q,←mul_Q j,←hq,he,mul_add,mul_one,Nat.add_sub_cancel_left] at hd
  obtain ⟨m,hm,h₆,h₇⟩ := denominator hj' hj' (by omega) he hq h₃.1 h₄
  obtain ⟨r,hr⟩ := h₅
  obtain ⟨s,hs⟩ := h₃.2
  have h₈ : Q (j*j) t = a j * (Q j j*s) := by
    rw [←mul_assoc,mul_comm (a j),mul_Q];exact hs
  have h₉ : j ≤ Nat.gcd (a j*r) (Q j j*s) := by
    rw [←hr]
    apply Nat.le_of_mul_le_mul_right _ (pos hj')
    rw [←Nat.gcd_mul_right,mul_comm (Q j j*s),←h₈,h₆,Nat.gcd_comm,
      mul_comm (Q j t),Nat.gcd_mul_right]
    exact h₇
  have h₁₀ := arith hj (pos hj') hp hc hm (by rw [←hr,mul_assoc,←h₈,h₆]) h₉
  have h₁₁ := (decreasing hw le_rfl ht₁.le ht₂).trans_lt h
  rw [hs,mul_comm j (a (j*j))] at h₁₁
  exact (Nat.lt_of_mul_lt_mul_left h₁₁).not_ge h₁₀

theorem divisors_bound {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    #(m*n).divisors ≤ #m.divisors * #n.divisors := by
  let f : ℕ × ℕ → ℕ := fun z => z.1*z.2
  rw [←card_product]
  refine le_trans ?_ (card_image_le (f:=f))
  apply card_le_card
  intro i hi
  obtain ⟨b,c,hb,hc,he⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hi).1
  exact mem_image.mpr ⟨(b,c),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hb,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨hc,hn.ne'⟩⟩,he.symm⟩

end A211384Product.Packing
#print axioms A211384Product.Packing.prime_square
