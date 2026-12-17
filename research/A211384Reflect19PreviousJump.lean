import A211384Reflect19Previous

/-!
# Excluding large jumps before a unit step with semiprime predecessor

At a unit step n with 6 dividing a(n), suppose n−1=pq with p,q prime.
If p−1 divides n, the previous step is at most a(n−1)/5.  The bound
improves to a(n−1)/11 if 5 divides a(n), and a(n−1)/B whenever all
integers in [2,B) share a nontrivial factor with a(n).
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}

theorem previous_jump (hn : 4 ≤ n) (hu : a n=a (n-1)+1) (h₃ : 3∣a n)
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hc : (a (p-1)).Coprime (a q)) :
    ∃ b, b.Coprime (a n) ∧ (a p).gcd (a q)<b ∧ 3∣b+(a p).gcd (a q) ∧
      b*(a (n-1)-a (n-2))≤a (n-1) := by
  obtain ⟨b,_,hb,h₀,h₁⟩ := multiplier hn hp hq he
  have h₂ : (a (n-1)).Coprime (a n) := by rw [hu];simp
  have h₃' : b∣a (n-1) := by rw [hb];exact dvd_mul_left ..
  refine ⟨b,h₂.of_dvd_left h₃',strict_multiplier hu h₃ hp hq he hc h₀,
    residue_three hu h₃ hp hq he h₀,?_⟩
  exact (Nat.mul_le_mul_left b h₁).trans_eq (by rw [mul_comm,←hb])

theorem prime_jump (hn : 4 ≤ n) (hu : a n=a (n-1)+1) (h₃ : 3∣a n)
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hc : (a (p-1)).Coprime (a q))
    (hl : ∀ r : ℕ, r.Prime → r<l → r∣a n) :
    l*(a (n-1)-a (n-2))≤a (n-1) := by
  obtain ⟨b,hb,h₁,_,h₂⟩ := previous_jump hn hu h₃ hp hq he hc
  have hg := Nat.gcd_pos_of_pos_left (a q) (pos p hp.pos)
  have hh : l≤b := by
    by_contra! h
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (show b≠1 by omega)
    exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hb hd (hl r hr
      ((Nat.le_of_dvd (by omega : 0 < b) hd).trans_lt h)))
  exact (Nat.mul_le_mul_right _ hh).trans h₂

theorem fifth (hn : 4 ≤ n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (hc : (a (p-1)).Coprime (a q)) :
    4*a (n-1) ≤ 5*a (n-2) := by
  have hh := prime_jump hn hu ((by decide : 3∣6).trans h₆) hp hq he hc (l:=5)
    (fun r hr hl => (show r∣6 by interval_cases r <;> first | decide | contradiction).trans h₆)
  omega

theorem previous_aligned (hn : 4 ≤ n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (hd : p-1∣n) :
    4*a (n-1) ≤ 5*a (n-2) :=
  fifth hn hu h₆ hp hq he
    (coprime_previous hu (by rw [he];exact dvd_mul_left ..) hd)

theorem eleven (hn : 4 ≤ n) (hu : a n=a (n-1)+1) (h₃₀ : 30∣a n)
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (hd : p-1∣n) :
    10*a (n-1) ≤ 11*a (n-2) := by
  have h₃ := (by decide : 3∣30).trans h₃₀
  have h₀ := coprime_previous hu (show q∣n-1 by rw [he];exact dvd_mul_left ..) hd
  obtain ⟨b,hb,h₁,h₂,h₄⟩ := previous_jump hn hu h₃ hp hq he h₀
  have hg := Nat.gcd_pos_of_pos_left (a q) (pos p hp.pos)
  have h₅ : (a p).gcd (a q) ∣ a (n-1) :=
    (Nat.gcd_dvd_left ..).trans (term_dvd (by rw [he];exact dvd_mul_right ..))
  have h₆ := hb.of_dvd_right h₃₀
  have h₇ : (a (n-1)).Coprime (a n) := by rw [hu];simp
  have h₈ := (h₇.of_dvd_left h₅).of_dvd_right h₃₀
  have h₉ : 11≤b := by
    by_contra! hh
    have aux : ∀ x y : Fin 11, x.val.Coprime 30 → y.val.Coprime 30 →
      x.val<y.val → ¬3∣y.val+x.val := by decide
    exact aux ⟨_,by omega⟩ ⟨_,hh⟩ h₈ h₆ h₁ h₂
  have := (Nat.mul_le_mul_right (a (n-1)-a (n-2)) h₉).trans h₄
  omega

end A211384Reflect19
#print axioms A211384Reflect19.previous_jump
#print axioms A211384Reflect19.prime_jump
#print axioms A211384Reflect19.previous_aligned
#print axioms A211384Reflect19.eleven
