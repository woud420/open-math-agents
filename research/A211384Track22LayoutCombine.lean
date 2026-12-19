import A211384Track22LayoutUpper

/-!
# Combining the cost of the four terms with the available interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s A B C D E : Nat}

def LayoutCost := ∀ {n b p A B C D E d k : Nat}, FiveLayout b p A B C D E →
    Prior n → 2*A<n → HighAt A d → 2^(10000*k+100)≤p →
    p<2^(10000*(k+1)+100) → 100≤k → ¬3∣p → E≤D ∧ D≤C ∧ C≤B ∧ B≤A →
    p∣B ∧ p∣C ∧ p∣D ∧ p∣E → 10^10≤E/p →
    ∃ l : List Nat, l.length≤32 ∧ (∀ i∈l, 1<i ∧ i≤A) ∧
      Q p (B/p)*(Q p (C/p)*(Q p (D/p)*Q p (E/p))) ≤ fee (2^11000+1) l * (b^12*Q 2 d)^(9995*k)

set_option exponentiation.threshold 130000

theorem FiveRules.bound_high (h : FiveRules n b y t)
    (hf : FiveFactors y p q r s u) (hc : LayoutCost)
    (hm : a y≤b*modulus y) (hd : HighAt (q*(r*(s*u))) d)
    (hp : 1000000100≤p.log2) (hl : 10^10≤p) :
    Q 2 d≤b^120000 := by
  obtain ⟨k,hk,h₁,h₂⟩ := layout_block hp
  obtain ⟨hi,hj,h₃,h₄⟩ := hf.order
  have hx := h.low.1
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<y)) h.low.2.2
  have hn := h.low.2.1
  rw [hf.product] at hn
  have hh := Nat.le_mul_of_pos_left (q*(r*(s*u))) (by omega : 0<p)
  have hu := Nat.le_mul_of_pos_left s (by omega : 0<r)
  have hv := Nat.le_mul_of_pos_right q (by omega : 0<r*s)
  have ho : ¬3∣p := fun he => by rcases hf.primes.1.factors 3 he with he|he <;> omega
  have h₅ := Nat.mul_le_mul_left (p*(q*r)) (Nat.le_of_lt h₄)
  simp only [Nat.mul_assoc] at h₅
  have h₆ := Nat.mul_le_mul_left (p*q) (Nat.mul_le_mul_right u (Nat.le_of_lt h₃))
  simp only [Nat.mul_assoc] at h₆
  have h₇ := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (s*u) (Nat.le_of_lt hj))
  have h₈ := Nat.mul_le_mul_right (r*(s*u)) (Nat.le_of_lt hi)
  obtain ⟨l,hs,ht,he⟩ := hc (h.layout hf) h.before (by omega) hd h₁ h₂ (by omega) ho
    ⟨h₅,h₆,h₇,h₈⟩ ⟨Nat.dvd_mul_right ..,Nat.dvd_mul_right ..,
      Nat.dvd_mul_right ..,Nat.dvd_mul_right ..⟩ (by rw [Nat.mul_div_cancel_left _ (by omega)];omega)
  simp only [Nat.mul_div_cancel_left _ (by omega : 0<p)] at he
  exact h.before.layout_max hd ht hs hk h₁ hn hb
    (Nat.le_trans (hf.upper hm) (Nat.mul_le_mul_left _ he))

end A211384Rounding
#print axioms A211384Rounding.FiveRules.bound_high
