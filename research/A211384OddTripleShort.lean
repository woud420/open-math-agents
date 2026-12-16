import A211384OddTripleLog

/-!
# Lower bounds in the remaining ranges via odd intervals
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

theorem Row.close (h : Row p q r B) (hp : 3≤p) (ho : p<q) (hq : q+2<2*p) :
    Cost p q r B := by
  have hop := h.op
  have hoq := h.oq
  exact h.overlap (h.swap.direct' (by omega) hp).flip (h.direct' hp (by omega))
    le_rfl (by omega) (by nlinarith only [Nat.mul_le_mul_left p (show 3≤q by omega),hp])
    (by omega) (by omega) (by omega)
    (by have := Nat.log_mono_right (b:=3) (show 2*p≤2*q by omega)
        unfold allowance;omega)

theorem Row.fixed (h : Row p q r B) (hl : 3≤p) (hm : p<q)
    (l x y : ℕ) (ol : ¬2∣l) (ox : ¬2∣x) (oy : ¬2∣y)
    (ho : ¬p∣l) (hc : ∀ t, t.Prime → t∣x → ¬t∣y)
    (h₀ : p*l≤2*q-3) (h₁ : x*y*l<2*(p*q)) (h₂ : q≤y*l) (h₃ : 2*q<x*l)
    (hc' : Nat.log 3 (2*q)+(Nat.log 3 l+Nat.log 3 x*Nat.log 3 y)≤allowance q) :
    Cost p q r B := by
  have ha : 2*q+1≤2*(p*q) := by
    have := Nat.mul_le_mul_right q hl
    omega
  exact h.overlap (h.direct' hl (by omega))
    (h.interval l x y ol ox oy ho hc (by omega) h₁ h₂)
    hm.le (by omega) ha (Nat.mul_pos h.hp.pos (by omega)) h₀ h₃ hc'

theorem Row.short (h : Row p q r B) (hp : 13≤p) (ho : p<q)
    (hq : 2*p≤q+1) (hu : q<560) : Cost p q r B := by
  obtain ⟨l,hl,ol,hd,h₀,hl'⟩ := odd_window hp h.op hq
  obtain ⟨x,y,hx,hy,ox,oy,hc,h₁,h₂,h₃⟩ := odd_cover hp h.op hl h₀ hl'
  apply h.fixed (by omega) ho l x y ol ox oy hd hc h₀ h₁ h₂ h₃
  have hh : x<2*p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q)
    rw [←mul_assoc 2 p] at h₁
    rw [mul_assoc x] at h₁
    exact (Nat.mul_le_mul_left _ h₂).trans_lt h₁
  have ht : y<p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2*q)
    rw [mul_comm x y,mul_assoc y,mul_left_comm 2] at h₁
    exact (Nat.mul_le_mul_left _ h₃.le).trans_lt h₁
  have h₄ : Nat.log 3 l≤Nat.log 3 (2*q) := Nat.log_mono_right (by
    have := Nat.le_mul_of_pos_left l h.hp.pos
    omega)
  have h₅ : Nat.log 3 x≤6 := (Nat.log_mono_right (b:=3) (show x≤1120 by omega)).trans
    (by decide)
  have h₆ : Nat.log 3 y≤5 := (Nat.log_mono_right (b:=3) (show y≤560 by omega)).trans
    (by decide)
  have h₇ := Nat.mul_le_mul h₅ h₆
  unfold allowance
  rw [if_pos hu]
  omega

theorem Row.narrow (h : Row p q r B) (hl : 3≤p) (hm : p<q)
    (l x y : ℕ) (ol : ¬2∣l) (ox : ¬2∣x) (oy : ¬2∣y)
    (ho : ¬p∣l) (hc : x.Coprime y) (hy : Nat.log 3 y=1)
    (h₀ : p*l≤2*q-3) (h₁ : x*y*l<2*(p*q)) (h₂ : q≤y*l) (h₃ : 2*q<x*l)
    (hx : (x.Prime ∧ y*l≤2*q) ∨ (q<560 ∧ x<20)) :
    Cost p q r B := by
  have ha : 2*q+1≤2*(p*q) := by
    have := Nat.mul_le_mul_right q hl
    omega
  have hl' : Nat.log 3 l≤Nat.log 3 (2*q) := Nat.log_mono_right (by
    have := Nat.le_mul_of_pos_left l h.hp.pos
    omega)
  rcases hx with ⟨hp,hh⟩|⟨hu,hh⟩
  · have hr := h.prime_line l x y ol ox oy ho hp (fun hh =>
      hp.not_dvd_one (hc ▸ Nat.dvd_gcd (dvd_refl x) hh : x∣1)) (by omega) h₁ h₂
    apply h.overlap (h.direct' hl (by omega)) hr hm.le (by omega)
      ha (Nat.mul_pos h.hp.pos (by omega)) h₀ h₃
    rw [mul_comm] at hh
    have ht := logs (by omega : 0<l) (by omega : 0<y) hh
    unfold allowance
    split <;> omega
  apply h.fixed hl hm l x y ol ox oy ho
    (by intro t ht hd₁ hd₂;exact ht.not_dvd_one (hc ▸ Nat.dvd_gcd hd₁ hd₂ : t∣1)) h₀ h₁ h₂ h₃
  have ht : Nat.log 3 x≤2 := (Nat.log_mono_right (b:=3) (show x≤20 by omega)).trans
    (by decide)
  unfold allowance
  rw [if_pos hu,hy]
  omega

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Row.narrow
#print axioms A211384OddTriple.Weighted.Row.short
#print axioms A211384OddTriple.Weighted.Row.close
