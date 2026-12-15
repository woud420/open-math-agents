import A211384ProngAlign
import A211384ProngCrowd

/-!
# Simultaneous obstructions to a short changing half interval

The location of the drop determines earlier composite steps with large
rounding moduli.  This works without any factorization assumptions.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem simultaneous {p j : ℕ} (hp : p.Prime) (hj₀ : 6≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1)) :
    let b := p*j
    let e := b+j
    let v := mult 2 e
    ∃ n, b<n ∧ n≤e ∧ a j^2<scale p*M n ∧
      ∀ i t, b≤ i*(t-1) → i*(t-1)<n → n≤ i*t → i*t≤e →
      ¬t.Prime ∧ mult i t≤ mult i (t-1) ∧ a (t-1)<v*(a t-a (t-1)) ∧ a t<(v+1)*M t := by
  intro b e v
  have hp₀ : 3≤p := by omega
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  have h₁ := hu.2.2.2.2
  have h₂ : a (p-1)=mult 2 j*a j := by rw [hj];exact mult_eq ..
  have h₃ := lower (d:=2) hp (by omega) hu hj hw hne hs hs' (by decide) (by omega)
    (.inr (by omega))
  rw [show a 2=3 by decide] at h₃
  have h₄ := hj₀.trans (increasing.id_le _)
  have h₅ : v≤a (p-1) := by
    obtain ⟨_,_,_,hv,h'⟩ := bracket hp hp₀ hu hj hw hne hs hs'
    have h₆ := Nat.mul_le_mul_right (scale p) (show 4≤ mult 2 j by omega)
    have h₇ := Nat.mul_le_mul_right (a j) (show 4≤ mult 2 j by omega)
    unfold v e b;omega
  have h₆ : p≤b := Nat.le_mul_of_pos_right p (by omega)
  obtain ⟨hb,he,_⟩ := half_indices hp₀ hj
  have h₇ : a (2*e)≤a (2*b)+a b := by
    have h₈ := increasing (show p-1<b by omega)
    change 2*e=p^2-1 at he
    change 2*b=p*(p-1) at hb
    rw [he,hb];omega
  obtain ⟨n,hn,hn',hnv,_,hnm,_,hNv⟩ :=
    (short hp hp₀ hu hj hw).resolve_left (fun h => hne h.1)
  refine ⟨n,hn,hn',hnm,?_⟩
  intro i t hl hl' hr' hr
  have hp' : p≤t-1 := by
    have hi : 0< i := Nat.pos_of_mul_pos_right ((hp.pos.trans_le h₆).trans_le hl)
    have h₈ := Nat.mul_sub i t 1
    rw [mul_one] at h₈
    have h₉ := Nat.le_mul_of_pos_right i (show 0<t from Nat.pos_of_mul_pos_left
      ((hp.pos.trans_le h₆).trans (hl.trans_lt hl') |>.trans_le hr'))
    have h₁₀ : i≤j := by unfold e at hr;omega
    exact Nat.le_of_mul_le_mul_left (by
      rw [mul_comm j p]
      exact hl.trans (Nat.mul_le_mul_right _ h₁₀)) (by omega : 0<j)
  have h₈ := increasing.monotone hp'
  have h₉ := increasing (show p-1<t by omega)
  change a e-a b≤a (p-1) at hs'
  change ∀ t, n≤t → t≤e → mult 2 t=v at hNv
  change v< mult 2 (n-1) at hnv
  have h₁₀ := aligned_drop (i:=i) (t:=t) (n:=n) (hp.pos.trans_le h₆) (by omega)
    hl hl' hr' hr (by omega) h₇ (by rw [hNv n le_rfl hn'];exact hnv)
  dsimp only at h₁₀
  rw [hNv _ hr' hr] at h₁₀
  exact ⟨h₁₀.2.2.2 (by omega),h₁₀.1,h₁₀.2.1,h₁₀.2.2.1⟩

#print axioms simultaneous
end A211384Prong
