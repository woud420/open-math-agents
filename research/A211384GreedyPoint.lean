import A211384GreedyCliff

/-!
# A forced large rounding modulus inside the half interval
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem change_point {b j D : ℕ}
    (hb : 2≤b) (hu : mult 2 b=D+1) (hv : mult 2 (b+j)=D)
    (h : ∀ n, b≤n → n≤b+j →
      (mult 2 n=D+1 ∧ a n≤a b+(D-2)) ∨
      (mult 2 n=D ∧ a (b+j)≤a n+(D-2)))
    (hg : a (b+j)=a b+D*(D-2)) :
    ∃ n, b<n ∧ n≤b+j ∧ mult 2 (n-1)=D+1 ∧ mult 2 n=D ∧
      (D-2)^2≤a n-a (n-1) ∧ (D-2)^2≤M n ∧
      a (n-1)≤a b+(D-2) ∧ a (b+j)≤a n+(D-2) := by
  have hs : ∃ n, b≤n ∧ mult 2 n=D := ⟨b+j,by omega,hv⟩
  let n := Nat.find hs
  obtain ⟨h₀,h₁⟩ := Nat.find_spec hs
  change b≤n at h₀
  change mult 2 n=D at h₁
  have h₂ : n≤b+j := Nat.find_min' hs ⟨by omega,hv⟩
  have h₃ : b<n := lt_of_le_of_ne h₀ (fun h' => by rw [h'] at hu;omega)
  have h₄ : mult 2 (n-1)≠D := by
    intro h'
    have : n≤n-1 := Nat.find_min' hs ⟨by omega,h'⟩
    omega
  obtain ⟨h₅,h₆⟩ := (h (n-1) (by omega) (by omega)).resolve_right (fun h' => h₄ h'.1)
  have h₇ := ((h n h₀ h₂).resolve_left (fun h' => by have := h'.1;omega)).2
  have h₈ : (D-2)^2≤a n-a (n-1) := by
    rw [sq]
    by_cases hd : 2≤D
    · have h₉ := Nat.mul_le_mul_right (D-2) (by omega : D-2+2≤D)
      rw [add_mul] at h₉
      omega
    rw [show D-2=0 by omega];simp
  exact ⟨n,h₃,h₂,h₅,h₁,h₈,h₈.trans (greedy n (by omega)),h₆,h₇⟩

theorem point {p j D : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (he : p-1=2*j) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hD : 3≤D) (hy : a (p-1)=(D+1)*(D-2))
    (h₀ : mult 2 (p*j)=D+1) (h₁ : mult 2 (p*j+j)=D)
    (hg : a (p*j+j)=a (p*j)+D*(D-2)) :
    ∃ n, p*j<n ∧ n≤p*j+j ∧ mult 2 (n-1)=D+1 ∧ mult 2 n=D ∧
      (D-2)^2≤a n-a (n-1) ∧ (D-2)^2≤M n ∧
      a (n-1)≤a (p*j)+(D-2) ∧ a (p*j+j)≤a n+(D-2) := by
  obtain ⟨hb,ht,_⟩ := half_indices hp₀ he
  have h₂ := OMA.A211384.prime_increment p (by omega) hp
  have h₃ : a (p^2-1)=a (p-1)*(a p+1) := by
    have h₄ := hu.2.2.2.2
    rw [ha,h₂] at h₄
    rw [h₂];nlinarith only [h₄]
  apply change_point (by have := Nat.le_mul_of_pos_right p (by omega : 0<j);omega) h₀ h₁ _ hg
  intro n hn hn'
  have h₄ := middle_bound hb ht hp₀ (exact_start hp hp₀ ha) h₃ h₀ h₁ hD hn hn'
  have h₅ : a (p-1)/D≤D-2 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<D)).mpr
    rw [hy,Nat.succ_mul,Nat.succ_mul,mul_comm D];omega
  rw [hy,Nat.mul_div_cancel_left _ (by omega : 0<D+1)] at h₄
  rw [hy] at h₅
  exact h₄.imp_right (fun h' => ⟨h'.1,h'.2.trans (Nat.add_le_add_left h₅ _)⟩)

#print axioms point
end A211384Greedy
