import A211384SixthRatio

/-!
# Comparing individual sixth powers at two nearby base values

In increasing order use W/D = X−(X−1)/(H+1). In decreasing order use
E/D = X−1+X/(H−1). Choosing the sign this way prevents cancellation.
-/

namespace A211384ABC.Twisted
set_option maxHeartbeats 1600000
variable {H X D A B c f J Z N G K u v : ℕ}

private theorem upper_difference {W V : ℕ}
    (hh : 1<H) (hj : H<J) (hx : 1<X) (hz : X≤Z) (hd : 0<D) (hn : 0<N)
    (hw : D*(X*H+1)=(H+1)*W)
    (hv : N*(Z*J+1)=(J+1)*V) :
    ∃ y : ℕ, 0<y ∧ N*W+y=D*V ∧
      H*J*y ≤ 4*D*N*((Z-X)*H*J+X*(J-H)) := by
  have hh₀ : 0<H := by omega
  have hj₀ : 0<J := by omega
  have h₀ := Nat.sub_add_cancel hz
  have h₁ := Nat.sub_add_cancel hj.le
  have h₂ := Nat.sub_add_cancel hx.le
  let M := (H+1)*(J+1)
  have h₃ : M*(N*W)+D*N*((Z-X)*J*(H+1)+(X-1)*(J-H))=M*(D*V) := by
    unfold M
    linarith only [congrArg (fun a => N*(J+1)*a) hw,
      congrArg (fun b => D*(H+1)*b) hv,congrArg (fun a => D*N*J*(H+1)*a) h₀,
      congrArg (fun a => D*N*X*a) h₁,congrArg (fun a => D*N*(J-H)*a) h₂,
      congrArg (fun a => D*N*a) h₁]
  have h₄ : N*W<D*V := by
    apply Nat.lt_of_mul_lt_mul_left (a:=M)
    rw [←h₃]
    have h₅ := Nat.sub_pos_of_lt hx
    have h₆ := Nat.sub_pos_of_lt hj
    exact Nat.lt_add_of_pos_right (by positivity)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le h₄.le
  have h₅ : M*y=D*N*((Z-X)*J*(H+1)+(X-1)*(J-H)) := by
    rw [hy,mul_add M] at h₃
    exact (Nat.add_left_cancel h₃).symm
  refine ⟨y,by omega,hy.symm,?_⟩
  have h₆ : H*J ≤ M := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  apply le_trans (Nat.mul_le_mul_right _ h₆)
  rw [h₅,show 4*D*N=D*N*4 by ring,mul_assoc (D*N) 4]
  apply Nat.mul_le_mul_left
  linarith only [Nat.mul_le_mul_left ((Z-X)*J) (show H+1≤4*H by omega),
    Nat.mul_le_mul_right (J-H) (show X-1≤4*X by omega)]

private theorem lower_difference {E U : ℕ}
    (hh : 1<H) (hj : H<J) (hz : 1<Z) (hx : Z≤X) (hd : 0<D) (hn : 0<N)
    (he : D*((X-1)*H+1)=(H-1)*E)
    (hu : N*((Z-1)*J+1)=(J-1)*U) :
    ∃ y : ℕ, 0<y ∧ D*U+y=N*E ∧
      H*J*y ≤ 4*D*N*((X-Z)*H*J+X*(J-H)) := by
  have hh₀ : 0<H-1 := by omega
  have hj₀ : 0<J-1 := by omega
  let M := (H-1)*(J-1)
  have h₀ : ((X-1)*H+1)*(J-1)=((Z-1)*J+1)*(H-1)+(X-Z)*H*(J-1)+Z*(J-H) := by
    have h₀ : X-1+1=X := by omega
    have h₁ : Z-1+1=Z := by omega
    have h₂ : H-1+1=H := by omega
    have h₃ : J-1+1=J := by omega
    have h₄ : X-Z+Z=X := by omega
    have h₅ : J-H+H=J := by omega
    linarith only [congrArg (·*(H*(J-1))) h₀,congrArg (·*(J*(H-1))) h₁,
      congrArg (·*(J*(Z-1))) h₂,congrArg (·*(H*(Z-1))) h₃,
      congrArg (·*(H*(J-1))) h₄,congrArg (·*Z) h₅,h₂,h₃,
      congrArg (·*(H*(J-1))) h₁,congrArg (·*H) h₁,congrArg (·*J) h₁]
  have h₁ : M*(D*U)+D*N*((X-Z)*H*(J-1)+Z*(J-H))=M*(N*E) := by
    unfold M
    linarith only [congrArg (fun a => N*(J-1)*a) he,
      congrArg (fun b => D*(H-1)*b) hu,congrArg (fun a => D*N*a) h₀]
  have h₂ : D*U<N*E := by
    apply Nat.lt_of_mul_lt_mul_left (a:=M)
    rw [←h₁]
    have h₃ := Nat.sub_pos_of_lt hj
    exact Nat.lt_add_of_pos_right (by positivity)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le h₂.le
  have h₃ : M*y=D*N*((X-Z)*H*(J-1)+Z*(J-H)) := by
    rw [hy,mul_add M] at h₁
    exact (Nat.add_left_cancel h₁).symm
  refine ⟨y,by omega,hy.symm,?_⟩
  have h₄ : H*J ≤ 4*M := by
    unfold M
    linarith only [Nat.mul_le_mul (show H≤2*(H-1) by omega) (show J≤2*(J-1) by omega)]
  apply le_trans (Nat.mul_le_mul_right _ h₄)
  rw [mul_assoc,h₃]
  linarith only [Nat.mul_le_mul_left (4*D*N*(X-Z)*H) (Nat.sub_le J 1),
    Nat.mul_le_mul_left (4*D*N*(J-H)) hx]

theorem individual (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hj : H<J) :
    ∃ a b s t y : ℕ, 0<a ∧ 0<b ∧ 0<s ∧ 0<t ∧ 0<y ∧
      a*b ≤ (A*B)*(G*K)*D*N ∧ a*s^6+y=b*t^6 ∧ D*N*X ≤ 2*(b*t^6) ∧
      H*J*y ≤ 4*D*N*(Nat.dist X Z*H*J+X*(J-H)) := by
  obtain ⟨hx,ha,hb,hc,hf⟩ := p.pos
  obtain ⟨hz,hg,hk,hu,hv⟩ := q.pos
  have hd := p.hd
  have hn := q.hd
  rcases le_total X Z with h|h
  · obtain ⟨y,hy,h₁,h₂⟩ := upper_difference p.hh hj hx h hd hn p.hv q.hv
    rw [Nat.dist_eq_sub_of_le h]
    refine ⟨N*B,D*K,f,v,y,by positivity,by positivity,hf,hv,hy,?_,?_,?_,h₂⟩
    · have h₃ := Nat.mul_le_mul (Nat.le_mul_of_pos_left B ha) (Nat.le_mul_of_pos_left K hg)
      linarith only [Nat.mul_le_mul_right (D*N) h₃]
    · rwa [mul_assoc N,mul_assoc D]
    linarith only [Nat.mul_le_mul_left (D*N) h,Nat.mul_le_mul_left D q.heights.2.2.1]
  obtain ⟨y,hy,h₁,h₂⟩ := lower_difference p.hh hj hz h hd hn p.hu q.hu
  rw [Nat.dist_eq_sub_of_le_right h]
  refine ⟨D*G,N*A,u,c,y,by positivity,by positivity,hu,hc,hy,?_,?_,?_,h₂⟩
  · have h₃ := Nat.mul_le_mul (Nat.le_mul_of_pos_right A hb) (Nat.le_mul_of_pos_right G hk)
    linarith only [Nat.mul_le_mul_right (D*N) h₃]
  · rwa [mul_assoc D,mul_assoc N]
  linarith only [Nat.mul_le_mul_left N p.heights.1]

end A211384ABC.Twisted
