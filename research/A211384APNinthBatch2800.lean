import A211384APNinthData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.Ninth
set_option maxHeartbeats 40000000
set_option maxRecDepth 25000

theorem sample_2800 : ∀ n : Fin 100,
    passes (8*(2800+n.val)) && passes (9*(2800+n.val)) := by decide +kernel

theorem sample_2900 : ∀ n : Fin 100,
    passes (8*(2900+n.val)) && passes (9*(2900+n.val)) := by decide +kernel

theorem sample_3000 : ∀ n : Fin 100,
    passes (8*(3000+n.val)) && passes (9*(3000+n.val)) := by decide +kernel

theorem sample_3100 : ∀ n : Fin 100,
    passes (8*(3100+n.val)) && passes (9*(3100+n.val)) := by decide +kernel

theorem sample_3200 : ∀ n : Fin 100,
    passes (8*(3200+n.val)) && passes (9*(3200+n.val)) := by decide +kernel

theorem sample_3300 : ∀ n : Fin 100,
    passes (8*(3300+n.val)) && passes (9*(3300+n.val)) := by decide +kernel

theorem sample_3400 : ∀ n : Fin 100,
    passes (8*(3400+n.val)) && passes (9*(3400+n.val)) := by decide +kernel

end A211384AP.Ninth
#print axioms A211384AP.Ninth.sample_2800
