import A211384Bit19Batch

/-!
# Upper bound for the packed counters on 1366656 through 1458815
-/
namespace A211384Bit19
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

private theorem piece_3559 : window 3559 8 1988700000 := by decide +kernel
private theorem piece_3567 : window 3567 8 1988700000 := by decide +kernel
private theorem piece_3575 : window 3575 8 1988700000 := by decide +kernel
private theorem piece_3583 : window 3583 8 1988700000 := by decide +kernel
private theorem piece_3591 : window 3591 8 1988700000 := by decide +kernel
private theorem piece_3599 : window 3599 8 1988700000 := by decide +kernel
private theorem piece_3607 : window 3607 8 1988700000 := by decide +kernel
private theorem piece_3615 : window 3615 8 1988700000 := by decide +kernel
private theorem piece_3623 : window 3623 8 1988700000 := by decide +kernel
private theorem piece_3631 : window 3631 8 1988700000 := by decide +kernel
private theorem piece_3639 : window 3639 8 1988700000 := by decide +kernel
private theorem piece_3647 : window 3647 8 1988700000 := by decide +kernel
private theorem piece_3655 : window 3655 8 1988700000 := by decide +kernel
private theorem piece_3663 : window 3663 8 1988700000 := by decide +kernel
private theorem piece_3671 : window 3671 8 1988700000 := by decide +kernel
private theorem piece_3679 : window 3679 8 1988700000 := by decide +kernel
private theorem piece_3687 : window 3687 8 1988700000 := by decide +kernel
private theorem piece_3695 : window 3695 8 1988700000 := by decide +kernel
private theorem piece_3703 : window 3703 8 1988700000 := by decide +kernel
private theorem piece_3711 : window 3711 8 1988700000 := by decide +kernel
private theorem piece_3719 : window 3719 8 1988700000 := by decide +kernel
private theorem piece_3727 : window 3727 8 1988700000 := by decide +kernel
private theorem piece_3735 : window 3735 8 1988700000 := by decide +kernel
private theorem piece_3743 : window 3743 8 1988700000 := by decide +kernel
private theorem piece_3751 : window 3751 8 1988700000 := by decide +kernel
private theorem piece_3759 : window 3759 8 1988700000 := by decide +kernel
private theorem piece_3767 : window 3767 8 1988700000 := by decide +kernel
private theorem piece_3775 : window 3775 8 1988700000 := by decide +kernel
private theorem piece_3783 : window 3783 8 1988700000 := by decide +kernel
private theorem piece_3791 : window 3791 8 1988700000 := by decide +kernel

theorem strip_3559 : window 3559 240 1988700000 :=
  (window.add (window.add (window.add (window.add piece_3559 (window.add piece_3567 piece_3575))
    (window.add (window.add piece_3583 piece_3591)
    (window.add piece_3599 piece_3607)))
    (window.add (window.add (window.add piece_3615 piece_3623)
    (window.add piece_3631 piece_3639))
    (window.add (window.add piece_3647 piece_3655)
    (window.add piece_3663 piece_3671))))
    (window.add (window.add (window.add piece_3679 (window.add piece_3687 piece_3695))
    (window.add (window.add piece_3703 piece_3711)
    (window.add piece_3719 piece_3727)))
    (window.add (window.add (window.add piece_3735 piece_3743)
    (window.add piece_3751 piece_3759))
    (window.add (window.add piece_3767 piece_3775)
    (window.add piece_3783 piece_3791)))))

end A211384Bit19
#print axioms A211384Bit19.strip_3559
