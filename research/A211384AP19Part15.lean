import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 112500 through 119999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_3750 : window 3750 5 := by decide +kernel
private theorem sub_3755 : window 3755 5 := by decide +kernel
private theorem sub_3760 : window 3760 5 := by decide +kernel
private theorem sub_3765 : window 3765 5 := by decide +kernel
private theorem sub_3770 : window 3770 5 := by decide +kernel
private theorem sub_3775 : window 3775 5 := by decide +kernel
private theorem sub_3780 : window 3780 5 := by decide +kernel
private theorem sub_3785 : window 3785 5 := by decide +kernel
private theorem sub_3790 : window 3790 5 := by decide +kernel
private theorem sub_3795 : window 3795 5 := by decide +kernel
private theorem sub_3800 : window 3800 5 := by decide +kernel
private theorem sub_3805 : window 3805 5 := by decide +kernel
private theorem sub_3810 : window 3810 5 := by decide +kernel
private theorem sub_3815 : window 3815 5 := by decide +kernel
private theorem sub_3820 : window 3820 5 := by decide +kernel
private theorem sub_3825 : window 3825 5 := by decide +kernel
private theorem sub_3830 : window 3830 5 := by decide +kernel
private theorem sub_3835 : window 3835 5 := by decide +kernel
private theorem sub_3840 : window 3840 5 := by decide +kernel
private theorem sub_3845 : window 3845 5 := by decide +kernel
private theorem sub_3850 : window 3850 5 := by decide +kernel
private theorem sub_3855 : window 3855 5 := by decide +kernel
private theorem sub_3860 : window 3860 5 := by decide +kernel
private theorem sub_3865 : window 3865 5 := by decide +kernel
private theorem sub_3870 : window 3870 5 := by decide +kernel
private theorem sub_3875 : window 3875 5 := by decide +kernel
private theorem sub_3880 : window 3880 5 := by decide +kernel
private theorem sub_3885 : window 3885 5 := by decide +kernel
private theorem sub_3890 : window 3890 5 := by decide +kernel
private theorem sub_3895 : window 3895 5 := by decide +kernel
private theorem sub_3900 : window 3900 5 := by decide +kernel
private theorem sub_3905 : window 3905 5 := by decide +kernel
private theorem sub_3910 : window 3910 5 := by decide +kernel
private theorem sub_3915 : window 3915 5 := by decide +kernel
private theorem sub_3920 : window 3920 5 := by decide +kernel
private theorem sub_3925 : window 3925 5 := by decide +kernel
private theorem sub_3930 : window 3930 5 := by decide +kernel
private theorem sub_3935 : window 3935 5 := by decide +kernel
private theorem sub_3940 : window 3940 5 := by decide +kernel
private theorem sub_3945 : window 3945 5 := by decide +kernel
private theorem sub_3950 : window 3950 5 := by decide +kernel
private theorem sub_3955 : window 3955 5 := by decide +kernel
private theorem sub_3960 : window 3960 5 := by decide +kernel
private theorem sub_3965 : window 3965 5 := by decide +kernel
private theorem sub_3970 : window 3970 5 := by decide +kernel
private theorem sub_3975 : window 3975 5 := by decide +kernel
private theorem sub_3980 : window 3980 5 := by decide +kernel
private theorem sub_3985 : window 3985 5 := by decide +kernel
private theorem sub_3990 : window 3990 5 := by decide +kernel
private theorem sub_3995 : window 3995 5 := by decide +kernel

theorem sweep_15 : window 3750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_3750 (window.add sub_3755 sub_3760))
    (window.add sub_3765 (window.add sub_3770 sub_3775)))
    (window.add (window.add sub_3780 (window.add sub_3785 sub_3790))
    (window.add sub_3795 (window.add sub_3800 sub_3805))))
    (window.add (window.add (window.add sub_3810 (window.add sub_3815 sub_3820))
    (window.add sub_3825 (window.add sub_3830 sub_3835)))
    (window.add (window.add sub_3840 (window.add sub_3845 sub_3850))
    (window.add (window.add sub_3855 sub_3860)
    (window.add sub_3865 sub_3870)))))
    (window.add (window.add (window.add (window.add sub_3875 (window.add sub_3880 sub_3885))
    (window.add sub_3890 (window.add sub_3895 sub_3900)))
    (window.add (window.add sub_3905 (window.add sub_3910 sub_3915))
    (window.add sub_3920 (window.add sub_3925 sub_3930))))
    (window.add (window.add (window.add sub_3935 (window.add sub_3940 sub_3945))
    (window.add sub_3950 (window.add sub_3955 sub_3960)))
    (window.add (window.add sub_3965 (window.add sub_3970 sub_3975))
    (window.add (window.add sub_3980 sub_3985)
    (window.add sub_3990 sub_3995))))))

end A211384AP19
#print axioms A211384AP19.sweep_15
