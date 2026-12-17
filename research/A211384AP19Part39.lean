import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 292500 through 299999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_9750 : window 9750 5 := by decide +kernel
private theorem sub_9755 : window 9755 5 := by decide +kernel
private theorem sub_9760 : window 9760 5 := by decide +kernel
private theorem sub_9765 : window 9765 5 := by decide +kernel
private theorem sub_9770 : window 9770 5 := by decide +kernel
private theorem sub_9775 : window 9775 5 := by decide +kernel
private theorem sub_9780 : window 9780 5 := by decide +kernel
private theorem sub_9785 : window 9785 5 := by decide +kernel
private theorem sub_9790 : window 9790 5 := by decide +kernel
private theorem sub_9795 : window 9795 5 := by decide +kernel
private theorem sub_9800 : window 9800 5 := by decide +kernel
private theorem sub_9805 : window 9805 5 := by decide +kernel
private theorem sub_9810 : window 9810 5 := by decide +kernel
private theorem sub_9815 : window 9815 5 := by decide +kernel
private theorem sub_9820 : window 9820 5 := by decide +kernel
private theorem sub_9825 : window 9825 5 := by decide +kernel
private theorem sub_9830 : window 9830 5 := by decide +kernel
private theorem sub_9835 : window 9835 5 := by decide +kernel
private theorem sub_9840 : window 9840 5 := by decide +kernel
private theorem sub_9845 : window 9845 5 := by decide +kernel
private theorem sub_9850 : window 9850 5 := by decide +kernel
private theorem sub_9855 : window 9855 5 := by decide +kernel
private theorem sub_9860 : window 9860 5 := by decide +kernel
private theorem sub_9865 : window 9865 5 := by decide +kernel
private theorem sub_9870 : window 9870 5 := by decide +kernel
private theorem sub_9875 : window 9875 5 := by decide +kernel
private theorem sub_9880 : window 9880 5 := by decide +kernel
private theorem sub_9885 : window 9885 5 := by decide +kernel
private theorem sub_9890 : window 9890 5 := by decide +kernel
private theorem sub_9895 : window 9895 5 := by decide +kernel
private theorem sub_9900 : window 9900 5 := by decide +kernel
private theorem sub_9905 : window 9905 5 := by decide +kernel
private theorem sub_9910 : window 9910 5 := by decide +kernel
private theorem sub_9915 : window 9915 5 := by decide +kernel
private theorem sub_9920 : window 9920 5 := by decide +kernel
private theorem sub_9925 : window 9925 5 := by decide +kernel
private theorem sub_9930 : window 9930 5 := by decide +kernel
private theorem sub_9935 : window 9935 5 := by decide +kernel
private theorem sub_9940 : window 9940 5 := by decide +kernel
private theorem sub_9945 : window 9945 5 := by decide +kernel
private theorem sub_9950 : window 9950 5 := by decide +kernel
private theorem sub_9955 : window 9955 5 := by decide +kernel
private theorem sub_9960 : window 9960 5 := by decide +kernel
private theorem sub_9965 : window 9965 5 := by decide +kernel
private theorem sub_9970 : window 9970 5 := by decide +kernel
private theorem sub_9975 : window 9975 5 := by decide +kernel
private theorem sub_9980 : window 9980 5 := by decide +kernel
private theorem sub_9985 : window 9985 5 := by decide +kernel
private theorem sub_9990 : window 9990 5 := by decide +kernel
private theorem sub_9995 : window 9995 5 := by decide +kernel

theorem sweep_39 : window 9750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_9750 (window.add sub_9755 sub_9760))
    (window.add sub_9765 (window.add sub_9770 sub_9775)))
    (window.add (window.add sub_9780 (window.add sub_9785 sub_9790))
    (window.add sub_9795 (window.add sub_9800 sub_9805))))
    (window.add (window.add (window.add sub_9810 (window.add sub_9815 sub_9820))
    (window.add sub_9825 (window.add sub_9830 sub_9835)))
    (window.add (window.add sub_9840 (window.add sub_9845 sub_9850))
    (window.add (window.add sub_9855 sub_9860)
    (window.add sub_9865 sub_9870)))))
    (window.add (window.add (window.add (window.add sub_9875 (window.add sub_9880 sub_9885))
    (window.add sub_9890 (window.add sub_9895 sub_9900)))
    (window.add (window.add sub_9905 (window.add sub_9910 sub_9915))
    (window.add sub_9920 (window.add sub_9925 sub_9930))))
    (window.add (window.add (window.add sub_9935 (window.add sub_9940 sub_9945))
    (window.add sub_9950 (window.add sub_9955 sub_9960)))
    (window.add (window.add sub_9965 (window.add sub_9970 sub_9975))
    (window.add (window.add sub_9980 sub_9985)
    (window.add sub_9990 sub_9995))))))

end A211384AP19
#print axioms A211384AP19.sweep_39
