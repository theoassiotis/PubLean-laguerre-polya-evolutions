import GLNSpde.Draft.Theorem16
import GLNSpde.Entire.HuaPickrellISDEStaticLift
import GLNSpde.Entire.RiderValkoISDEExactNativeEquilibrium




namespace GLNSpde
open Draft

/-- Both kernels use the same reciprocal variable, Jacobian and
diagonal derivative. -/
theorem inverseBesselKernelPhysical_eq_native (ν : ℝ) :
    inverseBesselKernelPhysical ν = ISDE.inverseBesselKernel ν := rfl

 
theorem theorem16_proved (ν : ℝ) (s : ℂ) : theorem16 ν s := by
  refine ⟨?_, theorem16Cauchy_proved s⟩
  rw [inverseBesselKernelPhysical_eq_native]
  exact theorem16RiderValko_nativeScaleFour ν

end GLNSpde
