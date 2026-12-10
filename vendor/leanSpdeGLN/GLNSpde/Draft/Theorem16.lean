module

public import GLNSpde.Draft.Statements

 

@[expose] public section

namespace GLNSpde.Draft

/-- The kernel in (19) in the physical `X / N` coordinates, with the
removable diagonal of the hard-edge Bessel kernel. -/
noncomputable def inverseBesselKernelPhysical (ν x y : ℝ) : ℝ :=
  let u := 4 / x
  let v := 4 / y
  let numerator (a : ℝ) :=
    Real.sqrt a * besselJ (ν + 1) (Real.sqrt a) * besselJ ν (Real.sqrt v) -
      Real.sqrt v * besselJ (ν + 1) (Real.sqrt v) * besselJ ν (Real.sqrt a)
  4 / (x * y) *
    (if u = v then deriv numerator u / 2 else numerator u / (2 * (u - v)))



def theorem16 (ν : ℝ) (s : ℂ) : Prop :=
  theorem16RiderValko ν (inverseBesselKernelPhysical ν) ∧
    theorem16Cauchy s (1 / 2) (huaPickrellKernelFromOrbital s.re)

end GLNSpde.Draft
