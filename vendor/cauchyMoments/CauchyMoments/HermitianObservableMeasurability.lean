/- Measurability and characteristic-polynomial invariance of actual Hermitian traces. -/
module
public import CauchyMoments.HermitianSpectralFunctions
public import CauchyMoments.HermitianCoordinates
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Measurability of actual Hermitian trace observables

Continuous scalar functions give continuous traces of the actual functional
calculus on the Hermitian matrix carrier. A pointwise limit of continuous
scalar functions therefore gives a measurable trace, by the finite spectral
trace identity. No measurable choice of eigenvectors or eigenvalues is used.

For each complex absolute-power exponent, explicit continuous approximants
have a uniformly positive regularized base and a vanishing cutoff at zero.
They eventually equal the source scalar function at every nonzero point;
the zero exponent is handled by the constant function one. This proves
measurability of the actual source trace observable for every matrix size
and complex exponent. The operator-norm scope preserves Mathlib's existing
entry-coordinate matrix topology.

Equal characteristic polynomials also give equal functional-calculus traces,
providing class-invariance infrastructure without a probability-law premise.
-/

public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
namespace CauchyMoments

theorem continuous_trace_hermitianComplexCFC (N : ℕ) (f : ℝ → ℂ) (hf : Continuous f) :
    Continuous (fun H : HermitianMatrix N => Matrix.trace
      (hermitianComplexCFC (H:Matrix (Fin N) (Fin N) ℂ) (HermitianMatrix.isHermitian H) f)) := by
  have hr : Continuous (fun H : HermitianMatrix N => cfc (fun x => (f x).re)
      (H:Matrix (Fin N) (Fin N) ℂ)) := by
    exact Continuous.cfc_of_mem_nhdsSet _ (s:=Set.univ) (by simp) continuous_subtype_val
      (fun H => H.property) (Complex.continuous_re.comp hf).continuousOn
  have hi : Continuous (fun H : HermitianMatrix N => cfc (fun x => (f x).im)
      (H:Matrix (Fin N) (Fin N) ℂ)) := by
    exact Continuous.cfc_of_mem_nhdsSet _ (s:=Set.univ) (by simp) continuous_subtype_val
      (fun H => H.property) (Complex.continuous_im.comp hf).continuousOn
  exact (hr.add (hi.const_smul Complex.I)).matrix_trace

theorem measurable_trace_hermitianComplexCFC_of_tendsto (N : ℕ)
    (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ) (hF : ∀ m, Continuous (F m))
    (hlim : ∀ x, Tendsto (fun m => F m x) atTop (𝓝 (f x))) :
    Measurable (fun H : HermitianMatrix N => Matrix.trace
      (hermitianComplexCFC (H:Matrix (Fin N) (Fin N) ℂ) (HermitianMatrix.isHermitian H) f)) := by
  apply measurable_of_tendsto_metrizable
    (fun m => (continuous_trace_hermitianComplexCFC N (F m) (hF m)).measurable)
  apply tendsto_pi_nhds.mpr
  intro H
  simp only [trace_hermitianComplexCFC]
  exact tendsto_finsetSum _ (fun i _ => hlim ((HermitianMatrix.isHermitian H).eigenvalues i))

@[expose] def hermitianAbsolutePowerApprox (z : ℂ) (m : ℕ) (x : ℝ) : ℂ :=
  if z=0 then 1 else
    ((min 1 (((m:ℝ)+1)*|x|):ℝ):ℂ)*
      ((max |x| (1/((m:ℝ)+1)):ℝ):ℂ)^z

theorem continuous_hermitianAbsolutePowerApprox (z : ℂ) (m : ℕ) :
    Continuous (hermitianAbsolutePowerApprox z m) := by
  change Continuous (fun x : ℝ => hermitianAbsolutePowerApprox z m x)
  by_cases hz : z=0
  · simp only [hermitianAbsolutePowerApprox,ite_eq_left hz]
    exact continuous_const
  · simp only [hermitianAbsolutePowerApprox,ite_eq_right hz]
    apply Continuous.mul
    · fun_prop
    · apply continuous_iff_continuousAt.mpr
      intro x
      have hpos : 0<max |x| (1/((m:ℝ)+1)) :=
        lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have hg : ContinuousAt (fun y : ℝ => max |y| (1/((m:ℝ)+1))) x :=
        (continuous_abs.max continuous_const).continuousAt
      exact (Complex.continuousAt_ofReal_cpow_const _ z (Or.inr hpos.ne')).comp
        (f:=fun y : ℝ => max |y| (1/((m:ℝ)+1))) (x:=x) hg

theorem tendsto_hermitianAbsolutePowerApprox (z : ℂ) (x : ℝ) :
    Tendsto (fun m => hermitianAbsolutePowerApprox z m x) atTop (𝓝 (((|x|:ℝ):ℂ)^z)) := by
  by_cases hz : z=0
  · simp only [hermitianAbsolutePowerApprox,hz,Complex.cpow_zero]
    exact tendsto_const_nhds
  · by_cases hx : x=0
    · subst x
      simp only [hermitianAbsolutePowerApprox,ite_eq_right hz,abs_zero,mul_zero,
        min_eq_right (by norm_num : (0:ℝ)≤1),Complex.ofReal_zero,zero_mul,Complex.zero_cpow hz]
      exact tendsto_const_nhds
    · have hpos : 0 < |x| := abs_pos.mpr hx
      obtain ⟨M,hM⟩ := exists_nat_gt (1/|x|)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop M] with m hm
      have hcast : (M:ℝ)≤m := by exact_mod_cast hm
      have hmul : 1≤((m:ℝ)+1)*|x| := (div_le_iff₀ hpos).mp (by linarith)
      have hdiv : 1/((m:ℝ)+1)≤|x| := by
        apply (div_le_iff₀ (by positivity : (0:ℝ)<(m:ℝ)+1)).mpr
        nlinarith [hmul]
      simp only [hermitianAbsolutePowerApprox,ite_eq_right hz,min_eq_left hmul,
        max_eq_left hdiv,Complex.ofReal_one,one_mul]

theorem measurable_trace_hermitianMomentObservable (N : ℕ) (k : ℂ) :
    Measurable (fun H : HermitianMatrix N => Matrix.trace
      (hermitianMomentObservable (H:Matrix (Fin N) (Fin N) ℂ) (HermitianMatrix.isHermitian H) k)) := by
  apply measurable_trace_hermitianComplexCFC_of_tendsto N
    (fun m x => hermitianAbsolutePowerApprox (2*k+2) m x+hermitianAbsolutePowerApprox (2*k) m x)
  · intro m
    exact (continuous_hermitianAbsolutePowerApprox _ m).add (continuous_hermitianAbsolutePowerApprox _ m)
  · intro x
    exact (tendsto_hermitianAbsolutePowerApprox _ x).add (tendsto_hermitianAbsolutePowerApprox _ x)

theorem trace_hermitianComplexCFC_eq_of_charpoly_eq {N : ℕ}
    (H K : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hchar : H.charpoly=K.charpoly) (f : ℝ → ℂ) :
    Matrix.trace (hermitianComplexCFC H hH f)=Matrix.trace (hermitianComplexCFC K hK f) := by
  rw [trace_hermitianComplexCFC,trace_hermitianComplexCFC,
    (hH.eigenvalues_eq_eigenvalues_iff hK).mpr hchar]

theorem trace_hermitianMomentObservable_eq_of_charpoly_eq {N : ℕ}
    (H K : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hchar : H.charpoly=K.charpoly) (k : ℂ) :
    Matrix.trace (hermitianMomentObservable H hH k)=Matrix.trace (hermitianMomentObservable K hK k) :=
  trace_hermitianComplexCFC_eq_of_charpoly_eq H K hH hK hchar _

end CauchyMoments
end
