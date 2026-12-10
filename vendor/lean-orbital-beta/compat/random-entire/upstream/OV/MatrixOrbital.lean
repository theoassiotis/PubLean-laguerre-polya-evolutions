module

public import OV.UnitaryHaar
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! # Haar orbital matrix laws, parametrised by the ordered spectrum -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace OV.MatrixModel

@[simp] theorem conjugate_one {N : ℕ} (A : Hermitian N) : conjugate (1 : UnitaryMatrix N) A = A := by
  apply Subtype.ext
  simp [conjugate]

theorem conjugate_mul {N : ℕ} (U V : UnitaryMatrix N) (A : Hermitian N) :
    conjugate (U * V) A = conjugate U (conjugate V A) := by
  apply Subtype.ext
  simp only [conjugate, Submonoid.coe_mul, star_mul, mul_assoc]

noncomputable def matrixOrbitMap (N : ℕ) (p : Tuple N × UnitaryMatrix N) : Hermitian N :=
  conjugate p.2 (diagonal p.1)

theorem continuous_matrixOrbitMap (N : ℕ) : Continuous (matrixOrbitMap N) :=
  (continuous_conjugate N).comp (continuous_snd.prodMk ((continuous_diagonal N).comp continuous_fst))

theorem measurable_matrixOrbitMap (N : ℕ) : Measurable (matrixOrbitMap N) :=
  (continuous_matrixOrbitMap N).measurable

noncomputable def matrixOrbitalKernel (N : ℕ) : Kernel (Tuple N) (Hermitian N) :=
  ((Kernel.id : Kernel (Tuple N) (Tuple N)).prod
    (Kernel.const _ (unitaryHaar N))).map (matrixOrbitMap N)

instance matrixOrbitalKernel_markov (N : ℕ) : IsMarkovKernel (matrixOrbitalKernel N) := by
  unfold matrixOrbitalKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_matrixOrbitMap N)

theorem matrixOrbitalKernel_apply (N : ℕ) (x : Tuple N) :
    matrixOrbitalKernel N x = (unitaryHaar N).map (fun U => conjugate U (diagonal x)) := by
  rw [matrixOrbitalKernel, Kernel.map_apply _ (measurable_matrixOrbitMap N),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_matrixOrbitMap N) measurable_prodMk_left]
  rfl

noncomputable def matrixOrbitalProbability (N : ℕ) (x : Tuple N) : ProbabilityMeasure (Hermitian N) :=
  ((diracProba x).prod (unitaryHaarProbability N)).map (matrixOrbitMap N)

theorem matrixOrbitalProbability_toMeasure (N : ℕ) (x : Tuple N) :
    (matrixOrbitalProbability N x : Measure (Hermitian N)) = matrixOrbitalKernel N x := by
  rw [matrixOrbitalKernel_apply]
  change Measure.map (matrixOrbitMap N) ((Measure.dirac x).prod (unitaryHaar N)) = _
  rw [Measure.dirac_prod, Measure.map_map (measurable_matrixOrbitMap N) measurable_prodMk_left]
  rfl

theorem continuous_matrixOrbitalProbability (N : ℕ) : Continuous (matrixOrbitalProbability N) :=
  (ProbabilityMeasure.continuous_map (continuous_matrixOrbitMap N)).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk continuous_const))

/-- The orbital law has exactly the supplied spectrum, with all collisions retained. -/
theorem matrixOrbitalKernel_spectrum (N : ℕ) (x : Tuple N) :
    (matrixOrbitalKernel N x).map eigenvalues = Measure.dirac x := by
  have hm : Measurable (fun U : UnitaryMatrix N => conjugate U (diagonal x)) :=
    ((continuous_conjugate N).comp (continuous_id.prodMk continuous_const)).measurable
  rw [matrixOrbitalKernel_apply, Measure.map_map (measurable_eigenvalues N) hm]
  have he : eigenvalues ∘ (fun U : UnitaryMatrix N => conjugate U (diagonal x)) = fun _ => x := by
    funext U
    change eigenvalues (conjugate U (diagonal x)) = x
    rw [eigenvalues_conjugate, eigenvalues_diagonal]
  rw [he]
  simp

/-- Haar orbital laws are unitarily invariant. -/
theorem matrixOrbitalKernel_invariant (N : ℕ) (x : Tuple N) (V : UnitaryMatrix N) :
    (matrixOrbitalKernel N x).map (conjugate V) = matrixOrbitalKernel N x := by
  have hV : Measurable (conjugate V) :=
    ((continuous_conjugate N).comp (continuous_const.prodMk continuous_id)).measurable
  have hm : Measurable (fun U : UnitaryMatrix N => conjugate U (diagonal x)) :=
    ((continuous_conjugate N).comp (continuous_id.prodMk continuous_const)).measurable
  rw [matrixOrbitalKernel_apply, Measure.map_map hV hm]
  have he : conjugate V ∘ (fun U : UnitaryMatrix N => conjugate U (diagonal x)) =
      (fun U => conjugate U (diagonal x)) ∘ (fun U => V * U) := by
    funext U
    exact (conjugate_mul V U (diagonal x)).symm
  rw [he, ← Measure.map_map hm (measurable_const_mul V), map_mul_left_eq_self]

end OV.MatrixModel
