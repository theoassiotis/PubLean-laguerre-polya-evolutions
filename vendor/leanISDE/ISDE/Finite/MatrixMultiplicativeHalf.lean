import ISDE.Finite.MatrixSDE
import MatrixBougerol.JointMultiplicativeProduct
import MatrixBougerol.JointSourceMatrices
import MatrixBougerol.MultiplicativeProcessConstruction
import MatrixBougerol.VariationIto

/-! The multiplicative matrix and its inverse in (86)–(87) of
arXiv:2408.00717v2. Both use the same real and imaginary Brownian
coordinates, with coefficients (1/2) and (-1/2). -/

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.MultiplicativeProcessConstruction (stateEquiv unflatten lipschitzWith_unflatten)
open MatrixBougerol.JointSourceMatrices (continuous_matrixOfCoordinates)
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.ContinuousMatrixItoProduct
open MatrixBougerol.VariationIto (coordinateItoSum)
open MatrixBougerol.JointMultiplicativeProduct (continuousLocalIto_add_eq_zero)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def noiseScaleRatio (scale : ℝ) : ℝ :=
  scale / MatrixBougerol.InverseAlgebra.noiseScale

private theorem nativeNoiseScale_ne_zero : MatrixBougerol.InverseAlgebra.noiseScale ≠ 0 := by
  unfold MatrixBougerol.InverseAlgebra.noiseScale
  positivity

/-- Coordinate adapter for a common real scalar multiplying the complex noise. -/
noncomputable def matrixMultiplicativeNoise (scale : ℝ) (u : MatrixDriver N)
    (z : Bool → MatrixDriver N → ℝ) (b : Bool) : MatrixDriver N → ℝ :=
  noiseScaleRatio scale • jointDiffusionCoordinates u z b

theorem matrixOfCoordinates_multiplicativeNoise_forward
    (scale : ℝ) (u : MatrixDriver N) (z : Bool → MatrixDriver N → ℝ) :
    matrixOfCoordinates (matrixMultiplicativeNoise scale u z true) =
      scale • (matrixOfCoordinates (z true) * matrixDirection u) := by
  change matrixOfCoordinates (driftCoordinates (noiseScaleRatio scale) (jointDiffusionCoordinates u z true)) = _
  rw [matrixOfCoordinates_drift, matrixOfCoordinates_jointDiffusion_M, smul_smul,
    noiseScaleRatio, div_mul_cancel₀ _ nativeNoiseScale_ne_zero]

theorem matrixOfCoordinates_multiplicativeNoise_inverse
    (scale : ℝ) (u : MatrixDriver N) (z : Bool → MatrixDriver N → ℝ) :
    matrixOfCoordinates (matrixMultiplicativeNoise scale u z false) =
      (-scale) • (matrixDirection u * matrixOfCoordinates (z false)) := by
  change matrixOfCoordinates (driftCoordinates (noiseScaleRatio scale) (jointDiffusionCoordinates u z false)) = _
  rw [matrixOfCoordinates_drift, matrixOfCoordinates_jointDiffusion_K, smul_smul, mul_neg,
    noiseScaleRatio, div_mul_cancel₀ _ nativeNoiseScale_ne_zero]

private noncomputable def noiseLipschitz (scale : ℝ) : ℝ≥0 :=
  ‖noiseScaleRatio scale‖₊ * ‖MatrixBougerol.InverseAlgebra.noiseScale‖₊

private theorem lipschitzWith_matrixMultiplicativeNoise
    (scale : ℝ) (u c : MatrixDriver N) (b : Bool) :
    LipschitzWith (noiseLipschitz scale) (fun z => matrixMultiplicativeNoise scale u z b c) :=
  (lipschitzWith_smul (noiseScaleRatio scale) (β := ℝ)).comp (lipschitzWith_jointDiffusionCoordinate u c b)

theorem continuous_matrixMultiplicativeNoise (scale : ℝ) (u c : MatrixDriver N) (b : Bool) :
    Continuous (fun z => matrixMultiplicativeNoise scale u z b c) :=
  (lipschitzWith_matrixMultiplicativeNoise scale u c b).continuous

/-- Two continuous adapted coordinate processes with initial matrices I.
At scale `1/2`, the forward block is (M^{(-\nu)}) in (86). The inverse block uses
left multiplication by the negative of each corresponding driver. -/
structure MatrixMultiplicativeSolution
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P) (scale ν : ℝ) where
  Z : ℝ≥0 → Ω → Bool → MatrixDriver N → ℝ
  adapted : StronglyAdapted D.filtration Z
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)
  initial : ∀ᵐ ω ∂P, ∀ b, matrixOfCoordinates (Z 0 ω b) = 1
  equation : ∀ b c T, (fun ω => Z T ω b c - Z 0 ω b c -
    ∫ r in Ioc (0 : ℝ) (T : ℝ), jointDriftCoordinates ν (Z r.toNNReal ω) b c) =ᵐ[P]
    fun ω => ∑ u : MatrixDriverIndex N, continuousLocalIto (D.brownian u) D.filtration
      (D.adapted u) (D.independent u)
      (fun t ω => matrixMultiplicativeNoise scale (matrixDriver N u) (Z t ω) b c)
      (fun t => (continuous_matrixMultiplicativeNoise scale (matrixDriver N u) c b)
        |>.comp_stronglyMeasurable (adapted t))
      (continuous.mono fun _ hc =>
        (continuous_matrixMultiplicativeNoise scale (matrixDriver N u) c b).comp hc) T ω

namespace MatrixMultiplicativeSolution

variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {scale ν : ℝ}

abbrev forward (X : MatrixMultiplicativeSolution D scale ν) : ℝ≥0 → Ω → ComplexMatrix N :=
  fun t ω => matrixOfCoordinates (X.Z t ω true)

abbrev inverse (X : MatrixMultiplicativeSolution D scale ν) : ℝ≥0 → Ω → ComplexMatrix N :=
  fun t ω => matrixOfCoordinates (X.Z t ω false)

theorem forward_adapted (X : MatrixMultiplicativeSolution D scale ν) :
    StronglyAdapted D.filtration X.forward :=
  fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable
    ((continuous_apply true).comp_stronglyMeasurable (X.adapted t))

theorem inverse_adapted (X : MatrixMultiplicativeSolution D scale ν) :
    StronglyAdapted D.filtration X.inverse :=
  fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable
    ((continuous_apply false).comp_stronglyMeasurable (X.adapted t))

theorem forward_continuous (X : MatrixMultiplicativeSolution D scale ν) :
    ∀ᵐ ω ∂P, Continuous (fun t => X.forward t ω) :=
  X.continuous.mono fun _ hc => continuous_matrixOfCoordinates.comp ((continuous_apply true).comp hc)

theorem inverse_continuous (X : MatrixMultiplicativeSolution D scale ν) :
    ∀ᵐ ω ∂P, Continuous (fun t => X.inverse t ω) :=
  X.continuous.mono fun _ hc => continuous_matrixOfCoordinates.comp ((continuous_apply false).comp hc)


abbrev block (S : MatrixMultiplicativeSolution D scale ν) (q : Bool) : ℝ≥0 → Ω → ComplexMatrix N :=
  fun t ω => matrixOfCoordinates (S.Z t ω q)

noncomputable def drift (S : MatrixMultiplicativeSolution D scale ν) (q : Bool) :
    ℝ≥0 → Ω → ComplexMatrix N :=
  fun t ω => matrixOfCoordinates (jointDriftCoordinates ν (S.Z t ω) q)

noncomputable def noise (S : MatrixMultiplicativeSolution D scale ν) (q : Bool)
    (u : MatrixDriverIndex N) : ℝ≥0 → Ω → ComplexMatrix N :=
  fun t ω => matrixOfCoordinates (matrixMultiplicativeNoise scale (matrixDriver N u) (S.Z t ω) q)

theorem drift_forward (S : MatrixMultiplicativeSolution D scale ν) (t : ℝ≥0) (ω : Ω) :
    S.drift true t ω = ν • S.forward t ω :=
  matrixOfCoordinates_jointDrift ν (S.Z t ω) true

theorem drift_inverse (S : MatrixMultiplicativeSolution D scale ν) (t : ℝ≥0) (ω : Ω) :
    S.drift false t ω = (-ν) • S.inverse t ω :=
  matrixOfCoordinates_jointDrift ν (S.Z t ω) false

theorem noise_forward (S : MatrixMultiplicativeSolution D scale ν)
    (u : MatrixDriverIndex N) (t : ℝ≥0) (ω : Ω) :
    S.noise true u t ω = scale • (S.forward t ω * matrixDirection (matrixDriver N u)) :=
  matrixOfCoordinates_multiplicativeNoise_forward scale (matrixDriver N u) (S.Z t ω)

theorem noise_inverse (S : MatrixMultiplicativeSolution D scale ν)
    (u : MatrixDriverIndex N) (t : ℝ≥0) (ω : Ω) :
    S.noise false u t ω = (-scale) • (matrixDirection (matrixDriver N u) * S.inverse t ω) :=
  matrixOfCoordinates_multiplicativeNoise_inverse scale (matrixDriver N u) (S.Z t ω)

theorem drift_continuous (S : MatrixMultiplicativeSolution D scale ν) (q : Bool) :
    ∀ᵐ ω ∂P, Continuous (fun t => S.drift q t ω) :=
  S.continuous.mono fun _ hc => continuous_matrixOfCoordinates.comp
    ((continuous_pi fun c => (lipschitzWith_jointDriftCoordinate ν q c).continuous).comp hc)

theorem noise_continuous (S : MatrixMultiplicativeSolution D scale ν) (q : Bool)
    (u : MatrixDriverIndex N) : ∀ᵐ ω ∂P, Continuous (fun t => S.noise q u t ω) :=
  S.continuous.mono fun _ hc => continuous_matrixOfCoordinates.comp
    ((continuous_pi fun c => continuous_matrixMultiplicativeNoise scale (matrixDriver N u) c q).comp hc)

theorem noise_adapted (S : MatrixMultiplicativeSolution D scale ν) (q : Bool)
    (u : MatrixDriverIndex N) : StronglyAdapted D.filtration (S.noise q u) :=
  fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable
    ((continuous_pi fun c => continuous_matrixMultiplicativeNoise scale (matrixDriver N u) c q)
      |>.comp_stronglyMeasurable (S.adapted t))

/-- The canonical matrix entry residuals for the forward and inverse blocks. -/
theorem matrixEquation (S : MatrixMultiplicativeSolution D scale ν) (q r : Bool)
    (i j : Fin N) (T : ℝ≥0) :
    (fun ω => matrixEntryCoordinate (S.block q) r i j T ω -
      matrixEntryCoordinate (S.block q) r i j 0 ω -
      ∫ v in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (S.drift q) r i j v.toNNReal ω) =ᵐ[P]
    coordinateItoSum D.brownian D.filtration D.adapted D.independent (S.noise q)
      (S.noise_adapted q) (S.noise_continuous q) r i j T := by
  cases r
  · exact S.equation q (i,j,false) T
  · exact S.equation q (i,j,true) T

end MatrixMultiplicativeSolution

set_option backward.isDefEq.respectTransparency false in
/-- Picard construction of the actual joint process on the given Brownian
basis, with the normalization kept in the SDE coefficients. -/
theorem exists_matrixMultiplicativeSolution
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P) (scale ν : ℝ) :
    Nonempty (MatrixMultiplicativeSolution D scale ν) := by
  let n := Fintype.card (Bool × MatrixDriver N)
  let b (z : Fin n → ℝ) (i : Fin n) :=
    jointDriftCoordinates ν (unflatten z) (stateEquiv.symm i).1 (stateEquiv.symm i).2
  let σ (z : Fin n → ℝ) (i : Fin n) (u : MatrixDriverIndex N) :=
    matrixMultiplicativeNoise scale (matrixDriver N u) (unflatten z)
      (stateEquiv.symm i).1 (stateEquiv.symm i).2
  have hbL (i : Fin n) : LipschitzWith ‖ν‖₊ (fun z => b z i) := by
    simpa only [b, mul_one, Function.comp_def] using
      (lipschitzWith_jointDriftCoordinate ν (stateEquiv.symm i).1 (stateEquiv.symm i).2).comp
        lipschitzWith_unflatten
  have hσL (i : Fin n) (u : MatrixDriverIndex N) :
      LipschitzWith (noiseLipschitz scale) (fun z => σ z i u) := by
    simpa only [σ, mul_one, Function.comp_def] using
      (lipschitzWith_matrixMultiplicativeNoise scale (matrixDriver N u) (stateEquiv.symm i).2
        (stateEquiv.symm i).1).comp lipschitzWith_unflatten
  have hb (z : Fin n → ℝ) (i : Fin n) : ‖b z i‖ ≤ (‖ν‖₊ : ℝ) * (1 + ‖z‖) := by
    have h := (hbL i).dist_le_mul z 0
    have hz : b 0 i = 0 := by simp [b, unflatten, jointDriftCoordinates, driftCoordinates]
    rw [Real.dist_eq, hz, sub_zero, dist_zero_right] at h
    exact h.trans (by gcongr; linarith)
  have hσ (z : Fin n → ℝ) (i : Fin n) (u : MatrixDriverIndex N) :
      ‖σ z i u‖ ≤ ((noiseLipschitz scale) : ℝ) * (1 + ‖z‖) := by
    have h := (hσL i u).dist_le_mul z 0
    have hz : σ 0 i u = 0 := by
      rcases hbi : (stateEquiv.symm i).1 with (_ | _)
      all_goals simp [σ, hbi, matrixMultiplicativeNoise, unflatten, jointDiffusionCoordinates,
        diffusionCoordinates, inverseDiffusionCoordinates, transposeCoordinates]
    rw [Real.dist_eq, hz, sub_zero, dist_zero_right] at h
    exact h.trans (by gcongr; linarith)
  let ξ : Ω → Fin n → ℝ := fun _ i =>
    coordinatesOfMatrix (1 : ComplexMatrix N) (stateEquiv.symm i).2
  obtain ⟨Y, hYa, hYc, _, _, hY0, _, _, hYI⟩ :=
    MatrixBougerol.GeneralL2PicardSDE.exists_general_sde n (Fintype.card (MatrixDriver N))
      D.B D.brownian D.filtration D.adapted D.independent b σ ‖ν‖₊ (noiseLipschitz scale)
      ‖ν‖₊ (noiseLipschitz scale) hbL hσL hb hσ ξ stronglyMeasurable_const (memLp_const _)
  let Z := fun t ω => unflatten (Y t ω)
  have hZa : StronglyAdapted D.filtration Z := fun t =>
    lipschitzWith_unflatten.continuous.comp_stronglyMeasurable (hYa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    hYc.mono fun _ hc => lipschitzWith_unflatten.continuous.comp hc
  refine ⟨⟨Z, hZa, hZc, ?_, ?_⟩⟩
  · filter_upwards [hY0] with ω hω
    intro q
    have hz : Z 0 ω q = coordinatesOfMatrix (1 : ComplexMatrix N) := by
      funext c
      change Y 0 ω (stateEquiv (q,c)) = _
      rw [hω]
      simp [ξ]
    rw [hz, matrixOfCoordinates_coordinatesOfMatrix]
  · intro q c T
    filter_upwards [hYI] with ω hω
    simpa only [b, σ, Z, unflatten, Equiv.symm_apply_apply] using hω T (stateEquiv (q,c))


namespace MatrixMultiplicativeSolution

variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {scale ν : ℝ}

private theorem opposite_noise_quadratic_sum (scale : ℝ) (M K : ComplexMatrix N) :
    (∑ u : MatrixDriverIndex N,
      (scale • (M * matrixDirection (matrixDriver N u))) *
        ((-scale) • (matrixDirection (matrixDriver N u) * K))) = 0 := by
  calc
    _ = ∑ u : MatrixDriver N, (scale • (M * matrixDirection u)) *
        ((-scale) • (matrixDirection u * K)) :=
      (matrixDriver N).sum_comp (fun u : MatrixDriver N =>
        (scale • (M * matrixDirection u)) * ((-scale) • (matrixDirection u * K)))
    _ = 0 := by
      exact_mod_cast MatrixBougerol.InverseAlgebra.inverse_quadratic_product M K (scale : ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- The actual Itô product of the forward and inverse candidates is
identically I, simultaneously for all times almost surely. -/
theorem forward_mul_inverse (S : MatrixMultiplicativeSolution D scale ν) :
    ∀ᵐ ω ∂P, ∀ t, S.forward t ω * S.inverse t ω = 1 := by
  let coords q (r : Bool) (i j : Fin N) t ω := S.Z t ω q (i, j, r)
  let drift q (r : Bool) (i j : Fin N) t ω := jointDriftCoordinates ν (S.Z t ω) q (i, j, r)
  let noise q (r : Bool) (i j : Fin N) u t ω :=
    matrixMultiplicativeNoise scale (matrixDriver N u) (S.Z t ω) q (i, j, r)
  have hca q r i j : StronglyAdapted D.filtration (coords q r i j) := fun t =>
    (continuous_apply (i,j,r)).comp_stronglyMeasurable ((continuous_apply q).comp_stronglyMeasurable (S.adapted t))
  have hcc q r i j : ∀ᵐ ω ∂P, Continuous (fun t => coords q r i j t ω) :=
    S.continuous.mono fun _ hc => (continuous_apply (i,j,r)).comp ((continuous_apply q).comp hc)
  have hna q r i j u : StronglyAdapted D.filtration (noise q r i j u) := fun t =>
    (continuous_matrixMultiplicativeNoise scale (matrixDriver N u) (i,j,r) q).comp_stronglyMeasurable (S.adapted t)
  have hnc q r i j u : ∀ᵐ ω ∂P, Continuous (fun t => noise q r i j u t ω) :=
    S.continuous.mono fun _ hc =>
      (continuous_matrixMultiplicativeNoise scale (matrixDriver N u) (i,j,r) q).comp hc
  have hdi q r i j : ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun v : ℝ => drift q r i j v.toNNReal ω) volume s t :=
    S.continuous.mono fun _ hc s t =>
      (((lipschitzWith_jointDriftCoordinate ν q (i,j,r)).continuous.comp hc).comp
        continuous_real_toNNReal).intervalIntegrable s t
  have hprod := continuous_matrix_product_ito D.B D.brownian D.filtration D.adapted
    D.independent D.cross D.joint (coords true) (drift true) (coords false) (drift false)
    (hca true) (hca false) (hcc true) (hcc false) (hdi true) (hdi false)
    (noise true) (noise false) (hna true) (hna false) (hnc true) (hnc false)
    (fun r i j => S.equation true (i,j,r)) (fun r i j => S.equation false (i,j,r))
  let L u r i j := matrixEntryCoordinate (fun t ω => asComplexMatrix (coords true) t ω *
    asComplexMatrix (fun q k l => noise false q k l u) t ω) r i j
  let R u r i j := matrixEntryCoordinate (fun t ω =>
    asComplexMatrix (fun q k l => noise true q k l u) t ω *
      asComplexMatrix (coords false) t ω) r i j
  have hLa u r i j := matrixProductCoordinate_adapted D.filtration (coords true)
    (fun q k l => noise false q k l u) (hca true) (fun q k l => hna false q k l u) r i j
  have hRa u r i j := matrixProductCoordinate_adapted D.filtration
    (fun q k l => noise true q k l u) (coords false) (fun q k l => hna true q k l u) (hca false) r i j
  have hLc u r i j := matrixProductCoordinate_continuous (coords true)
    (fun q k l => noise false q k l u) (hcc true) (fun q k l => hnc false q k l u) r i j
  have hRc u r i j := matrixProductCoordinate_continuous
    (fun q k l => noise true q k l u) (coords false) (fun q k l => hnc true q k l u) (hcc false) r i j
  have hzero (u : MatrixDriverIndex N) (r : Bool) (i j : Fin N) :=
    continuousLocalIto_add_eq_zero (D.brownian u) D.filtration (D.adapted u) (D.independent u)
      (L u r i j) (R u r i j) (hLa u r i j) (hRa u r i j) (hLc u r i j) (hRc u r i j) (by
        intro t ω
        have hz : S.forward t ω * matrixOfCoordinates
            (matrixMultiplicativeNoise scale (matrixDriver N u) (S.Z t ω) false) +
            matrixOfCoordinates (matrixMultiplicativeNoise scale (matrixDriver N u) (S.Z t ω) true) *
              S.inverse t ω = 0 := by
          rw [matrixOfCoordinates_multiplicativeNoise_inverse,
            matrixOfCoordinates_multiplicativeNoise_forward]
          simp [Matrix.mul_assoc]
        change asComplexMatrix (coords true) t ω *
          asComplexMatrix (fun q k l => noise false q k l u) t ω +
          asComplexMatrix (fun q k l => noise true q k l u) t ω *
            asComplexMatrix (coords false) t ω = 0 at hz
        have hk := congrArg (fun A : ComplexMatrix N => A i j) hz
        cases r
        · simpa only [L, R, matrixEntryCoordinate, complexCoordinate, Bool.false_eq_true,
            ↓reduceIte, Matrix.add_apply, Matrix.zero_apply, Complex.add_re, Complex.zero_re] using
              congrArg Complex.re hk
        · simpa only [L, R, matrixEntryCoordinate, complexCoordinate, ↓reduceIte, Matrix.add_apply,
            Matrix.zero_apply, Complex.add_im, Complex.zero_im] using congrArg Complex.im hk)
  have hdrift (t : ℝ≥0) (ω : Ω) :
      asComplexMatrix (coords true) t ω * asComplexMatrix (drift false) t ω +
        asComplexMatrix (drift true) t ω * asComplexMatrix (coords false) t ω +
        ∑ u, asComplexMatrix (fun q k l => noise true q k l u) t ω *
          asComplexMatrix (fun q k l => noise false q k l u) t ω = 0 := by
    change S.forward t ω * matrixOfCoordinates (jointDriftCoordinates ν (S.Z t ω) false) +
      matrixOfCoordinates (jointDriftCoordinates ν (S.Z t ω) true) * S.inverse t ω +
      ∑ u : MatrixDriverIndex N,
        matrixOfCoordinates (matrixMultiplicativeNoise scale (matrixDriver N u) (S.Z t ω) true) *
          matrixOfCoordinates (matrixMultiplicativeNoise scale (matrixDriver N u) (S.Z t ω) false) = 0
    simp only [matrixOfCoordinates_jointDrift, Bool.false_eq_true, ↓reduceIte,
      matrixOfCoordinates_multiplicativeNoise_forward, matrixOfCoordinates_multiplicativeNoise_inverse,
      opposite_noise_quadratic_sum, add_zero]
    simp
  have hcancel := ae_all_iff.mpr fun u => ae_all_iff.mpr fun r =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hzero u r i)
  filter_upwards [hprod, hcancel, S.initial] with ω hω hc h0
  intro t
  ext i j
  apply Complex.ext
  all_goals
    have hsum (r : Bool) : (∑ u, continuousLocalIto (D.brownian u) D.filtration (D.adapted u)
        (D.independent u) (L u r i j) (hLa u r i j) (hLc u r i j) t ω) +
        ∑ u, continuousLocalIto (D.brownian u) D.filtration (D.adapted u)
          (D.independent u) (R u r i j) (hRa u r i j) (hRc u r i j) t ω = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun u _ => hc u r i j t
    have hstart : S.forward 0 ω * S.inverse 0 ω = 1 := by
      change matrixOfCoordinates (S.Z 0 ω true) * matrixOfCoordinates (S.Z 0 ω false) = 1
      rw [h0 true, h0 false, Matrix.one_mul]
    have hre (r : Bool) := hω t r i j
  · have hh := hre false
    have hz := hsum false
    simp only [hdrift, matrixEntryCoordinate, complexCoordinate, Matrix.zero_apply,
      Complex.zero_re, Bool.false_eq_true, ↓reduceIte, integral_zero, zero_add] at hh
    change ((S.forward t ω * S.inverse t ω) i j).re -
      ((S.forward 0 ω * S.inverse 0 ω) i j).re = _ at hh
    simp only [L, R, matrixEntryCoordinate] at hz
    rw [hstart] at hh
    linarith
  · have hh := hre true
    have hz := hsum true
    simp only [hdrift, matrixEntryCoordinate, complexCoordinate, Matrix.zero_apply,
      Complex.zero_im, ↓reduceIte, integral_zero, zero_add] at hh
    change ((S.forward t ω * S.inverse t ω) i j).im -
      ((S.forward 0 ω * S.inverse 0 ω) i j).im = _ at hh
    simp only [L, R, matrixEntryCoordinate] at hz
    rw [hstart] at hh
    linarith

/-- On one event for all times, the forward matrix is a unit and the
constructed inverse is its actual matrix inverse. -/
theorem inverse_eq_inv (S : MatrixMultiplicativeSolution D scale ν) :
    ∀ᵐ ω ∂P, ∀ t, IsUnit (S.forward t ω) ∧ S.inverse t ω = (S.forward t ω)⁻¹ := by
  filter_upwards [S.forward_mul_inverse] with ω hω
  intro t
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse (hω t)),
    (Matrix.inv_eq_right_inv (hω t)).symm⟩

end MatrixMultiplicativeSolution

/-- The normalization of (86), with forward drift `ν` and noise coefficient `1/2`. -/
abbrev MatrixMultiplicativeHalfSolution
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P) (ν : ℝ) :=
  MatrixMultiplicativeSolution D (1 / 2) ν

theorem exists_matrixMultiplicativeHalfSolution
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P) (ν : ℝ) :
    Nonempty (MatrixMultiplicativeHalfSolution D ν) :=
  exists_matrixMultiplicativeSolution D (1 / 2) ν

end ISDE.Finite
