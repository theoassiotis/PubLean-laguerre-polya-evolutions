module

public import OrbitalBeta.Foundations.DixonAndersonDensity
public import OrbitalBeta.Foundations.FiniteOrbitalLaplaceContinuity
public import LaguerreGeneral.Internal.PolynomialImage

/-! The actual finite-positive Dixon--Anderson link preserves EVERY real
symmetric polynomial without raising total degree. The pinned native signed
strict-chamber theorem is transported through the actual normalized measure
bridge and extended to weak rows using genuine common compact supports. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set MvPolynomial
open scoped Topology
namespace OrbitalBeta.Foundations
open Draft MatrixBougerol LaguerreGeneral

/-- Native symmetric polynomial evaluation is invariant under the exact
coordinate reversal used in the actual measure adapter. -/
theorem eval_reverseCoordinates_of_isSymmetric {N : ℕ}
    (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric) (x : Fin N → ℝ) :
    eval (reverseCoordinates x) p = eval x p := by
  have h := eval_rename Fin.revPerm x p
  rw [hp Fin.revPerm] at h
  change eval (fun i => x i.rev) p = eval x p
  simpa only [Function.comp_def, Fin.revPerm_apply] using h.symm

/-- The actual strict-row integral equals the pinned normalized native link.
Symmetry removes the LOWER coordinate reversal by proof, not convention. -/
theorem integral_symmetricPolynomial_weightedRootKernel_strict_eq_native
    (t : PositiveTheta) (N : ℕ) (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric)
    (b : Row (N+1)) (hb : StrictAnti b.val) :
    (∫ a : Row N, eval a.val p ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) =
      dixonAndersonLinkExpr N t.val (fun y => eval y p) (reverseCoordinates b.val) := by
  calc
    _ = ∫ y : Fin N → ℝ, eval y p ∂Measure.map
        (Subtype.val : Row N → Fin N → ℝ)
        (weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) :=
      (integral_map (φ := (Subtype.val : Row N → Fin N → ℝ))
        measurable_subtype_coe.aemeasurable p.continuous_eval.aestronglyMeasurable).symm
    _ = ∫ y : Fin N → ℝ, eval y p ∂Measure.map (@reverseCoordinates N)
        (dixonAndersonMeasureExpr N t.val (reverseCoordinates b.val)) := by
      rw [weightedRootKernel_map_coordinates_strict N (OrbitalBeta.weightedRootExistence N) t b hb]
    _ = ∫ y : Fin N → ℝ, eval (reverseCoordinates y) p
        ∂dixonAndersonMeasureExpr N t.val (reverseCoordinates b.val) :=
      integral_map (φ := @reverseCoordinates N)
        (measurePreserving_reverseCoordinates N).measurable.aemeasurable
        p.continuous_eval.aestronglyMeasurable
    _ = _ := by
      unfold dixonAndersonLinkExpr
      exact integral_congr_ae (ae_of_all _ (fun y => eval_reverseCoordinates_of_isSymmetric p hp y))

/-- Receiving-project adoption of the pinned positive-shape theorem, with all
native inputs supplied and both coordinate reversals removed by symmetry. -/
theorem symmetricPolynomial_image_weightedRootKernel_strict
    (t : PositiveTheta) (N : ℕ) (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric) :
    ∃ q : MvPolynomial (Fin (N+1)) ℝ,
      q.IsSymmetric ∧ q.totalDegree ≤ p.totalDegree ∧
        ∀ b : Row (N+1), StrictAnti b.val →
          (∫ a : Row N, eval a.val p
            ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) = eval b.val q := by
  obtain ⟨q,hq,hdeg,himage⟩ :=
    LaguerreGeneral.Internal.dixonAnderson_symmetricPolynomial_image_of_pos N t.val t.property p hp
  refine ⟨q,hq,hdeg,fun b hb => ?_⟩
  rw [integral_symmetricPolynomial_weightedRootKernel_strict_eq_native t N p hp b hb,
    himage (reverseCoordinates b.val) (hb.comp Fin.rev_strictAnti),
    eval_reverseCoordinates_of_isSymmetric q hq]

/-- Actual neighboring upper rows give a common compact lower-row support,
including the constructed empty lower row N=0. -/
theorem exists_eventual_compact_support_actualWeightedRootKernel
    (θ : Theta) (N : ℕ) (b₀ : Row (N+1)) :
    ∃ C : Set (Row N), IsCompact C ∧
      ∀ᶠ b in 𝓝 b₀, ∀ᵐ a ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) θ b, a ∈ C := by
  let l := b₀.val (Fin.last N)-1
  let u := b₀.val 0+1
  refine ⟨rowIntervalBox N l u,isCompact_rowIntervalBox N l u,?_⟩
  have hl : ∀ᶠ b : Row (N+1) in 𝓝 b₀, l < b.val (Fin.last N) :=
    (((continuous_apply (Fin.last N)).comp continuous_subtype_val).continuousAt).eventually
      (lt_mem_nhds (by change b₀.val (Fin.last N)-1 < b₀.val (Fin.last N); linarith))
  have hu : ∀ᶠ b : Row (N+1) in 𝓝 b₀, b.val 0 < u :=
    (((continuous_apply 0).comp continuous_subtype_val).continuousAt).eventually
      (gt_mem_nhds (by change b₀.val 0 < b₀.val 0+1; linarith))
  filter_upwards [hl,hu] with b hbl hbu
  filter_upwards [weightedRootKernel_ae_interlaces N (OrbitalBeta.weightedRootExistence N) θ b] with a ha
  constructor <;> intro i
  · exact hbl.le.trans ((b.property (Fin.le_last i.succ)).trans (ha i).1)
  · exact (ha i).2.trans ((b.property (Fin.zero_le i.castSucc)).trans hbu.le)

/-- Actual link integration of any continuous complex function is continuous
in the upper row; common compact support supplies legitimate weak tests. -/
theorem continuous_integral_actualWeightedRootKernel_complex
    (θ : Theta) (N : ℕ) (f : Row N → ℂ) (hf : Continuous f) :
    Continuous (fun b : Row (N+1) =>
      ∫ a, f a ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) θ b) := by
  apply continuous_iff_continuousAt.mpr
  intro b₀
  obtain ⟨C,hC,hS⟩ := exists_eventual_compact_support_actualWeightedRootKernel θ N b₀
  simpa only [Measure.coe_toProbabilityMeasure] using
    continuousAt_integral_of_eventual_compact_support
      (fun b : Row (N+1) =>
        (weightedRootKernel N (OrbitalBeta.weightedRootExistence N) θ b).toProbabilityMeasure)
      (continuous_weightedRootKernel_probabilityMeasure N (OrbitalBeta.weightedRootExistence N) θ).continuousAt
      f hf hC hS

/-- Genuine unbounded polynomial integral continuity, not inferred from weak
convergence without an envelope. -/
theorem continuous_integral_polynomial_actualWeightedRootKernel
    (θ : Theta) (N : ℕ) (p : MvPolynomial (Fin N) ℝ) :
    Continuous (fun b : Row (N+1) =>
      ∫ a : Row N, eval a.val p ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) θ b) := by
  have hc := continuous_integral_actualWeightedRootKernel_complex θ N
    (fun a : Row N => (eval a.val p : ℂ))
    (Complex.continuous_ofReal.comp (p.continuous_eval.comp continuous_subtype_val))
  have hr := Complex.continuous_re.comp hc
  simpa only [integral_complex_ofReal, Function.comp_def, Complex.ofReal_re] using hr

/-- Every actual polynomial moment is integrable on every weak interlacing
fiber, including signed rows, ties and N=0. -/
theorem integrable_polynomial_actualWeightedRootKernel
    (θ : Theta) (N : ℕ) (p : MvPolynomial (Fin N) ℝ) (b : Row (N+1)) :
    Integrable (fun a : Row N => eval a.val p)
      (weightedRootKernel N (OrbitalBeta.weightedRootExistence N) θ b) := by
  obtain ⟨C,hC,hS⟩ := exists_eventual_compact_support_actualWeightedRootKernel θ N b
  have hi := (p.continuous_eval.comp continuous_subtype_val).continuousOn.integrableOn_compact hC
    (μ := weightedRootKernel N (OrbitalBeta.weightedRootExistence N) θ b)
  change Integrable (fun a : Row N => eval a.val p)
    ((weightedRootKernel N (OrbitalBeta.weightedRootExistence N) θ b).restrict C) at hi
  rwa [Measure.restrict_eq_self_of_ae_mem hS.self_of_nhds] at hi

/-- ALL real symmetric polynomials have a symmetric polynomial image of no
larger total degree under the actual finite-positive link, for ALL weak upper
rows. The lower empty-row case is included by the same construction. -/
theorem symmetricPolynomial_image_actualWeightedRootKernel
    (t : PositiveTheta) (N : ℕ) (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric) :
    ∃ q : MvPolynomial (Fin (N+1)) ℝ,
      q.IsSymmetric ∧ q.totalDegree ≤ p.totalDegree ∧
        ∀ b : Row (N+1), (∫ a : Row N, eval a.val p
          ∂weightedRootKernel N (OrbitalBeta.weightedRootExistence N) (.finite t) b) = eval b.val q := by
  obtain ⟨q,hq,hdeg,hstrict⟩ := symmetricPolynomial_image_weightedRootKernel_strict t N p hp
  refine ⟨q,hq,hdeg,fun b => ?_⟩
  have hlim := tendsto_strictApproxRow b
  have hL := (continuous_integral_polynomial_actualWeightedRootKernel (.finite t) N p).tendsto b
  have hR := (q.continuous_eval.comp continuous_subtype_val).tendsto b
  apply tendsto_nhds_unique (hL.comp hlim)
  exact (hR.comp hlim).congr' (Eventually.of_forall (fun m =>
    (hstrict (strictApproxRow b m) (strictAnti_strictApproxRow b m)).symm))

/-- Source-facing actual Dixon--Anderson polynomial image, for every positive
finite theta, every real symmetric polynomial and every signed weak upper row. -/
theorem symmetricPolynomial_image_dixonAnderson
    (t : PositiveTheta) (n : ℕ) (p : MvPolynomial (Fin (n+1)) ℝ) (hp : p.IsSymmetric) :
    ∃ q : MvPolynomial (Fin (n+2)) ℝ,
      q.IsSymmetric ∧ q.totalDegree ≤ p.totalDegree ∧
        ∀ b : Row (n+2), (∫ a : Row (n+1), eval a.val p
          ∂OrbitalBeta.dixonAnderson (.finite t) n b) = eval b.val q :=
  symmetricPolynomial_image_actualWeightedRootKernel t (n+1) p hp

theorem integrable_polynomial_dixonAnderson (θ : Theta) (n : ℕ)
    (p : MvPolynomial (Fin (n+1)) ℝ) (b : Row (n+2)) :
    Integrable (fun a : Row (n+1) => eval a.val p) (OrbitalBeta.dixonAnderson θ n b) :=
  integrable_polynomial_actualWeightedRootKernel θ (n+1) p b

theorem continuous_integral_polynomial_dixonAnderson (θ : Theta) (n : ℕ)
    (p : MvPolynomial (Fin (n+1)) ℝ) :
    Continuous (fun b : Row (n+2) => ∫ a : Row (n+1), eval a.val p
      ∂OrbitalBeta.dixonAnderson θ n b) :=
  continuous_integral_polynomial_actualWeightedRootKernel θ (n+1) p

end OrbitalBeta.Foundations
