module

public import GLNSpde.Draft.MatrixModel
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Data.Set.Card




@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- (2), with the excess mass `d = γ - ∑' j, x j`.
The ambient space of entire functions inherits the compact-open topology from `C(ℂ, ℂ)`. -/
abbrev EPlus := LPPlus

/-- (3), with the two monotone sequences of magnitudes and
`q = δ - ∑' j, ((α⁺ j)^2 + (α⁻ j)^2)`.
The product over the two sequences is independent of the interleaving in (11). -/
abbrev E := LP (1 / 2)

/-- The allowed values of κ in (5). -/
inductive PositiveBranch
  | gl
  | riderValko

def PositiveBranch.kappa : PositiveBranch → ℂ
  | .gl => 0
  | .riderValko => 1

/-- (4), including the removable diagonal. -/
noncomputable def Q (g : Entire) (z w : ℂ) : ℂ :=
  covariationDensity (g : ℂ → ℂ) z w

noncomputable def QHP (g : Entire) (z w : ℂ) : ℂ := 2 * Q g z w

/-- (5). The Rider–Valkó parametrisation is θ = −ν. -/
noncomputable def positiveDrift (θ : ℝ) (branch : PositiveBranch) (g : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  glDrift θ g z - branch.kappa / 2 * z * g z

/-- (6), with s = a + ib. -/
noncomputable def signedDrift (a b : ℝ) : Drift :=
  hpDrift ⟨a, b⟩

/-- Right continuity and inclusion of all subsets of ambient null sets at time zero. -/
def UsualConditions {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) : Prop :=
  F.rightCont ≤ F ∧
    ∀ (A N : Set Ω), A ⊆ N → MeasurableSet N → P N = 0 → MeasurableSet[F 0] A

/-- The evaluation residual of (7). -/
noncomputable def residual {Ω S : Type*} [TopologicalSpace S]
    (value : S → Entire) (L : Drift) (X : Ω → C(Time, S)) (z : ℂ)
    (t : Time) (ω : Ω) : ℂ :=
  (value (X ω t)).1 z - (value (X ω 0)).1 z -
    timeIntegral (fun r => L (value (X ω r)).1 z) t

/-- Definition 1.1 and Section 2.1 on the given original filtration.
(8) is expressed by subtracting the proposed covariation from the complex product
and requiring a complex local martingale. This uses the complex-bilinear bracket. -/
def WeakSolution {Ω S : Type} [m : MeasurableSpace Ω] [TopologicalSpace S]
    (value : S → Entire) (L : Drift) (K : Entire → ℂ → ℂ → ℂ)
    (P : ProbabilityMeasure Ω) (F : Filtration Time m) (X : Ω → C(Time, S)) : Prop :=
  UsualConditions (P : Measure Ω) F ∧ Measurable X ∧
    (∀ t, @Measurable Ω S (F t) (borel S) (fun ω => X ω t)) ∧
    (∀ z, (∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => residual value L X z t ω)) ∧
      isComplexLocalMartingale (P : Measure Ω) F (residual value L X z)) ∧
    (∀ z w, isComplexLocalMartingale (P : Measure Ω) F
      (fun t ω => residual value L X z t ω * residual value L X w t ω -
        timeIntegral (fun r => K (value (X ω r)) z w) t))

/-- The solution laws, allowing arbitrary weak realisations with a common filtration
for the evaluations of each realisation. -/
def AdmitsLaw {S : Type} [TopologicalSpace S] (value : S → Entire)
    (L : Drift) (K : Entire → ℂ → ℂ → ℂ) (g : S) (μ : PathLaw S) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∃ (P : ProbabilityMeasure Ω) (F : Filtration Time m) (X : Ω → C(Time, S)),
      WeakSolution value L K P F X ∧
        (∀ᵐ ω ∂(P : Measure Ω), X ω 0 = g) ∧
        (P : Measure Ω).map X = (μ : Measure (C(Time, S)))

/-- Theorem 1.2, positive part, including both κ = 0 and κ = 1. -/
def theorem1_2_positive : Prop :=
  ∀ (θ : ℝ) (branch : PositiveBranch) (g : EPlus),
    ∃! μ : PathLaw EPlus, AdmitsLaw Subtype.val (positiveDrift θ branch) Q g μ

/-- Theorem 1.2, full signed class and all real a and b. -/
def theorem1_2_signed : Prop :=
  ∀ (a b : ℝ) (g : E),
    ∃! μ : PathLaw E, AdmitsLaw Subtype.val (signedDrift a b) QHP g μ

def theorem1_2 : Prop := theorem1_2_positive ∧ theorem1_2_signed

abbrev PositiveTime := Set.Ioi (0 : Time)
abbrev LinePath := C(PositiveTime, ℕ → ℝ)
abbrev FiniteLinePath (n : ℕ) := Path (Fin n → ℝ)

/-- (9) using the squared singular value at unscaled time t/4. -/
noncomputable def ahnScale (n : ℕ) (t : Time) (squaredSingularValue : ℝ) : ℝ :=
  Real.log squaredSingularValue - (n : ℝ) * (t : ℝ) / 2 - Real.log (n : ℝ)

/-- Definition 1.3, expressed as the graph law of the matrix SDE and its rescaled
ordered log squared singular values. The matrix starts from the identity. -/
def IsAhnFiniteLaw (n : ℕ) (μ : PathLaw (Fin (n + 1) → ℝ)) : Prop :=
  ∃ matrixLaw : PathLaw (ComplexMatrix (n + 1)),
    startsAt matrixLaw 1 ∧ solvesGLMatrix 0 matrixLaw ∧
      graphLaw
        (fun (Y : Path (ComplexMatrix (n + 1))) (p : FiniteLinePath (n + 1)) =>
          ∀ t : Time, ∃ x : WPlus (n + 1),
            squaredSingularValues (Y (t / 4)) x ∧ (∀ i, 0 < x.1 i) ∧
            ∀ i, p t i = ahnScale (n + 1) t (x.1 i))
        matrixLaw μ

/-- First k lines on the compact time window [ε, T], at finite rank at least k. -/
def restrictFinite (ε T : Time) {k n : ℕ} (hkn : k ≤ n) :
    FiniteLinePath n → C(Set.Icc ε T, Fin k → ℝ) :=
  fun p => ⟨fun t i => p t.1 (Fin.castLE hkn i),
    continuous_pi (fun i => (continuous_apply (Fin.castLE hkn i)).comp
      (p.continuous.comp continuous_subtype_val))⟩

/-- The matching window map on paths of the infinite ensemble. -/
def restrictInfinite {k : ℕ} {ε T : Time} (hε : 0 < ε) :
    LinePath → C(Set.Icc ε T, Fin k → ℝ) :=
  fun p => ⟨fun t i => p ⟨t.1, hε.trans_le t.2.1⟩ (i : ℕ),
    continuous_pi (fun i => (continuous_apply (i : ℕ)).comp
      (p.continuous.comp (continuous_subtype_val.subtype_mk _)))⟩

/-- The law in Definition 1.3, specified by the stated weak convergence of each
finite prefix in continuous path space on [ε, T]. -/
def IsAhnEnsembleLaw (ξ : ProbabilityMeasure LinePath) : Prop :=
  ∃ μ : (n : ℕ) → PathLaw (Fin (n + 1) → ℝ),
    (∀ n, IsAhnFiniteLaw n (μ n)) ∧
      ∀ (k : ℕ) (ε T : Time) (hε : 0 < ε), ε < T →
        Tendsto (fun n : ℕ => (μ (k + n)).map
          (restrictFinite ε T (k := k + 1) (by omega))) atTop
          (𝓝 (ξ.map (restrictInfinite (k := k + 1) hε)))

/-- The existence part of Ahn's cited path-space result, with (9)'s normalisation. -/
def ahnEnsembleExists : Prop :=
  ∃ ξ : ProbabilityMeasure LinePath, IsAhnEnsembleLaw ξ

/-- Corollary 1.4's deterministic initial function, stated pointwise. -/
def IsExpNeg (g : EPlus) : Prop := ∀ z : ℂ, g.1.1 z = Complex.exp (-z)

/-- An infinite increasing list of positive zeros counted with analytic multiplicity. -/
def OrderedPositiveZeros (g : EPlus) (r : ℕ → ℝ) : Prop :=
  Monotone r ∧ (∀ i, 0 < r i) ∧
    ∀ x : ℝ, 0 < x →
      {i : ℕ | r i = x}.encard = analyticOrderAt (g.1 : ℂ → ℂ) (x : ℂ)

/-- Corollary 1.4 and (10), with the law of ξ specified by Definition 1.3.
The almost-sure assertion is simultaneous in all indices and all positive times. -/
def corollary1_4 : Prop :=
  ∀ (ξ : ProbabilityMeasure LinePath), IsAhnEnsembleLaw ξ →
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (P : ProbabilityMeasure Ω) (F : Filtration Time m) (X : Ω → Path EPlus),
      WeakSolution Subtype.val (positiveDrift 0 .gl) Q P F X →
      (∀ᵐ ω ∂(P : Measure Ω), IsExpNeg (X ω 0)) →
        ∃ roots : Ω → LinePath, ∃ logs : Ω → LinePath,
          Measurable roots ∧ Measurable logs ∧
          (∀ᵐ ω ∂(P : Measure Ω), ∀ t : PositiveTime,
            OrderedPositiveZeros (X ω t.1) (roots ω t) ∧
              ∀ i, logs ω t i = -Real.log (roots ω t i)) ∧
          (P : Measure Ω).map logs = (ξ : Measure LinePath)

end LaguerrePolyaEvolutions
