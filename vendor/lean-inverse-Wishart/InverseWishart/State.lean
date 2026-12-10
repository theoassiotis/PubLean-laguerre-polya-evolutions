module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.Algebra.Star.Unitary

/-! State spaces and laws in Sections 1.2–1.4 and 3 of arXiv:1901.03117v3. -/

@[expose] public section

open scoped BigOperators Classical ENNReal ProbabilityTheory Topology
open Filter MeasureTheory ProbabilityTheory

namespace InverseWishart

abbrev Hermitian (N : ℕ) := {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian}
abbrev InfiniteHermitian := {A : Matrix ℕ ℕ ℂ // A.IsHermitian}
abbrev UnitaryMatrix (N : ℕ) := unitary (Matrix (Fin N) (Fin N) ℂ)

def corner (N : ℕ) (A : InfiniteHermitian) : Hermitian N :=
  ⟨A.val.submatrix Fin.val Fin.val, A.property.submatrix Fin.val⟩

theorem continuous_corner (N : ℕ) : Continuous (corner N) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply j.val).comp ((continuous_apply i.val).comp continuous_subtype_val)

def restrictCorner {K N : ℕ} (h : K ≤ N) (A : Hermitian N) : Hermitian K :=
  ⟨A.val.submatrix (Fin.castLE h) (Fin.castLE h), A.property.submatrix (Fin.castLE h)⟩

/-- Eigenvalues in decreasing order, with multiplicities. -/
noncomputable def eigenvalues {N : ℕ} (A : Hermitian N) (i : Fin N) : ℝ :=
  A.property.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i)

def positiveHermitian (N : ℕ) : Set (Hermitian N) :=
  {A | ∀ i, 0 < eigenvalues A i}

def positiveInfiniteHermitian : Set InfiniteHermitian :=
  {A | ∀ N, corner (N + 1) A ∈ positiveHermitian (N + 1)}

abbrev StrictUpperIndex (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}
abbrev EntryCoordinates (N : ℕ) := (Fin N → ℝ) × (StrictUpperIndex N → ℂ)

/-- The real diagonal and the real and imaginary parts of the strict upper entries. -/
def ofEntryCoordinates {N : ℕ} (c : EntryCoordinates N) : Hermitian N :=
  ⟨Matrix.of (fun i j => if h : i = j then (c.1 i : ℂ)
    else if hij : i < j then c.2 ⟨(i, j), hij⟩
    else star (c.2 ⟨(j, i), by change j < i; omega⟩)), by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases he : i = j
    · subst j; simp
    · by_cases hij : i < j
      · have hji : ¬ j < i := by omega
        simp [he, Ne.symm he, hij, hji]
      · have hji : j < i := by omega
        simp [he, Ne.symm he, hij, hji]⟩

theorem continuous_ofEntryCoordinates (N : ℕ) : Continuous (@ofEntryCoordinates N) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  dsimp only [ofEntryCoordinates, Matrix.of_apply]
  split_ifs <;> fun_prop

/-- Section 1.3. Complex volume uses the real and imaginary coordinates. -/
noncomputable def hermitianLebesgue (N : ℕ) : Measure (Hermitian N) :=
  ((volume : Measure (Fin N → ℝ)).prod
    (volume : Measure (StrictUpperIndex N → ℂ))).map ofEntryCoordinates

noncomputable def normalize {S : Type*} [MeasurableSpace S] (μ : Measure S) : Measure S :=
  (μ Set.univ)⁻¹ • μ

noncomputable def inverseWishartWeight (ν : ℝ) {N : ℕ} (A : Hermitian N) : ℝ :=
  if A ∈ positiveHermitian N then
    Real.rpow (Matrix.det A.val).re (-ν - 2 * (N : ℝ)) *
      Real.exp (-2 * (Matrix.trace (A.val⁻¹)).re)
  else 0

noncomputable def wishartWeight (ν : ℝ) {N : ℕ} (A : Hermitian N) : ℝ :=
  if A ∈ positiveHermitian N then
    Real.rpow (Matrix.det A.val).re ν * Real.exp (-(Matrix.trace A.val).re)
  else 0

/-- Equation (1.3), with the normalizing constant determined by total mass. -/
noncomputable def finiteInverseWishart (ν : ℝ) (N : ℕ) : Measure (Hermitian N) :=
  normalize ((hermitianLebesgue N).withDensity
    (fun A => ENNReal.ofReal (inverseWishartWeight ν A)))

noncomputable def finiteWishart (ν : ℝ) (N : ℕ) : Measure (Hermitian N) :=
  normalize ((hermitianLebesgue N).withDensity
    (fun A => ENNReal.ofReal (wishartWeight ν A)))

/-- The infinite matrix law is specified by its actual corner marginals. -/
def IsInverseWishart (ν : ℝ) (M : ProbabilityMeasure InfiniteHermitian) : Prop :=
  ∀ N : ℕ, (M : Measure InfiniteHermitian).map (corner (N + 1)) =
    finiteInverseWishart ν (N + 1)

/-- Finite matrices for conjugation by the block diagonal direct-limit unitary. -/
def blockMatrix {N : ℕ} (U : UnitaryMatrix N) (K : ℕ) :
    Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < N then
      if hj : j.val < N then (U : Matrix (Fin N) (Fin N) ℂ) ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else 0
    else if i = j then 1 else 0

def conjugatedCorner {N : ℕ} (U : UnitaryMatrix N) (A : InfiniteHermitian) (K : ℕ) :
    Hermitian K :=
  ⟨star (blockMatrix U K) * (corner K A).val * blockMatrix U K, by
    change star (star (blockMatrix U K) * (corner K A).val * blockMatrix U K) = _
    simp only [star_mul, star_star, (corner K A).property.star_eq, mul_assoc]⟩

private theorem cornerEntry_congr (r : (K : ℕ) → Hermitian K) {K L : ℕ} (h : K = L)
    (i j : ℕ) (hi : i < K) (hj : j < K) (hi' : i < L) (hj' : j < L) :
    (r K).val ⟨i, hi⟩ ⟨j, hj⟩ = (r L).val ⟨i, hi'⟩ ⟨j, hj'⟩ := by
  subst L
  rfl

/-- The action X ↦ diag(U,I)† X diag(U,I) on all entries, including cross terms. -/
def conjugate {N : ℕ} (U : UnitaryMatrix N) (A : InfiniteHermitian) : InfiniteHermitian :=
  ⟨Matrix.of (fun i j => (conjugatedCorner U A (max N (max i j + 1))).val
    ⟨i, by omega⟩ ⟨j, by omega⟩), by
    apply Matrix.IsHermitian.ext
    intro i j
    dsimp only [Matrix.of_apply]
    calc
      _ = star ((conjugatedCorner U A (max N (max i j + 1))).val
          ⟨j, by omega⟩ ⟨i, by omega⟩) :=
        congrArg star (cornerEntry_congr (conjugatedCorner U A) (by omega)
          j i (by omega) (by omega) (by omega) (by omega))
      _ = _ := (conjugatedCorner U A (max N (max i j + 1))).property.apply _ _⟩

theorem continuous_conjugate {N : ℕ} (U : UnitaryMatrix N) : Continuous (conjugate U) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  let K := max N (max i j + 1)
  have hcorner : Continuous (fun A : InfiniteHermitian => (corner K A).val) :=
    continuous_subtype_val.comp (continuous_corner K)
  have hblock : Continuous (fun _ : InfiniteHermitian => blockMatrix U K) :=
    continuous_const
  apply ((hblock.star.matrix_mul hcorner).matrix_mul hblock).matrix_elem

def UnitarilyInvariant (μ : Measure InfiniteHermitian) : Prop :=
  ∀ (N : ℕ) (U : UnitaryMatrix N), μ.map (conjugate U) = μ

def Ergodic (μ : Measure InfiniteHermitian) : Prop :=
  ∀ S : Set InfiniteHermitian, MeasurableSet S →
    (∀ (N : ℕ) (U : UnitaryMatrix N), conjugate U ⁻¹' S = S) →
    μ S = 0 ∨ μ S = 1

abbrev ParameterCoordinates := ((ℕ → ℝ) × (ℕ → ℝ)) × (ℝ × ℝ)

/-- Equation (1.2), with the measurable structure inherited from the four coordinates. -/
def Admissible (p : ParameterCoordinates) : Prop :=
  Antitone p.1.1 ∧ Antitone p.1.2 ∧
  (∀ i, 0 ≤ p.1.1 i) ∧ (∀ i, 0 ≤ p.1.2 i) ∧
  Summable (fun i => (p.1.1 i)^2) ∧ Summable (fun i => (p.1.2 i)^2) ∧
  0 ≤ p.2.2 ∧ (∑' i, (p.1.1 i)^2) + (∑' i, (p.1.2 i)^2) ≤ p.2.2

abbrev Omega := {p : ParameterCoordinates // Admissible p}

def alphaPlus (ω : Omega) : ℕ → ℝ := ω.val.1.1
def alphaMinus (ω : Omega) : ℕ → ℝ := ω.val.1.2
def gamma1 (ω : Omega) : ℝ := ω.val.2.1
def delta (ω : Omega) : ℝ := ω.val.2.2

noncomputable def gamma2 (ω : Omega) : ℝ :=
  delta ω - (∑' i, (alphaPlus ω i)^2) - (∑' i, (alphaMinus ω i)^2)

/-- Definition 1.4. Summability is explicit because the real tsum is totalized. -/
def omegaPlusZero : Set Omega :=
  {ω | (∀ i, alphaMinus ω i = 0) ∧ (∀ i, 0 < alphaPlus ω i) ∧ gamma2 ω = 0 ∧
    Summable (alphaPlus ω) ∧ gamma1 ω = ∑' i, alphaPlus ω i}

/-- The finite-rank spectral coordinates in Section 3, using zero-based indices. -/
noncomputable def alphaPlusAt (N : ℕ) (A : InfiniteHermitian) (i : ℕ) : ℝ :=
  if h : i < N then max (eigenvalues (corner N A) ⟨i, h⟩) 0 / (N : ℝ) else 0

noncomputable def alphaMinusAt (N : ℕ) (A : InfiniteHermitian) (i : ℕ) : ℝ :=
  if h : i < N then max (-eigenvalues (corner N A) (Fin.rev ⟨i, h⟩)) 0 / (N : ℝ) else 0

noncomputable def traceAt (N : ℕ) (A : InfiniteHermitian) : ℝ :=
  (∑ i : Fin N, eigenvalues (corner N A) i) / (N : ℝ)

noncomputable def squareTraceAt (N : ℕ) (A : InfiniteHermitian) : ℝ :=
  (∑ i : Fin N, (eigenvalues (corner N A) i)^2) / (N : ℝ)^2

/-- Definition 3.1, expressing all four coordinate limits for a common parameter. -/
def Recovers (A : InfiniteHermitian) (ω : Omega) : Prop :=
  (∀ i, Tendsto (fun N => alphaPlusAt N A i) atTop (𝓝 (alphaPlus ω i))) ∧
  (∀ i, Tendsto (fun N => alphaMinusAt N A i) atTop (𝓝 (alphaMinus ω i))) ∧
  Tendsto (fun N => traceAt N A) atTop (𝓝 (gamma1 ω)) ∧
  Tendsto (fun N => squareTraceAt N A) atTop (𝓝 (delta ω))

/-- The scalar characteristic function in Theorem 1.1. -/
noncomputable def ovCharacteristic (ω : Omega) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (gamma1 ω : ℂ) * (x : ℂ) -
    (((gamma2 ω / 2) * x^2 : ℝ) : ℂ)) *
  (∏' i : ℕ, Complex.exp (-Complex.I * (alphaPlus ω i : ℂ) * (x : ℂ)) /
    (1 - Complex.I * (alphaPlus ω i : ℂ) * (x : ℂ))) *
  (∏' i : ℕ, Complex.exp (Complex.I * (alphaMinus ω i : ℂ) * (x : ℂ)) /
    (1 + Complex.I * (alphaMinus ω i : ℂ) * (x : ℂ)))

/-- The parameterized Olshanski–Vershik ergodic laws of Theorem 1.1. -/
def IsOVFamily (κ : Kernel Omega InfiniteHermitian) : Prop :=
  (∀ ω, IsProbabilityMeasure (κ ω) ∧ UnitarilyInvariant (κ ω) ∧ Ergodic (κ ω)) ∧
  ∀ (ω : Omega) (N : ℕ) (r : Fin N → ℝ),
    (∫ A, Complex.exp (Complex.I *
      (((∑ j : Fin N, r j * (A.val j.val j.val).re) : ℝ) : ℂ)) ∂κ ω) =
      ∏ j : Fin N, ovCharacteristic ω (r j)

/-- The exact disintegration on the infinite matrix space, as in Theorem 3.2. -/
def IsSpectralMixing (κ : Kernel Omega InfiniteHermitian)
    (M : ProbabilityMeasure InfiniteHermitian) (m : ProbabilityMeasure Omega) : Prop :=
  κ ∘ₘ (m : Measure Omega) = (M : Measure InfiniteHermitian)

end InverseWishart
