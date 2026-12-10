module

public import GLNSpde.Draft.Gibbs
public import GLNSpde.Draft.Equilibrium
public import Mathlib.Topology.UniformSpace.UniformConvergence

 

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace GLNSpde.Draft

noncomputable def finiteInteraction {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (x i * x j + c) / (x i - x j)

noncomputable def glFiniteDrift {n : ℕ} (θ : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  θ / 2 * x i + finiteInteraction 0 x i

noncomputable def rvFiniteDrift {n : ℕ} (ν : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  -ν / 2 * x i + 1 / 2 + finiteInteraction 0 x i

noncomputable def hpFiniteDrift {n : ℕ} (s : ℂ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * (-s.re * x i + s.im) + 2 * finiteInteraction 1 x i

noncomputable def hpFiniteDiffusion {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (2 * (x i ^ 2 + 1))

abbrev FiniteFamily (W : ℕ → Type) [∀ n, TopologicalSpace (W n)] :=
  (n : ℕ) → W (n + 1) → PathLaw (W (n + 1))

def specifiesFiniteLaws {W : ℕ → Type} [∀ n, TopologicalSpace (W n)]
    (coord b σ : ∀ {n}, W n → Fin n → ℝ)
    (F : FiniteFamily W) : Prop :=
  ∀ n a μ, (startsAt μ a ∧ solvesSDE μ coord σ b) ↔ μ = F n a

noncomputable def glParticleDrift (θ : ℝ) (v : UpsilonPlus) (i : ℕ) : ℝ :=
  θ / 2 * v.1.1 i + ∑' j, if j = i then 0 else v.1.1 i * v.1.1 j / (v.1.1 i - v.1.1 j)

def graphLaw {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (R : A → B → Prop)
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) : Prop :=
  ∃ f : A → B, Measurable f ∧ (∀ᵐ a ∂(μ : Measure A), R a (f a)) ∧
    (μ : Measure A).map f = (ν : Measure B)

noncomputable def evaluationLaw {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : PathLaw S) (t : Time) : ProbabilityMeasure S :=
  μ.map (fun p => p t)

def glEnhancedPathLimit (finite : FiniteFamily WPlus) (X : PathFamily UpsilonPlus) : Prop :=
  ∀ (v : UpsilonPlus) (a : (n : ℕ) → WPlus (n + 1)),
    Tendsto (fun n => positiveEmbedding (a n).1) atTop (𝓝 v.1) →
    ∃ μ : ℕ → PathLaw UpsilonPlus,
      (∀ n, graphLaw (fun p q => ∀ t, (q t).1 = positiveEmbedding (p t).1) (finite n (a n)) (μ n)) ∧
      Tendsto μ atTop (𝓝 (X v))

def glEntirePathLimit (finite : FiniteFamily WPlus) (X : PathFamily UpsilonPlus)
    (G : UpsilonPlus → PathLaw LPPlus) : Prop :=
  (∀ v, graphLaw (fun p q => ∀ t z, (q t).1.1 z = positiveProduct (p t) z) (X v) (G v)) ∧
  ∀ (v : UpsilonPlus) (a : (n : ℕ) → WPlus (n + 1)),
    Tendsto (fun n => positiveEmbedding (a n).1) atTop (𝓝 v.1) →
    ∃ μ : ℕ → PathLaw LPPlus,
      (∀ n, graphLaw (fun p q => ∀ t z, (q t).1.1 z = reversePolynomial (scaledRow (p t).1) z)
        (finite n (a n)) (μ n)) ∧
      Tendsto μ atTop (𝓝 (G v))

def isConstantOneLaw (μ : ProbabilityMeasure LPPlus) : Prop :=
  ∀ᵐ f ∂(μ : Measure LPPlus), ∀ z, f.1.1 z = 1

/-- Theorem 1.4 in terms of the finite law of (7). The matrix identification is a separate
source obligation. Uniqueness is of the Feller family characterized by the enhanced limit. -/
def theorem14 (θ : ℝ) : Prop :=
  ∃ finite : FiniteFamily WPlus,
    specifiesFiniteLaws (fun x => x.1) (fun x => glFiniteDrift θ x.1) (fun x => x.1) finite ∧
    (∃! X : PathFamily UpsilonPlus, isFellerDiffusion X ∧ glEnhancedPathLimit finite X) ∧
    ∀ X : PathFamily UpsilonPlus, isFellerDiffusion X → glEnhancedPathLimit finite X →
      (∀ v : UpsilonPlus, strictPositive v.1.1 →
        (∀ᵐ p ∂(X v : Measure (Path UpsilonPlus)), ∀ t, strictPositive (p t).1.1) ∧
        solvesSDE (X v) (fun u => u.1.1) (fun u => u.1.1) (glParticleDrift θ) ∧
        exponentialBrownianGibbs (X v)) ∧
      ∃ G : UpsilonPlus → PathLaw LPPlus, glEntirePathLimit finite X G ∧
        ∃ K : Time → Kernel LPPlus LPPlus, (∀ t, IsMarkovKernel (K t)) ∧
          (∀ v, isMarkovLaw K (G v) ∧ solvesSPDE Subtype.val (G v) (glDrift θ) 1) ∧
          (θ < 0 → ∃ μ : ProbabilityMeasure LPPlus, isConstantOneLaw μ ∧
            ∀ v, Tendsto (evaluationLaw (G v)) atTop (𝓝 μ))

def polynomialConverges {W : ℕ → Type} (coord : ∀ {n}, W n → Fin n → ℝ)
    (a : (n : ℕ) → W (n + 1)) (f : Entire) : Prop :=
  ∀ K : Set ℂ, IsCompact K →
    TendstoUniformlyOn (fun n => reversePolynomial (scaledRow (coord (a n)))) f.1 atTop K

def entirePathLimit {W : ℕ → Type} [∀ n, TopologicalSpace (W n)]
    {S : Type} [TopologicalSpace S] (value : S → Entire) (coord : ∀ {n}, W n → Fin n → ℝ)
    (finite : FiniteFamily W) (limit : PathFamily S) : Prop :=
  ∀ (f : S) (a : (n : ℕ) → W (n + 1)), polynomialConverges coord a (value f) →
    ∃ μ : ℕ → PathLaw S,
      (∀ n, graphLaw (fun p q => ∀ t z,
        (value (q t)).1 z = reversePolynomial (scaledRow (coord (p t))) z) (finite n (a n)) (μ n)) ∧
      Tendsto μ atTop (𝓝 (limit f))

def finiteRiderValkoInterior (F : FiniteFamily WPlus) : Prop :=
  ∀ n a, ∀ᵐ p ∂(F n a : Measure (Path (WPlus (n + 1)))),
    ∀ t : Time, 0 < t → StrictAnti (p t).1 ∧ ∀ i, 0 < (p t).1 i

def finiteCauchyInterior (F : FiniteFamily W) : Prop :=
  ∀ n a, ∀ᵐ p ∂(F n a : Measure (Path (W (n + 1)))),
    ∀ t : Time, 0 < t → StrictAnti (p t).1

/-- The Rider–Valkó conclusion of Theorem 1.6, for all real parameters in (15)–(16). -/
def theorem16RiderValko (ν : ℝ) (KBes : ℝ → ℝ → ℝ) : Prop :=
  ∃ finite : FiniteFamily WPlus,
    specifiesFiniteLaws (fun x => x.1) (fun x => rvFiniteDrift ν x.1) (fun x => x.1) finite ∧
    finiteRiderValkoInterior finite ∧
    ∃ R : PathFamily LPPlus, entirePathLimit Subtype.val (fun x => x.1) finite R ∧
      ∃ K : Time → Kernel LPPlus LPPlus, (∀ t, IsMarkovKernel (K t)) ∧
        (∀ f, startsAt (R f) f ∧ isMarkovLaw K (R f) ∧ solvesSPDE Subtype.val (R f) (rvDrift ν) 1) ∧
        (-1 < ν → ∃ (m : ProbabilityMeasure UpsilonPlus) (μ : ProbabilityMeasure LPPlus),
          inverseBesselStateLaw KBes m ∧
          graphLaw (fun v f => ∀ z, f.1.1 z = positiveProduct v z) m μ ∧
          ∀ f, Tendsto (evaluationLaw (R f)) atTop (𝓝 μ))

/-- The dynamical Cauchy conclusion of Theorem 1.6. The equilibrium law is only stated for real s. -/
def theorem16Cauchy (s : ℂ) (gaussianCoefficient : ℝ) (KHP : ℝ → ℝ → ℝ) : Prop :=
  ∃ finite : FiniteFamily W,
    specifiesFiniteLaws (fun x => x.1) (fun x => hpFiniteDrift s x.1)
      (fun x => hpFiniteDiffusion x.1) finite ∧
    finiteCauchyInterior finite ∧
    ∃ H : PathFamily (LP gaussianCoefficient), entirePathLimit Subtype.val (fun x => x.1) finite H ∧
      ∃ K : Time → Kernel (LP gaussianCoefficient) (LP gaussianCoefficient),
        (∀ t, IsMarkovKernel (K t)) ∧
        (∀ f, startsAt (H f) f ∧ isMarkovLaw K (H f) ∧ solvesSPDE Subtype.val (H f) (hpDrift s) 2) ∧
        (s.im = 0 → -(1 / 2 : ℝ) < s.re →
          ∃ (m : ProbabilityMeasure Upsilon) (μ : ProbabilityMeasure (LP gaussianCoefficient)),
            huaPickrellStateLaw KHP m ∧
            graphLaw (fun v f => ∀ z, f.1.1 z = signedProduct gaussianCoefficient v z) m μ ∧
            ∀ f, Tendsto (evaluationLaw (H f)) atTop (𝓝 μ))

 
def theorem16Printed (ν : ℝ) (s : ℂ) : Prop :=
  theorem16RiderValko ν (inverseBesselKernelPrinted ν) ∧
    theorem16Cauchy s 1 (huaPickrellKernelPrinted s.re)

 
def theorem16Proposed (ν : ℝ) (s : ℂ) : Prop :=
  theorem16RiderValko ν (inverseBesselKernelFromISDE ν) ∧
    theorem16Cauchy s (1 / 2) (huaPickrellKernelFromOrbital s.re)

end GLNSpde.Draft
