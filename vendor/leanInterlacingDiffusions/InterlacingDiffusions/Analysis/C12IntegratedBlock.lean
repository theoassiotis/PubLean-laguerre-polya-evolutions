module

public import InterlacingDiffusions.Analysis.C12IntegratedBlockHelpers
public import InterlacingDiffusions.Analysis.C12BackwardBlockBoundary

/-! Actual compact terminal-test integrals of the backwards four-block density.
Scalar entry jets/PDEs and joint terminal continuity are explicit analytic
inputs. No scalar construction, positivity, submass, or kernel identification
is inferred here. The source domain includes reflecting contacts whenever the
supplied ambient scalar domains do. -/

set_option maxSynthPendingDepth 4

@[expose] public section
noncomputable section

open Set MeasureTheory Function Matrix
open scoped Topology BigOperators

namespace InterlacingDiffusions.Analysis.C12IntegratedBlock

variable {nx ny : ℕ}

/-- Positive remaining time and the literal θ−t pullback of the actual scalar
row domain. No strict interlacing inequalities are added. -/
def domain (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (θ : ℝ) :
    Set (ℝ × ((Fin nx ⊕ Fin ny) → ℝ)) :=
  {q | 0 < θ-q.1} ∩
    ((fun q : ℝ × ((Fin nx ⊕ Fin ny) → ℝ) => (θ-q.1,q.2)) ⁻¹' C12RowDeterminant.domain D)

lemma isOpen_domain (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ))
    (hD : ∀ i, IsOpen (D i)) (θ : ℝ) : IsOpen (domain D θ) :=
  (isOpen_lt continuous_const (continuous_const.sub continuous_fst)).inter
    (C12JetsOn.isOpen_timeReverse_domain (C12RowDeterminant.isOpen_domain D hD) θ)

variable {A : Type*} [MetricSpace A]

/-- The actual backwards block jet at each true terminal parameter. -/
def family (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ z i j, C12JetsOn (D i)
      (fun τ r => diffusionBlockRows B p F phat mhat (xp z) (yp z) i τ r j))
    (θ : ℝ) (z : A) : C12JetsOn (domain D θ)
      (fun t w => C12Block.test B p F phat mhat (xp z) (yp z) (θ-t) w) :=
  (C12Block.backwardJets B p F phat mhat (xp z) (yp z) D hD (J z) θ).mono
    (fun _ h => h.2)

/-- Named analytic terminal-continuity inputs for the actual constructed block
value and its actual separate jets, not for an arbitrary surrogate test. -/
structure ContinuousFamily (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
    (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ z i j, C12JetsOn (D i)
      (fun τ r => diffusionBlockRows B p F phat mhat (xp z) (yp z) i τ r j)) (θ : ℝ) : Prop where
  value : ContinuousOn
    (fun q : (ℝ × ((Fin nx ⊕ Fin ny) → ℝ)) × A =>
      C12Block.test B p F phat mhat (xp q.2) (yp q.2) (θ-q.1.1) q.1.2)
    (domain D θ ×ˢ univ)
  time : ContinuousOn
    (fun q : (ℝ × ((Fin nx ⊕ Fin ny) → ℝ)) × A =>
      (family B p F phat mhat xp yp D hD J θ q.2).time q.1.1 q.1.2)
    (domain D θ ×ˢ univ)
  space : ContinuousOn
    (fun q : (ℝ × ((Fin nx ⊕ Fin ny) → ℝ)) × A =>
      (family B p F phat mhat xp yp D hD J θ q.2).space q.1.1 q.1.2)
    (domain D θ ×ˢ univ)
  hessian : ContinuousOn
    (fun q : (ℝ × ((Fin nx ⊕ Fin ny) → ℝ)) × A =>
      (family B p F phat mhat xp yp D hD J θ q.2).hessian q.1.1 q.1.2)
    (domain D θ ×ˢ univ)

section CompactTerminal

variable [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
variable (μ : Measure A) [IsFiniteMeasure μ]
variable (B : Matrix (Fin nx) (Fin ny) ℝ)
variable (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
variable (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
variable (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
variable (J : ∀ z i j, C12JetsOn (D i)
  (fun τ r => diffusionBlockRows B p F phat mhat (xp z) (yp z) i τ r j))
variable (θ : ℝ) (C : ContinuousFamily B p F phat mhat xp yp D hD J θ)
variable (f : A → ℝ) (hf : Continuous f)

/-- The actual signed terminal-test action of the backward block density. -/
def weightedJets : C12JetsOn (domain D θ)
    (fun t w => ∫ z, f z * C12Block.test B p F phat mhat (xp z) (yp z) (θ-t) w ∂μ) :=
  C12JetsOn.weightedIntegral μ (family B p F phat mhat xp yp D hD J θ) f hf
    (isOpen_domain D hD θ) C.value C.time C.space C.hessian

lemma weightedJets_time (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).time t w =
      ∫ z, f z * (family B p F phat mhat xp yp D hD J θ z).time t w ∂μ := rfl

lemma weightedJets_space (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).space t w =
      ∫ z, f z • (family B p F phat mhat xp yp D hD J θ z).space t w ∂μ := rfl

lemma weightedJets_hessian (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) :
    (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).hessian t w =
      ∫ z, f z • (family B p F phat mhat xp yp D hD J θ z).hessian t w ∂μ := rfl

/-- Coordinate evaluation commutes with the actual signed test integral. -/
lemma weightedJets_partial (i : Fin nx ⊕ Fin ny) (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ)
    (hw : (t,w) ∈ domain D θ) :
    (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).partial i t w =
      ∫ z, f z * (family B p F phat mhat xp yp D hD J θ z).partial i t w ∂μ :=
  C12JetsOn.weightedIntegral_partial μ (family B p F phat mhat xp yp D hD J θ)
    (isOpen_domain D hD θ) C.value C.time C.space C.hessian f hf i hw

/-- Both Hessian coordinate evaluations commute with the signed test integral. -/
lemma weightedJets_secondPartial (i j : Fin nx ⊕ Fin ny) (t : ℝ)
    (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : (t,w) ∈ domain D θ) :
    (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).secondPartial i j t w =
      ∫ z, f z * (family B p F phat mhat xp yp D hD J θ z).secondPartial i j t w ∂μ :=
  C12JetsOn.weightedIntegral_secondPartial μ (family B p F phat mhat xp yp D hD J θ)
    (isOpen_domain D hD θ) C.value C.time C.space C.hessian f hf i j hw

include C hf in
/-- Actual signed test action is jointly continuous on its positive-time source
domain, as a consequence of its genuine jets. -/
lemma continuousOn_test_action : ContinuousOn
    (fun q : ℝ × ((Fin nx ⊕ Fin ny) → ℝ) =>
      ∫ z, f z * C12Block.test B p F phat mhat (xp z) (yp z) (θ-q.1) q.2 ∂μ)
    (domain D θ) :=
  (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).continuous_value

/-- The actual scalar row equations imply the integrated backward equation. -/
lemma generator_zero (a drift ahat drifthat : ℝ → ℝ)
    (hPDE : ∀ z i j τ r, (τ,r) ∈ D i →
      (J z i j).time τ r = diffusionBlockRowCoefficient a ahat i r * (J z i j).hessian τ r 1 1 +
        diffusionBlockRowCoefficient drift drifthat i r * (J z i j).space τ r 1)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : (t,w) ∈ domain D θ) :
    (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).time t w + ∑ i,
      (diffusionBlockRowCoefficient a ahat i (w i) *
        (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).secondPartial i i t w +
       diffusionBlockRowCoefficient drift drifthat i (w i) *
        (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).partial i t w) = 0 := by
  apply C12JetsOn.weightedIntegral_generator_zero μ
    (family B p F phat mhat xp yp D hD J θ) (isOpen_domain D hD θ)
    C.value C.time C.space C.hessian f hf
    (fun i => diffusionBlockRowCoefficient a ahat i (w i))
    (fun i => diffusionBlockRowCoefficient drift drifthat i (w i)) hw
  intro z
  exact C12Block.backward_generator_zero B p F phat mhat (xp z) (yp z) D hD (J z)
    a drift ahat drifthat (hPDE z) θ t w hw.2

/-- The source sqrt(2a) noise and the exact Itô one-half coefficient survive
actual signed terminal integration. -/
lemma sqrtNoise_generator_zero (a drift ahat drifthat : ℝ → ℝ)
    (hPDE : ∀ z i j τ r, (τ,r) ∈ D i →
      (J z i j).time τ r = diffusionBlockRowCoefficient a ahat i r * (J z i j).hessian τ r 1 1 +
        diffusionBlockRowCoefficient drift drifthat i r * (J z i j).space τ r 1)
    (t : ℝ) (w : (Fin nx ⊕ Fin ny) → ℝ) (hw : (t,w) ∈ domain D θ)
    (ha : ∀ i, 0 ≤ diffusionBlockRowCoefficient a ahat i (w i)) :
    (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).time t w + ∑ i,
      ((1 / 2 : ℝ) * (Real.sqrt (2 * diffusionBlockRowCoefficient a ahat i (w i))) ^ 2 *
        (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).secondPartial i i t w +
       diffusionBlockRowCoefficient drift drifthat i (w i) *
        (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).partial i t w) = 0 := by
  simp only [C12Block.half_sqrt_two_sq _ (ha _)]
  exact generator_zero μ B p F phat mhat xp yp D hD J θ C f hf a drift ahat drifthat hPDE t w hw

end CompactTerminal

section LiteralWrappers
variable [CompactSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Actual integrated formula (12), preserving the non-strict indicator. -/
def unequalWeightedJets {n : ℕ} (μ : Measure A) [IsFiniteMeasure μ]
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : A → Fin (n+1) → ℝ) (yp : A → Fin n → ℝ)
    (D : (Fin (n+1) ⊕ Fin n) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ z i j, C12JetsOn (D i) (fun τ r => diffusionBlockRows
      (fun a b => if a.val ≤ b.val then 1 else 0) p F phat mhat (xp z) (yp z) i τ r j))
    (θ : ℝ) (C : ContinuousFamily (fun a b => if a.val ≤ b.val then 1 else 0)
      p F phat mhat xp yp D hD J θ) (f : A → ℝ) (hf : Continuous f) :
    C12JetsOn (domain D θ) (fun t w => ∫ z, f z *
      BlockFormula.unequalDensity (p (θ-t)) (F (θ-t)) (phat (θ-t)) mhat
        (fun i => w (Sum.inl i)) (xp z) (fun j => w (Sum.inr j)) (yp z) ∂μ) :=
  weightedJets μ (fun a b => if a.val ≤ b.val then 1 else 0)
    p F phat mhat xp yp D hD J θ C f hf

/-- Actual integrated formula (18), preserving the strict indicator. -/
def equalWeightedJets {n : ℕ} (μ : Measure A) [IsFiniteMeasure μ]
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp yp : A → Fin n → ℝ)
    (D : (Fin n ⊕ Fin n) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (J : ∀ z i j, C12JetsOn (D i) (fun τ r => diffusionBlockRows
      (fun a b => if a.val < b.val then 1 else 0) p F phat mhat (xp z) (yp z) i τ r j))
    (θ : ℝ) (C : ContinuousFamily (fun a b => if a.val < b.val then 1 else 0)
      p F phat mhat xp yp D hD J θ) (f : A → ℝ) (hf : Continuous f) :
    C12JetsOn (domain D θ) (fun t w => ∫ z, f z *
      BlockFormula.equalDensity (p (θ-t)) (F (θ-t)) (phat (θ-t)) mhat
        (fun i => w (Sum.inl i)) (xp z) (fun j => w (Sum.inr j)) (yp z) ∂μ) :=
  weightedJets μ (fun a b => if a.val < b.val then 1 else 0)
    p F phat mhat xp yp D hD J θ C f hf

end LiteralWrappers
end InterlacingDiffusions.Analysis.C12IntegratedBlock
