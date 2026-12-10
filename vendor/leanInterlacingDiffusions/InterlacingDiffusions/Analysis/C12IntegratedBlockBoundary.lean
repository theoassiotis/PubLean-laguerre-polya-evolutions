module

public import InterlacingDiffusions.Analysis.C12IntegratedBlock
public import InterlacingDiffusions.Reflection.BoundaryIntegral

/-! Actual reflecting and killed-face identities after signed terminal-test
integration. Regulator cancellation uses the original Stieltjes measure and
requires no absolute continuity with respect to time volume. -/

set_option maxSynthPendingDepth 4

@[expose] public section
noncomputable section

open Set MeasureTheory Function Matrix
open scoped Topology NNReal

namespace InterlacingDiffusions.Analysis.C12IntegratedBlock

variable {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
variable {nx ny : ℕ}

omit [MetricSpace A] [BorelSpace A] in
/-- An actual killed Y-collision value integrates to zero, even on the closure
outside the open differentiation domain. No jet regularity is needed here. -/
lemma y_collision_testAction (μ : Measure A) (B : Matrix (Fin nx) (Fin ny) ℝ)
    (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ) (f : A → ℝ)
    (θ t : ℝ) (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (i j : Fin ny) (hij : i ≠ j) (hcollision : y i = y j) :
    (∫ z, f z * C12Block.test B p F phat mhat (xp z) (yp z) (θ-t) (Sum.elim x y) ∂μ) = 0 := by
  have hz (z : A) : C12Block.test B p F phat mhat (xp z) (yp z) (θ-t) (Sum.elim x y) = 0 :=
    C12Block.backward_y_collision B p F phat mhat (xp z) (yp z) θ t x y i j hij hcollision
  simp_rw [hz,mul_zero]
  exact integral_zero _ _

section CompactTerminal
variable [CompactSpace A]
variable (μ : Measure A) [IsFiniteMeasure μ]
variable (B : Matrix (Fin nx) (Fin ny) ℝ)
variable (p F phat : ℝ → ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
variable (xp : A → Fin nx → ℝ) (yp : A → Fin ny → ℝ)
variable (D : (Fin nx ⊕ Fin ny) → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
variable (J : ∀ z i j, C12JetsOn (D i)
  (fun τ r => diffusionBlockRows B p F phat mhat (xp z) (yp z) i τ r j))
variable (θ : ℝ) (C : ContinuousFamily B p F phat mhat xp yp D hD J θ)
variable (f : A → ℝ) (hf : Continuous f)

/-- Differentiated scalar cumulative duality and speed symmetry imply the
actual integrated Neumann partial at a closed reflecting contact. -/
lemma reflecting (t : ℝ) (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (hw : (t,Sum.elim x y) ∈ domain D θ)
    (i : Fin nx) (j : Fin ny) (hxy : x i = y j) (hm : mhat (y j) ≠ 0)
    (hp : ∀ z k, DifferentiableAt ℝ (fun r => p (θ-t) r (xp z k)) (y j))
    (hF : ∀ z k, HasDerivAt (fun r => F (θ-t) r (yp z k)) (-phat (θ-t) (yp z k) (y j)) (y j))
    (hsym : ∀ z k, phat (θ-t) (yp z k) (y j) * mhat (yp z k) =
      phat (θ-t) (y j) (yp z k) * mhat (y j)) :
    (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).partial (Sum.inl i) t (Sum.elim x y) = 0 := by
  rw [weightedJets_partial μ B p F phat mhat xp yp D hD J θ C f hf (Sum.inl i) t (Sum.elim x y) hw]
  have hz (z : A) : (family B p F phat mhat xp yp D hD J θ z).partial
      (Sum.inl i) t (Sum.elim x y) = 0 :=
    C12Block.backward_reflecting B p F phat mhat (xp z) (yp z) D hD (J z) θ t x y hw.2
      i j hxy hm (hp z) (hF z) (hsym z)
  simp_rw [hz,mul_zero]
  exact integral_zero _ _

/-- Actual singular regulator cancellation for the integrated block test.
Every scalar analytic input is supplied on the compact prefix; the original
Stieltjes contact measure, rather than time-volume contact, is used. -/
lemma stieltjes_reflecting (κ : StieltjesFunction ℝ≥0)
    (X : ℝ≥0 → Fin nx → ℝ) (Y : ℝ≥0 → Fin ny → ℝ) (i : Fin nx) (j : Fin ny) (T : ℝ≥0)
    (hc : ∀ᵐ s ∂κ.measure.restrict (Icc 0 T), X s i = Y s j)
    (hw : ∀ s ∈ Icc 0 T, ((s : ℝ),Sum.elim (X s) (Y s)) ∈ domain D θ)
    (hm : ∀ s ∈ Icc 0 T, mhat (Y s j) ≠ 0)
    (hp : ∀ s ∈ Icc 0 T, ∀ z k,
      DifferentiableAt ℝ (fun r => p (θ-s) r (xp z k)) (Y s j))
    (hF : ∀ s ∈ Icc 0 T, ∀ z k,
      HasDerivAt (fun r => F (θ-s) r (yp z k)) (-phat (θ-s) (yp z k) (Y s j)) (Y s j))
    (hsym : ∀ s ∈ Icc 0 T, ∀ z k,
      phat (θ-s) (yp z k) (Y s j) * mhat (yp z k) =
        phat (θ-s) (Y s j) (yp z k) * mhat (Y s j)) :
    (∫ s in Icc 0 T,
      (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).partial
        (Sum.inl i) s (Sum.elim (X s) (Y s)) ∂κ.measure) = 0 := by
  have hz : (fun s : ℝ≥0 => (weightedJets μ B p F phat mhat xp yp D hD J θ C f hf).partial
      (Sum.inl i) s (Sum.elim (X s) (Y s))) =ᵐ[κ.measure.restrict (Icc 0 T)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,hc] with s hs hcontact
    exact reflecting μ B p F phat mhat xp yp D hD J θ C f hf s (X s) (Y s) (hw s hs)
      i j hcontact (hm s hs) (hp s hs) (hF s hs) (hsym s hs)
  rw [integral_congr_ae hz]
  exact integral_zero _ _

end CompactTerminal
end InterlacingDiffusions.Analysis.C12IntegratedBlock
