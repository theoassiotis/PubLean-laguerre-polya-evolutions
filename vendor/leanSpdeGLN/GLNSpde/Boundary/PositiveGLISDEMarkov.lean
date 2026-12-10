import GLNSpde.Boundary.PositiveGLCompactTests
import ISDE.Intertwiners.ContinuousPathMarkov
import ISDE.Intertwiners.FellerNormContinuity

/-! Translate the checked GL kernels and finite path family into the
interfaces used by the ISDE continuous-path convergence theorem. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ZeroAtInfty BoundedContinuousFunction

namespace GLNSpde
open Draft

/-- The actual finite GL transition semigroup in the ISDE interface. -/
def glFiniteISDESemigroup (θ : ℝ) (n : ℕ) : ISDE.MarkovSemigroup (WPlus (n+1)) where
  kernel := closedGLTransitionKernel θ
  markov _ := inferInstance
  zero := closedGLTransitionKernel_zero θ
  add s t := (closedGLTransitionKernel_comp θ s t).symm

/-- The positive GL boundary semigroup in the ISDE interface. -/
def glBoundaryISDESemigroup (θ : ℝ) : ISDE.MarkovSemigroup UpsilonPlus where
  kernel := glPositiveBoundaryKernel θ
  markov := glPositiveBoundaryKernel_markov θ
  zero := glPositiveBoundaryKernel_zero θ
  add s t := (glPositiveBoundaryKernel_comp θ s t).symm

private theorem isdeIsFeller_of_uniform {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (P : ISDE.MarkovSemigroup S)
    (h : ∀ f : C₀(S, ℝ), ∃ g : Time → C₀(S, ℝ),
      (∀ t x, g t x = ∫ y, f y ∂P.kernel t x) ∧ Tendsto g (𝓝 0) (𝓝 f)) :
    ISDE.IsFeller P := by
  constructor
  · intro t f
    obtain ⟨g, hg, _⟩ := h f
    exact ⟨g t, hg t⟩
  · intro f x
    obtain ⟨g, hg, hg₀⟩ := h f
    have he := (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp hg₀).tendsto_at x
    simpa only [hg] using he

theorem glFiniteISDESemigroup_isFeller (θ : ℝ) (n : ℕ) :
    ISDE.IsFeller (glFiniteISDESemigroup θ n) := by
  apply isdeIsFeller_of_uniform
  intro f
  obtain ⟨g, hg, h0⟩ := glFiniteC0Action θ f
  refine ⟨g, ?_, h0⟩
  intro t x
  change g t x = ∫ y, f.toBCF y ∂closedGLTransitionKernel θ t x
  rw [closedGLTransitionKernel_integral]
  exact hg t x

theorem glBoundaryISDESemigroup_isFeller (θ : ℝ) :
    ISDE.IsFeller (glBoundaryISDESemigroup θ) :=
  isdeIsFeller_of_uniform _ (glPositiveBoundarySemigroup_isFeller θ)

private theorem isdePathFiltration_eq {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [MetrizableSpace S] [SecondCountableTopology S] (s : Time) :
    ISDE.pathFiltration (E := S) s = Draft.pathFiltration (S := S) s := by
  change (⨆ j, ⨆ _ : j ≤ s, MeasurableSpace.comap (fun p : Path S => p j) inferInstance) =
    ⨆ j : Iic s, MeasurableSpace.comap (fun p : Path S => p j.val) inferInstance
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    exact le_iSup (fun r : Iic s => MeasurableSpace.comap (fun p : Path S => p r.val) inferInstance) ⟨j, hj⟩
  · refine iSup_le fun j => ?_
    exact le_iSup_of_le j.val (le_iSup (fun _ : j.val ≤ s =>
      MeasurableSpace.comap (fun p : Path S => p j.val) inferInstance) j.property)

private def glFiniteISDEPathKernel (θ : ℝ) (n : ℕ) :
    Kernel (WPlus (n+1)) (Path (WPlus (n+1))) :=
  ⟨fun x => closedGLFiniteLaw θ x, measurable_measure_of_continuous_probability
    (closedGLFiniteLaw θ) (continuous_closedGLFiniteLaw θ (n+1))⟩

private theorem glFiniteISDEPathKernel_markovOnPathPast (θ : ℝ) (n : ℕ) (x : WPlus (n+1)) :
    ISDE.MarkovOnPathPast (glFiniteISDESemigroup θ n) (glFiniteISDEPathKernel θ n x) := by
  intro s u A hA
  rw [isdePathFiltration_eq] at hA
  let P := (closedGLFiniteLaw θ x : Measure (Path (WPlus (n+1)))).restrict A
  let K := closedGLTransitionKernel (n := n+1) θ u
  change P.map (fun p => p (s+u)) = K ∘ₘ P.map (fun p => p s)
  rw [Measure.bind_map (ContinuousMap.measurable_eval s).aemeasurable K.aemeasurable]
  exact closedGLFiniteLaw_terminal_event θ x s u hA

/-- The actual closed GL finite path laws give the ISDE path family.
Mixing over initial laws preserves Markov and the Feller kernels upgrade
the mixed laws to strong Markov. -/
def glFiniteISDEPathFamily (θ : ℝ) (n : ℕ) : ISDE.PathFamily (glFiniteISDESemigroup θ n) where
  kernel := glFiniteISDEPathKernel θ n
  markov := ⟨fun x => (closedGLFiniteLaw θ x).property⟩
  starts x := by
    change (closedGLFiniteLaw θ x : Measure (Path (WPlus (n+1)))).map
      (fun p => p 0) = Measure.dirac x
    rw [Measure.map_congr (closedGLFiniteLaw_start θ x), Measure.map_const, measure_univ, one_smul]
  strongMarkov ν := by
    apply (ISDE.MarkovOnPathPast.mix (glFiniteISDEPathKernel θ n) (ν : Measure (WPlus (n+1)))
      (glFiniteISDEPathKernel_markovOnPathPast θ n)).strongMarkov
    intro t f
    change Continuous (fun x => ∫ y, f y ∂closedGLTransitionKernel θ t x)
    simpa only [closedGLTransitionKernel_integral] using continuous_closedGLTransitionAction θ t f

theorem glFiniteISDEPathFamily_dirac (θ : ℝ) (n : ℕ) (x : WPlus (n+1)) :
    ISDE.pathLaw (glFiniteISDEPathFamily θ n) (diracProba x) = closedGLFiniteLaw θ x := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.dirac_bind (glFiniteISDEPathKernel θ n).measurable x

end GLNSpde
