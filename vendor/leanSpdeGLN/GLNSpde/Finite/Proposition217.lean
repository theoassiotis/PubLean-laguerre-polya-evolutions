module

public import GLNSpde.Finite.PolynomialSPDE
public import GLNSpde.Finite.CollisionOccupation




@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GLNSpde

open Draft

theorem finiteGLPolynomialLaw_isSPDEMartingale {n : ℕ} (θ : ℝ) (μ : PathLaw (WPlus n))
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => x.1 i) (fun x i => glFiniteDrift θ x.1 i)) :
    isSPDEMartingale Subtype.val (finiteGLPolynomialLaw μ) (glDrift θ) 1 (glResidualPath θ) := by
  obtain ⟨Ω, mΩ, P, F, Y, B, hY, hYlaw, hYa, _, hB, hint, hSDE⟩ := hSDE
  let : MeasurableSpace Ω := mΩ
  let X : Process Ω (Fin n → ℝ) := fun t ω => scaledRow (Y ω t).1
  have hXa : StronglyAdapted F X := stronglyAdapted_scaledRow Y hYa
  have hXc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (fun t => X t ω) :=
    Eventually.of_forall (continuous_scaledRow_path Y)
  have ha (i : Fin n) : ∀ᵐ ω ∂(P : Measure Ω), ∀ s t : ℝ,
      IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (X r.toNNReal ω) i) volume s t := by
    filter_upwards [hint] with ω hω
    intro s t
    simpa only [X, glFiniteDrift_scaledRow] using
      ((hω i s).symm.trans (hω i t)).const_mul ((n : ℝ)⁻¹)
  have hs (T : Time) := finiteGL_nonzero_ties_time_null hB θ X hXa hXc ha
    (scaledGLSDE_residual θ Y hB hYa hSDE) T
  let Q (p : Path (WPlus n)) := (finiteGLPolynomial n).comp p
  have hQ : Measurable Q := (continuous_finiteGLPolynomial_path n).measurable
  have hlaw : finiteGLPolynomialLaw μ = P.map (Q ∘ Y) := by
    apply Subtype.ext
    change (μ : Measure _).map Q = (P : Measure Ω).map (Q ∘ Y)
    rw [← hYlaw, Measure.map_map hQ hY]
  rw [hlaw]
  exact finiteGLPolynomial_isSPDEMartingale_of_realization θ P F Y B hY hYa hB hint hSDE hs

theorem finiteGLPolynomialLaw_solvesSPDE {n : ℕ} (θ : ℝ) (μ : PathLaw (WPlus n))
    (hSDE : solvesSDE μ (fun x i => x.1 i) (fun x i => x.1 i) (fun x i => glFiniteDrift θ x.1 i)) :
    solvesSPDE Subtype.val (finiteGLPolynomialLaw μ) (glDrift θ) 1 :=
  ⟨glResidualPath θ, finiteGLPolynomialLaw_isSPDEMartingale θ μ hSDE⟩



theorem proposition217_proved (θ : ℝ) : proposition217 θ := by
  intro finite hfinite n a
  let μ := finite n a
  have hSDE := ((hfinite n a μ).mpr rfl).2
  exact ⟨finiteGLPolynomialLaw μ, finiteGLPolynomialLaw_graph μ,
    finiteGLPolynomialLaw_solvesSPDE θ μ hSDE⟩

end GLNSpde
