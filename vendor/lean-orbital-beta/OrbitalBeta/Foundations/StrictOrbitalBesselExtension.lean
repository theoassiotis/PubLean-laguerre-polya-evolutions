module

public import OrbitalBeta.Foundations.FiniteOrbitalLaplaceContinuity
public import OrbitalBeta.Foundations.DunklTaylorParameterContinuity
public import OrbitalBeta.Foundations.SymmetricDunklTaylorSum

/-! The continuity reduction from strict top rows to all weak top rows for
the actual orbital transform and constructed symmetric candidate. The strict
orbital representation remains an explicit hypothesis, not a proved input. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MvPolynomial
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- The actual symmetric candidate is jointly continuous in real spectrum
and complex arguments, by its actual finite permutation average. -/
theorem continuous_joint_symmetricDunklTaylorSum
    {σ : Type*} [Fintype σ] [DecidableEq σ] (κ : ℝ) (hκ : 0 ≤ κ) :
    Continuous (fun q : (σ → ℝ) × (σ → ℂ) => symmetricDunklTaylorSum κ hκ q.1 q.2) := by
  have hterm (e : Equiv.Perm σ) :
      Continuous (fun q : (σ → ℝ) × (σ → ℂ) => dunklTaylorSum κ hκ (q.1 ∘ e) q.2) := by
    have hp : Continuous (fun q : (σ → ℝ) × (σ → ℂ) => (q.1 ∘ e,q.2)) :=
      (continuous_pi (fun i => (continuous_apply (e i)).comp continuous_fst)).prodMk continuous_snd
    exact Continuous.comp
      (g := fun q : (σ → ℝ) × (σ → ℂ) => dunklTaylorSum κ hκ q.1 q.2)
      (f := fun q : (σ → ℝ) × (σ → ℂ) => (q.1 ∘ e,q.2))
      (continuous_joint_dunklTaylorSum κ hκ) hp
  have hs : Continuous (fun q : (σ → ℝ) × (σ → ℂ) =>
      ∑ e : Equiv.Perm σ, dunklTaylorSum κ hκ (q.1 ∘ e) q.2) :=
    continuous_finsetSum _ (fun e _ => hterm e)
  exact (continuous_const : Continuous (fun _ : (σ → ℝ) × (σ → ℂ) =>
    (Fintype.card (Equiv.Perm σ) : ℂ)⁻¹)).mul hs

/-- In particular repeated spectral coordinates do not break continuity. -/
theorem continuous_topRow_symmetricDunklTaylorSum
    (κ : ℝ) (hκ : 0 ≤ κ) (N : ℕ) (z : Fin N → ℂ) :
    Continuous (fun b : Row N => symmetricDunklTaylorSum κ hκ b.val z) := by
  exact Continuous.comp
    (g := fun q : (Fin N → ℝ) × (Fin N → ℂ) => symmetricDunklTaylorSum κ hκ q.1 q.2)
    (f := fun b : Row N => (b.val,z))
    (continuous_joint_symmetricDunklTaylorSum κ hκ)
    (continuous_subtype_val.prodMk continuous_const)

/-- A proved representation on strictly decreasing top rows extends to every
weak decreasing top row. The SAME full joint transform and candidate appear
on both sides, with no rescaling of either spectral or complex coordinates. -/
theorem finiteOrbital_bessel_representation_of_strict
    (t : PositiveTheta) (n : ℕ)
    (hstrict : ∀ b : Row (n+1), StrictAnti b.val → ∀ z : Fin (n+1) → ℂ,
      finiteJointDiagonalLaplace t n (n+1) b le_rfl z =
        symmetricDunklTaylorSum t.val (le_of_lt t.property) b.val z)
    (b : Row (n+1)) (z : Fin (n+1) → ℂ) :
    finiteJointDiagonalLaplace t n (n+1) b le_rfl z =
      symmetricDunklTaylorSum t.val (le_of_lt t.property) b.val z := by
  have hlim := tendsto_strictApproxRow b
  have hL := (continuous_topRow_finiteJointDiagonalLaplace t n (n+1) le_rfl z).tendsto b
  have hR := (continuous_topRow_symmetricDunklTaylorSum t.val
    (le_of_lt t.property) (n+1) z).tendsto b
  apply tendsto_nhds_unique (hL.comp hlim)
  exact (hR.comp hlim).congr' (Eventually.of_forall (fun m =>
    (hstrict (strictApproxRow b m) (strictAnti_strictApproxRow b m) z).symm))

end OrbitalBeta.Foundations
