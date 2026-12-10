module

public import OrbitalBeta.Foundations.InfiniteDiagonalLaw
public import OrbitalBeta.Foundations.IIDMixtureIdentifiability
public import OrbitalBeta.Boundary.ExtremalDisintegration
public import OrbitalBeta.Boundary.FiniteMixtureReduction

/-! Extremality from an actual iid full diagonal law, conditional only on
the explicit analytic joint-diagonal injectivity and extremal iid-law
inputs. No pure classification or mixture injectivity is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory
namespace OrbitalBeta
open Draft Foundations




theorem coherent_tailConditionalArrayLaw_jointDiagonalLaw_ae_of_extremal
    (t : PositiveTheta)
    (hiid : ∀ (P : Draft.Law), Extremal (dixonAnderson (.finite t)) P →
      ∀ η : Omega, (∀ᵐ b ∂(P : Measure Draft.Array), OVLimit b η) →
        diagonalLaw P = iidDiagonalLaw t η)
    (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array),
      diagonalLaw (tailConditionalArrayLaw M a) = iidDiagonalLaw t (ovBoundary a) := by
  filter_upwards [extremal_tailConditionalArrayLaw_ae (.finite t) M hM,
    tailConditionalArrayLaw_ae_ovBoundary M] with a ha hbound
  apply hiid _ ha (ovBoundary a)
  filter_upwards [coherent_finite_ae_ovBoundary t (tailConditionalArrayLaw M a) ha.1,
    hbound] with b hb heq
  simpa only [heq] using hb

/-- Actual conditional barycenters identify the joint law of the first
two diagonals with the conditionally iid scalar-law mixture. The iid-law
input is explicit; scalar marginal equality alone is insufficient. -/
theorem coherent_finite_diagonalPairLaw_eq_mixture_of_extremal_jointDiagonal
    (t : PositiveTheta)
    (hiid : ∀ (P : Draft.Law), Extremal (dixonAnderson (.finite t)) P →
      ∀ η : Omega, (∀ᵐ b ∂(P : Measure Draft.Array), OVLimit b η) →
        diagonalLaw P = iidDiagonalLaw t η)
    (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M) :
    Measure.map diagonalPair (M : Measure Draft.Array) =
      (finiteDiagonalKernel t ×ₖ finiteDiagonalKernel t) ∘ₘ
        Measure.map ovBoundary (M : Measure Draft.Array) := by
  have hQ := coherent_tailConditionalArrayLaw_jointDiagonalLaw_ae_of_extremal t hiid M hM
  ext E hE
  rw [Measure.map_apply measurable_diagonalPair hE,
    tailConditionalArrayLaw_mixture_formula M _ (measurable_diagonalPair hE),
    Measure.bind_apply hE (Kernel.aemeasurable _),
    lintegral_map ((finiteDiagonalKernel t ×ₖ finiteDiagonalKernel t).measurable_coe hE)
      measurable_ovBoundary]
  apply lintegral_congr_ae
  filter_upwards [hQ] with a ha
  rw [← Measure.map_apply measurable_diagonalPair hE,
    map_diagonalPair_of_diagonalLaw_eq ha, Kernel.prod_apply,
    finiteDiagonalKernel_apply]

/-- An iid full diagonal law forces the actual recovered O-V parameter
distribution to be a point mass. Only the explicit extremal iid-law
input is needed for this step; coherent-law diagonal injectivity is not. -/
theorem coherent_ovBoundaryLaw_eq_dirac_of_iid_diagonalLaw
    (t : PositiveTheta)
    (hiid : ∀ (P : Draft.Law), Extremal (dixonAnderson (.finite t)) P →
      ∀ η : Omega, (∀ᵐ b ∂(P : Measure Draft.Array), OVLimit b η) →
        diagonalLaw P = iidDiagonalLaw t η)
    (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M)
    (ω : Omega) (hdiag : diagonalLaw M = iidDiagonalLaw t ω) :
    Measure.map ovBoundary (M : Measure Draft.Array) = Measure.dirac ω := by
  apply eq_dirac_of_finiteDiagonalKernel_iid_mixture_eq t _ ω
  rw [← coherent_finite_diagonalPairLaw_eq_mixture_of_extremal_jointDiagonal t hiid M hM]
  exact map_diagonalPair_of_diagonalLaw_eq hdiag




theorem extremal_of_iid_diagonalLaw
    (t : PositiveTheta)
    (hinjective : ∀ (P Q : Draft.Law), Coherent (dixonAnderson (.finite t)) P →
      Coherent (dixonAnderson (.finite t)) Q → diagonalLaw P = diagonalLaw Q → P = Q)
    (hiid : ∀ (P : Draft.Law), Extremal (dixonAnderson (.finite t)) P →
      ∀ η : Omega, (∀ᵐ b ∂(P : Measure Draft.Array), OVLimit b η) →
        diagonalLaw P = iidDiagonalLaw t η)
    (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M)
    (ω : Omega) (hdiag : diagonalLaw M = iidDiagonalLaw t ω) :
    Extremal (dixonAnderson (.finite t)) M := by
  have hν := coherent_ovBoundaryLaw_eq_dirac_of_iid_diagonalLaw t hiid M hM ω hdiag
  have hω : ∀ᵐ a ∂(M : Measure Draft.Array), ovBoundary a = ω := by
    apply ae_of_ae_map (μ := (M : Measure Draft.Array))
      (p := fun η => η = ω) measurable_ovBoundary.aemeasurable
    rw [hν]
    simp
  obtain ⟨a, ha, hQa, hωa⟩ :=
    ((extremal_tailConditionalArrayLaw_ae (.finite t) M hM).and
      ((coherent_tailConditionalArrayLaw_jointDiagonalLaw_ae_of_extremal t hiid M hM).and hω)).exists
  have hMQ : M = tailConditionalArrayLaw M a := by
    apply hinjective _ _ hM ha.1
    rw [hQa, hωa]
    exact hdiag
  rwa [hMQ]

end OrbitalBeta
