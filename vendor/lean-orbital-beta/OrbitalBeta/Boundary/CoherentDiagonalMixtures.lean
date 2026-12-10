module

public import OrbitalBeta.Boundary.FiniteCoherentOV
public import OrbitalBeta.Boundary.ConditionalArrayLaw
public import OrbitalBeta.Boundary.OrbitalSubsequenceDiagonals
public import OrbitalBeta.Foundations.DiagonalKernel

/-! Every individual diagonal of a finite-positive coherent array law is the
mixture of the actual scalar Gaussian/Gamma laws over its recovered O-V
parameter. This proves scalar marginals, not joint independence or a pure-array
classification. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace OrbitalBeta
open Draft Foundations

/-- Full orbital prefix convergence and an O-V limit identify every individual
diagonal marginal of the limiting array law. The shift k+n is removed exactly. -/
theorem diagonalLaw_of_orbitalPrefixLaw_convergence (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) (P : Draft.Law)
    (hlim : ∀ k, Tendsto (fun n => orbitalPrefixLaw (.finite t) k n a) atTop
      (𝓝 (arrayPrefixLaw P k))) (k : ℕ) :
    Measure.map (fun b : Draft.Array => diagonal b k) (P : Measure Draft.Array) =
      finiteDiagonalLaw t ω := by
  apply orbitalPrefix_limit_diagonalLaw t hω P (φ := id) strictMono_id
  intro j
  apply (tendsto_add_atTop_iff_nat j).mp
  simpa only [id_eq, Nat.add_comm, orbitalPrefixAt_add] using hlim j

/-- An extremal law's deterministic O-V parameter gives the same scalar law at
EVERY diagonal index. Joint independence is not a conclusion. -/
theorem extremal_finite_diagonalLaw_eq (t : PositiveTheta) (M : Draft.Law)
    (hM : Extremal (dixonAnderson (.finite t)) M) (ω : Omega)
    (hω : ∀ᵐ a ∂(M : Measure Draft.Array), OVLimit a ω) (k : ℕ) :
    Measure.map (fun a : Draft.Array => diagonal a k) (M : Measure Draft.Array) =
      finiteDiagonalLaw t ω := by
  obtain ⟨a, ha, hlim⟩ :=
    (hω.and (extremal_orbitalPrefixLaw_ae_tendsto (.finite t) M hM)).exists
  exact diagonalLaw_of_orbitalPrefixLaw_convergence t ha M hlim k

/-- Almost every conditional array law has every individual diagonal distributed
as the actual scalar law of the original array's recovered O-V parameter. -/
theorem coherent_tailConditionalArrayLaw_diagonalLaw_ae (t : PositiveTheta)
    (M : Draft.Law) (hM : Coherent (dixonAnderson (.finite t)) M) :
    ∀ᵐ a ∂(M : Measure Draft.Array), ∀ k : ℕ,
      Measure.map (fun b : Draft.Array => diagonal b k)
        (tailConditionalArrayLaw M a : Measure Draft.Array) =
          finiteDiagonalLaw t (ovBoundary a) := by
  filter_upwards [coherent_finite_ae_ovBoundary t M hM,
    coherent_orbitalPrefixLaw_ae_tendsto_conditional (.finite t) M hM] with a ha hlim
  exact diagonalLaw_of_orbitalPrefixLaw_convergence t ha (tailConditionalArrayLaw M a) hlim

/-- Eventwise scalar mixture formula under an arbitrary finite-positive coherent
array law, with the parameter recovered by the same measurable O-V extractor. -/
theorem coherent_finite_diagonal_mixture_formula (t : PositiveTheta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) (k : ℕ)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (Measure.map (fun a : Draft.Array => diagonal a k) (M : Measure Draft.Array)) B =
      ∫⁻ a, finiteDiagonalLaw t (ovBoundary a) B ∂(M : Measure Draft.Array) := by
  rw [Measure.map_apply (measurable_diagonal k) hB,
    tailConditionalArrayLaw_mixture_formula M _ ((measurable_diagonal k) hB)]
  apply lintegral_congr_ae
  filter_upwards [coherent_tailConditionalArrayLaw_diagonalLaw_ae t M hM] with a ha
  rw [← Measure.map_apply (measurable_diagonal k) hB, ha k]

/-- Exact measure-valued form: every individual diagonal is the scalar-law
mixture over the recovered O-V parameter distribution. The only mathematical
hypothesis is coherence under the actual positive finite-theta links. -/
theorem coherent_finite_diagonalLaw_eq_mixture (t : PositiveTheta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) (k : ℕ) :
    Measure.map (fun a : Draft.Array => diagonal a k) (M : Measure Draft.Array) =
      finiteDiagonalKernel t ∘ₘ Measure.map ovBoundary (M : Measure Draft.Array) := by
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map ((finiteDiagonalKernel t).measurable_coe hB) measurable_ovBoundary]
  simp_rw [finiteDiagonalKernel_apply]
  exact coherent_finite_diagonal_mixture_formula t M hM k B hB

/-- All individual scalar diagonals of a coherent law have identical marginal
laws. This statement contains no assertion about their joint distribution. -/
theorem coherent_finite_diagonalLaw_eq (t : PositiveTheta) (M : Draft.Law)
    (hM : Coherent (dixonAnderson (.finite t)) M) (j k : ℕ) :
    Measure.map (fun a : Draft.Array => diagonal a j) (M : Measure Draft.Array) =
      Measure.map (fun a : Draft.Array => diagonal a k) (M : Measure Draft.Array) := by
  rw [coherent_finite_diagonalLaw_eq_mixture t M hM j,
    coherent_finite_diagonalLaw_eq_mixture t M hM k]

end OrbitalBeta
