import ISDE.Approximation.UniformSplineProof
import ISDE.Intertwiners.GeneratorCore
import ISDE.Intertwiners.LinkDensity
import ISDE.Intertwiners.SignedBoundary
import ISDE.Intertwiners.SignedOrbitalEmbedding
import ISDE.Intertwiners.FellerNormContinuity
import ISDE.Intertwiners.SemigroupApproximation

/-! The generator, resolvent and semigroup approximation adapters on the
full signed orbital boundary. The finite dynamics enter through their
Feller property, actual corner intertwinings and finite generator cores.
The C₀ mapping properties of the signed links remain explicit inputs. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ZeroAtInfty ProbabilityTheory

set_option maxHeartbeats 1200000

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation

/-- The closed signed Weyl chamber is locally compact. -/
instance signedRowLocallyCompactSpace (N : ℕ) : LocallyCompactSpace (Row N) :=
  (isClosed_row N).locallyCompactSpace

/-- C₀ preservation for all finite signed projections follows from the
adjacent signed C₀ links. -/
theorem signed_preservesC0_finiteDACorner
    (hAdjacentC0 : ∀ n, PreservesC0 (dixonAnderson (.finite Approximation.thetaOne) n))
    (k N : ℕ) (hk : k ≤ N) : PreservesC0 (finiteDACorner k N hk) := by
  induction N with
  | zero =>
    have he : k = 0 := by omega
    subst k
    rw [finiteDACorner, finiteOrbitalRowKernel_refl]
    intro f
    exact ⟨f, fun x => by simp [Kernel.id_apply, integral_dirac' f x
      f.continuous.measurable.stronglyMeasurable]⟩
  | succ N ih =>
    by_cases he : k = N+1
    · subst k
      rw [finiteDACorner, finiteOrbitalRowKernel_refl]
      intro f
      exact ⟨f, fun x => by simp [Kernel.id_apply, integral_dirac' f x
        f.continuous.measurable.stronglyMeasurable]⟩
    have hk' : k ≤ N := by omega
    change PreservesC0 (finiteOrbitalRowKernel (dixonAnderson (.finite Approximation.thetaOne)) k (N+1) hk)
    rw [finiteOrbitalRowKernel_succ_top _ _ _ hk']
    exact (hAdjacentC0 N).comp _ _ (ih hk')

/-- Adjacent intertwinings imply the exact intertwining through every
finite signed corner. -/
theorem signed_finiteDACorner_intertwines
    (P : ∀ n, MarkovSemigroup (Row (n+1)))
    (hP : ∀ n t, dixonAnderson (.finite Approximation.thetaOne) n ∘ₖ (P (n+1)).kernel t =
      (P n).kernel t ∘ₖ dixonAnderson (.finite Approximation.thetaOne) n)
    (k N : ℕ) (hk : k ≤ N) (t : Time) :
    finiteDACorner k N hk ∘ₖ (P N).kernel t =
      (P k).kernel t ∘ₖ finiteDACorner k N hk := by
  induction N with
  | zero =>
    have he : k = 0 := by omega
    subst k
    rw [finiteDACorner, finiteOrbitalRowKernel_refl, Kernel.id_comp, Kernel.comp_id]
  | succ N ih =>
    by_cases he : k = N+1
    · subst k
      rw [finiteDACorner, finiteOrbitalRowKernel_refl, Kernel.id_comp, Kernel.comp_id]
    have hk' : k ≤ N := by omega
    change finiteOrbitalRowKernel (dixonAnderson (.finite Approximation.thetaOne)) k (N+1) hk ∘ₖ
      (P (N+1)).kernel t = _
    change finiteOrbitalRowKernel (dixonAnderson (.finite Approximation.thetaOne)) k (N+1) hk ∘ₖ
      (P (N+1)).kernel t = (P k).kernel t ∘ₖ
      finiteOrbitalRowKernel (dixonAnderson (.finite Approximation.thetaOne)) k (N+1) hk
    rw [finiteOrbitalRowKernel_succ_top _ _ _ hk']
    have hi := ih hk'
    change finiteOrbitalRowKernel (dixonAnderson (.finite Approximation.thetaOne)) k N hk' ∘ₖ
      (P N).kernel t = _ at hi
    rw [Kernel.comp_assoc, hP N t, ← Kernel.comp_assoc, hi, Kernel.comp_assoc]
    rfl

/-- Lemma 2.4 for the actual full signed probability boundary, conditional
only on the boundary links carrying C₀ into C₀. -/
theorem dense_signedBoundaryLinkTests
    (hBoundaryC0 : ∀ n, PreservesC0 (boundaryDACorner n)) :
    Dense (Submodule.span ℝ (signedOrbitalProbabilityBoundary.linkTests hBoundaryC0) :
      Set C₀(Omega, ℝ)) :=
  signedOrbitalProbabilityBoundary.dense_linkTests hBoundaryC0

/-- The signed uniform corner approximation is a sup-norm limit after
pullback by the precise finite orbital embedding (40). -/
theorem tendsto_signedDACorner_c0_norm
    (hBoundaryC0 : ∀ n, PreservesC0 (boundaryDACorner n))
    (hAdjacentC0 : ∀ n, PreservesC0 (dixonAnderson (.finite Approximation.thetaOne) n))
    (k : ℕ) (f : C₀(Row (k+1), ℝ)) :
    Tendsto (fun n =>
      ‖c0Kernel (finiteDACorner k (n+k) (Nat.le_add_left k n))
          (signed_preservesC0_finiteDACorner hAdjacentC0 k (n+k) (Nat.le_add_left k n)) f -
        pullbackOrbitalRowCLM (n+k) (c0Kernel (boundaryDACorner k) (hBoundaryC0 k) f)‖)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_uniform_DACorner_approximation_thetaOne k f (half_pos hε)] with n hn
  rw [dist_zero_right, norm_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro b
  change ‖(c0Kernel (finiteDACorner k (n+k) (Nat.le_add_left k n))
      (signed_preservesC0_finiteDACorner hAdjacentC0 k (n+k) (Nat.le_add_left k n)) f) b -
    (pullbackOrbitalRowCLM (n+k) (c0Kernel (boundaryDACorner k) (hBoundaryC0 k) f)) b‖ ≤ ε/2
  simp only [c0Kernel_apply, pullbackOrbitalRowCLM_apply]
  rw [norm_sub_rev]
  exact (hn b).le

variable (P : ∀ n, MarkovSemigroup (Row (n+1)))
variable (hP : ∀ n t, (dixonAnderson (.finite Approximation.thetaOne) n) ∘ₖ (P (n+1)).kernel t =
    (P n).kernel t ∘ₖ (dixonAnderson (.finite Approximation.thetaOne) n))

/-- The signed-boundary semigroup attached to the coherent finite family. -/
noncomputable def signedBoundarySemigroup : MarkovSemigroup Omega :=
  signedOrbitalProbabilityBoundary.boundaryMarkovSemigroup P hP

variable (hBoundaryC0 : ∀ n, PreservesC0 (boundaryDACorner n))
variable (hAdjacentC0 : ∀ n, PreservesC0 (dixonAnderson (.finite Approximation.thetaOne) n))

include hBoundaryC0

theorem signedBoundarySemigroup_isFeller (hF : ∀ n, IsFeller (P n)) :
    IsFeller (signedBoundarySemigroup P hP) :=
  signedOrbitalProbabilityBoundary.boundaryMarkovSemigroup_isFeller_of_dense hP
    hBoundaryC0 hF (dense_signedBoundaryLinkTests hBoundaryC0)

variable (hF : ∀ n, IsFeller (P n))

local notation "H" => signedBoundarySemigroup_isFeller P hP hBoundaryC0 hF

/-- The core in (30) on the signed boundary, once the finite and
boundary generator resolvents are available. -/
theorem signedBoundarySemigroup_generator_core_of_resolvents
    (C : ∀ n, Submodule ℝ C₀(Row (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n)) {c : ℝ}
    (R : GeneratorResolvent (H).operator c)
    (Rn : ∀ n, GeneratorResolvent (hF n).operator c) :
    IsGeneratorCore (H).operator
      (linkedCore (fun n => c0Kernel (boundaryDACorner n) (hBoundaryC0 n)) C) := by
  apply isGeneratorCore_linkedCore_of_resolvents (fun n => (hF n).operator) (H).operator _ C
    (fun n t => (hF n).operator_intertwines H (boundaryDACorner n)
      (hBoundaryC0 n) t
      (signedOrbitalProbabilityBoundary.boundaryMarkovSemigroup_intertwines P hP t n))
    (dense_signedBoundaryLinkTests hBoundaryC0) hC R Rn

/-- Lemma 2.9 for the signed boundary. The Feller assumptions supply
the norm continuity and the resolvents at parameter one. -/
theorem signedBoundarySemigroup_generator_core
    (C : ∀ n, Submodule ℝ C₀(Row (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n)) :
    IsGeneratorCore (H).operator
      (linkedCore (fun n => c0Kernel (boundaryDACorner n) (hBoundaryC0 n)) C) :=
  signedBoundarySemigroup_generator_core_of_resolvents P hP hBoundaryC0 hF C hC
    (H).generatorResolvent_one (fun n => (hF n).generatorResolvent_one)

include hAdjacentC0

/-- The two sup-norm limits in Proposition 2.28 for a single linked
finite-level generator value. The same corner is applied to the test
and its generator value, along the cofinal ranks `n+k+1`. -/
theorem signed_linked_generator_approximation
    (k : ℕ) {f g : C₀(Row (k+1), ℝ)} (hf : HasGeneratorValue (hF k).operator f g) :
    let J := c0Kernel (boundaryDACorner k) (hBoundaryC0 k)
    let Jn := fun n => c0Kernel (finiteDACorner k (n+k) (Nat.le_add_left k n))
      (signed_preservesC0_finiteDACorner hAdjacentC0 k (n+k) (Nat.le_add_left k n))
    HasGeneratorValue (H).operator (J f) (J g) ∧
      (∀ n, HasGeneratorValue (hF (n+k)).operator (Jn n f) (Jn n g)) ∧
      Tendsto (fun n => ‖Jn n f - pullbackOrbitalRow (n+k) (J f)‖) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖Jn n g - pullbackOrbitalRow (n+k) (J g)‖) atTop (𝓝 0) := by
  dsimp only
  refine ⟨hf.intertwine _ (fun t => (hF k).operator_intertwines H _ _ t
    (signedOrbitalProbabilityBoundary.boundaryMarkovSemigroup_intertwines P hP t k)), ?_, ?_, ?_⟩
  · intro n
    exact hf.intertwine _ (fun t => (hF k).operator_intertwines (hF (n+k)) _ _ t
      (signed_finiteDACorner_intertwines P hP k (n+k) (Nat.le_add_left k n) t))
  · exact tendsto_signedDACorner_c0_norm hBoundaryC0 hAdjacentC0 k f
  · exact tendsto_signedDACorner_c0_norm hBoundaryC0 hAdjacentC0 k g

include hP in
/-- Corollary 2.29 for a linked finite test, including replacement by
elements of the finite cores along the same ranks. -/
theorem signed_linked_generator_core_approximation
    (C : ∀ n, Submodule ℝ C₀(Row (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n))
    (k : ℕ) {f g : C₀(Row (k+1), ℝ)} (hf : HasGeneratorValue (hF k).operator f g) :
    let J := c0Kernel (boundaryDACorner k) (hBoundaryC0 k)
    ApproximatesGeneratorGraph (fun n => (hF (n+k)).operator) (fun n => C (n+k))
      (fun n => pullbackOrbitalRowCLM (n+k)) (J f) (J g) := by
  obtain ⟨_, hgen, hfun, hlim⟩ := signed_linked_generator_approximation P hP hBoundaryC0 hAdjacentC0 hF k hf
  exact approximatesGeneratorGraph_of_domain (fun n => hC (n+k)) _ _ hgen hfun hlim

include hP in
private theorem signed_linked_generator_core_approximation_all_levels
    (C : ∀ n, Submodule ℝ C₀(Row (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n))
    (k : ℕ) {f g : C₀(Row (k+1), ℝ)} (hf : HasGeneratorValue (hF k).operator f g) :
    let J := c0Kernel (boundaryDACorner k) (hBoundaryC0 k)
    ApproximatesGeneratorGraph (fun n => (hF n).operator) C
      (fun n => pullbackOrbitalRowCLM n) (J f) (J g) := by
  let J := c0Kernel (boundaryDACorner k) (hBoundaryC0 k)
  let A (u : C₀(Row (k+1), ℝ)) (N : ℕ) : C₀(Row (N+1), ℝ) :=
    if hk : k ≤ N then
      c0Kernel (finiteDACorner k N hk) (signed_preservesC0_finiteDACorner hAdjacentC0 k N hk) u
    else 0
  have hA (N : ℕ) : HasGeneratorValue (hF N).operator (A f N) (A g N) := by
    by_cases h : k ≤ N
    · simp only [A, dite_eq_left h]
      exact hf.intertwine _ (fun t => (hF k).operator_intertwines (hF N) _ _ t
        (signed_finiteDACorner_intertwines P hP k N h t))
    · simp only [A, dite_eq_right h]
      exact HasGeneratorValue.zero (hF N).operator
  have hlim (u : C₀(Row (k+1), ℝ)) :
      Tendsto (fun N => ‖A u N - pullbackOrbitalRowCLM N (J u)‖) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat k).mp
    simpa only [A, J, dite_eq_left (Nat.le_add_left k _), pullbackOrbitalRowCLM_apply] using
      tendsto_signedDACorner_c0_norm hBoundaryC0 hAdjacentC0 k u
  exact approximatesGeneratorGraph_of_domain hC (A f) (A g) hA (hlim f) (hlim g)

/-- The signed generator graph is approximated on the full span of
linked core tests, with an approximant in the finite core at every level.
The finite cores are the additional premise of Corollary 2.29. -/
theorem signed_generator_approximation_on_linkedCore
    (C : ∀ n, Submodule ℝ C₀(Row (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n))
    {f g : C₀(Omega, ℝ)}
    (hf : f ∈ linkedCore (fun n => c0Kernel (boundaryDACorner n) (hBoundaryC0 n)) C)
    (hgen : HasGeneratorValue (H).operator f g) :
    ApproximatesGeneratorGraph (fun n => (hF n).operator) C
      (fun n => pullbackOrbitalRowCLM n) f g := by
  suffices ∃ v, HasGeneratorValue (H).operator f v ∧
      ApproximatesGeneratorGraph (fun n => (hF n).operator) C
        (fun n => pullbackOrbitalRowCLM n) f v by
    obtain ⟨v, hv, h⟩ := this
    exact (hv.unique hgen) ▸ h
  clear hgen
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, a, ha, rfl⟩ := hu
    obtain ⟨b, hb⟩ := mem_generatorDomain_iff.mp ((hC k).1 ha)
    have h := (signed_linked_generator_approximation P hP hBoundaryC0 hAdjacentC0 hF k hb).1
    exact ⟨_, h, signed_linked_generator_core_approximation_all_levels P hP hBoundaryC0 hAdjacentC0 hF C hC k hb⟩
  | zero =>
    exact ⟨0, HasGeneratorValue.zero _, ApproximatesGeneratorGraph.zero _ _ _⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha, hra⟩ := hu
    obtain ⟨b, hb, hrb⟩ := hv
    exact ⟨a+b, ha.add hb, hra.add hrb⟩
  | smul r u _ hu =>
    obtain ⟨a, ha, hra⟩ := hu
    exact ⟨r • a, ha.smul r, hra.smul r⟩

set_option maxHeartbeats 1200000 in
/-- The shift-one resolvents converge uniformly after pulling tests back
to the finite signed chambers. -/
theorem signed_generator_resolvent_tendsto
    (C : ∀ n, Submodule ℝ C₀(Row (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n)) (f : C₀(Omega, ℝ)) :
    let π := fun n => pullbackOrbitalRowCLM n
    Tendsto (fun n => ‖(hF n).generatorResolvent_one.map (π n f) -
      π n ((H).generatorResolvent_one.map f)‖) atTop (𝓝 0) := by
  dsimp only
  exact tendsto_resolvent_of_approximatesGeneratorCore
    (π := fun n => pullbackOrbitalRowCLM n) (H).generatorResolvent_one
    (fun n => (hF n).generatorResolvent_one) (H).norm_generatorResolvent_one_apply_le
    (fun n => (hF n).norm_generatorResolvent_one_apply_le) (fun n => norm_pullbackOrbitalRow_le n)
    (signedBoundarySemigroup_generator_core P hP hBoundaryC0 hF C hC)
    (fun _ hf _ hg => signed_generator_approximation_on_linkedCore P hP hBoundaryC0 hAdjacentC0 hF C hC hf hg) f

set_option maxHeartbeats 1200000 in
/-- The semigroup limit in Corollary 2.29 for the signed chambers.
For each time and test, convergence is uniform over the unscaled rows. -/
theorem signed_semigroup_tendsto
    (C : ∀ n, Submodule ℝ C₀(Row (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n)) (f : C₀(Omega, ℝ)) (t : Time) :
    let π := fun n => pullbackOrbitalRowCLM n
    Tendsto (fun n => ‖(hF n).operator t (π n f) - π n ((H).operator t f)‖) atTop (𝓝 0) := by
  dsimp only
  exact tendsto_semigroup_of_resolvent
    (π := fun n => pullbackOrbitalRowCLM n)
    (H).norm_operator_apply_le (fun n => (hF n).norm_operator_apply_le)
    (H).continuous_operator (fun n => (hF n).continuous_operator)
    (H).operator_add (fun n => (hF n).operator_add)
    (H).operator_zero (fun n => (hF n).operator_zero)
    (fun n => norm_pullbackOrbitalRow_le n)
    (H).generatorResolvent_one (fun n => (hF n).generatorResolvent_one)
    (H).norm_generatorResolvent_one_apply_le (fun n => (hF n).norm_generatorResolvent_one_apply_le)
    (signed_generator_resolvent_tendsto P hP hBoundaryC0 hAdjacentC0 hF C hC) f t

/-- Corollary 2.29 on the full signed state space: convergence is uniform
in all initial rows and all times in a fixed compact time interval.
The finite generators enter only through their prescribed cores. -/
theorem eventually_uniform_signed_semigroup_of_finite_core
    (C : ∀ n, Submodule ℝ C₀(Row (n+1), ℝ))
    (hC : ∀ n, IsGeneratorCore (hF n).operator (C n))
    (f : C₀(Omega, ℝ)) (T : Time) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ≤ T,
      ‖(hF n).operator t (pullbackOrbitalRowCLM n f) -
        pullbackOrbitalRowCLM n ((H).operator t f)‖ < ε := by
  exact eventually_uniform_semigroup_of_resolvent
    (π := fun n => pullbackOrbitalRowCLM n)
    (H).norm_operator_apply_le (fun n => (hF n).norm_operator_apply_le)
    (H).continuous_operator (fun n => (hF n).continuous_operator)
    (H).operator_add (fun n => (hF n).operator_add)
    (H).operator_zero (fun n => (hF n).operator_zero)
    (fun n => norm_pullbackOrbitalRow_le n)
    (H).generatorResolvent_one (fun n => (hF n).generatorResolvent_one)
    (H).norm_generatorResolvent_one_apply_le
    (fun n => (hF n).norm_generatorResolvent_one_apply_le)
    (signed_generator_resolvent_tendsto P hP hBoundaryC0 hAdjacentC0 hF C hC) f T hε

end ISDE
