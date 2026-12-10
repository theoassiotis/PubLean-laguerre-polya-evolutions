import ISDE.Finite.MatrixSpectralBrownian
import ISDE.Finite.FiniteParticleLocalUniqueness
import ISDE.Finite.FiniteMatrixEigenvalueSemigroup

/-! The finite particle SDE in equation (4) from a strictly positive
simple row, with its independent Brownian drivers in the original
matrix filtration. -/

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation CauchyMoments

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The literal unscaled finite SDE on the strict positive chamber. -/
structure StrictParticleSolution (D : SourceBrownianBasis N Ω P) (η : ℝ)
    (x : strictPositiveFiniteChamber N) where
  X : ℝ≥0 → Ω → Fin N → ℝ
  adapted : StronglyAdapted D.filtration X
  continuous : ∀ᵐ w ∂P, Continuous (fun t => X t w)
  strict : ∀ᵐ w ∂P, ∀ t, X t w ∈ strictPositiveFiniteChamber N
  initial : X 0 =ᵐ[P] fun _ => x.val
  equation : ∀ᵐ w ∂P, ∀ (t : ℝ≥0) (i : Fin N), X t w i = x.val i +
    (∫ r in Ioc (0:ℝ) (t:ℝ), unscaledInteractingDrift η (X r.toNNReal w) i) +
    unscaledParticleLocalIto D X adapted continuous i t w

set_option backward.isDefEq.respectTransparency false in
/-- A matrix solution from a positive definite simple start is a weak
solution of the exact finite particle equation with the normalized drivers. -/
noncomputable def MatrixSDESolution.asStrictParticleSolution
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    {η : ℝ} {H₀ : Hermitian N} (X : MatrixSDESolution D η H₀)
    (hPD : (H₀ : ComplexMatrix N).PosDef)
    (hSimple : StrictAnti (orderedHermitianEigenvalues H₀)) :
    StrictParticleSolution (X.spectralBrownianBasis hPD hSimple) η
      ⟨orderedHermitianEigenvalues H₀, hSimple, (posDef_iff_orderedHermitianEigenvalues_pos H₀).mp hPD⟩ where
  X t w := orderedHermitianEigenvalues (X.matrix t w)
  adapted := fun t =>
    (continuous_orderedHermitianEigenvalues.comp (matrixCoordinates N).symm.continuous).comp_stronglyMeasurable
      (X.adapted t)
  continuous := X.matrix_continuous.mono fun _ hc => continuous_orderedHermitianEigenvalues.comp hc
  strict := by
    filter_upwards [X.ae_strict_orderedHermitianEigenvalues hSimple, X.ae_positive_spectralCoordinates hPD]
      with w hs hp
    exact fun t => ⟨hs t, hp t⟩
  initial := X.matrix_initial.mono fun _ h => congrArg orderedHermitianEigenvalues h
  equation := by
    filter_upwards [X.eigenvalueSDE_original_drivers hSimple,
      X.spectralBrownian_integral_substitution hPD hSimple] with w hOrig hSub
    intro T i
    have h := hOrig T i
    change orderedHermitianEigenvalues (X.matrix T w) i =
      orderedHermitianEigenvalues H₀ i +
        (∫ r in Ioc (0:ℝ) (T:ℝ), unscaledInteractingDrift η
          (orderedHermitianEigenvalues (X.matrix r.toNNReal w)) i) +
        ∑ u, X.spectralOriginalNoiseIntegral hSimple i u T w at h
    rw [← hSub T i] at h
    exact h

private theorem strictParticleSolution_cast_X {D : SourceBrownianBasis N Ω P} {η : ℝ}
    {x y : strictPositiveFiniteChamber N} (h : x = y) (S : StrictParticleSolution D η x) :
    (show StrictParticleSolution D η y from h ▸ S).X = S.X := by
  subst y
  rfl

/-- In the strictly positive simple chamber, the finite spectral kernels
are realized by the actual weak solution of the source particle SDE. -/
theorem exists_strictParticleSolution_realizing_finiteMatrixEigenvalueSemigroup
    (η : ℝ) (x : strictPositiveFiniteChamber N) :
    let m := Fintype.card (MatrixDriver N)
    let P := faithfulBrownianMeasure m
    let y : WFin N := ⟨x.val, x.property.1.antitone, fun i => (x.property.2 i).le⟩
    ∃ D : SourceBrownianBasis N (FaithfulBrownianSpace m) P,
      iIndepFun (fun i w t => D.B i t w) P ∧
      ∃ S : StrictParticleSolution D η x,
        ∀ t : ℝ≥0, ((finiteMatrixEigenvalueSemigroup η N).kernel t y).map
            (Subtype.val : WFin N → Fin N → ℝ) = P.map (S.X t) := by
  dsimp only
  let y : WFin N := ⟨x.val, x.property.1.antitone, fun i => (x.property.2 i).le⟩
  let H₀ : PositiveHermitian N := positiveHermitianDiagonal y
  obtain ⟨M⟩ := exists_matrixSDESolution (matrixNaturalBrownianBasis N) η H₀.val
  have hinit : orderedHermitianEigenvalues H₀.val = x.val :=
    orderedHermitianEigenvalues_diagonal x.val x.property.1.antitone
  have hPD : (H₀.val : ComplexMatrix N).PosDef :=
    (posDef_iff_orderedHermitianEigenvalues_pos H₀.val).mpr (hinit.symm ▸ x.property.2)
  have hSimple : StrictAnti (orderedHermitianEigenvalues H₀.val) := hinit.symm ▸ x.property.1
  let D := M.spectralBrownianBasis hPD hSimple
  have hInd : iIndepFun (fun i w t => D.B i t w) (faithfulBrownianMeasure _) :=
    (M.spectralBrownian_family hPD hSimple).2.2
  let S := M.asStrictParticleSolution hPD hSimple
  let z : strictPositiveFiniteChamber N :=
    ⟨orderedHermitianEigenvalues H₀.val, hSimple, (posDef_iff_orderedHermitianEigenvalues_pos _).mp hPD⟩
  have heq : z = x := Subtype.ext hinit
  refine ⟨D, hInd, heq ▸ S, fun t => ?_⟩
  have hterm := finiteMatrixEigenvalueSemigroup_eq_terminal η H₀ M t
  rw [show positiveHermitianEigenvalues H₀ = y from positiveHermitianEigenvalues_diagonal y] at hterm
  simp only [strictParticleSolution_cast_X heq S]
  exact hterm

private noncomputable def strictParticleInteriorSize (x : Fin N → ℝ) : ℝ :=
  descendingVandermonde x * ∏ i, max (x i) 0

private theorem continuous_strictParticleInteriorSize :
    Continuous (strictParticleInteriorSize (N := N)) :=
  contDiff_descendingVandermonde.continuous.mul
    (continuous_finsetProd _ fun i _ => (continuous_apply i).max continuous_const)

private theorem strictParticleInteriorSize_pos {x : Fin N → ℝ}
    (hx : x ∈ strictPositiveFiniteChamber N) : 0 < strictParticleInteriorSize x :=
  mul_pos (descendingVandermonde_pos hx.1)
    (Finset.prod_pos fun i _ => (hx.2 i).trans_le (le_max_left _ _))

private noncomputable def compactStrictParticleSet (N n : ℕ) : Set (Fin N → ℝ) :=
  Metric.closedBall 0 (n:ℝ) ∩ {x | Antitone x} ∩
    {x | 1 / ((n:ℝ)+1) ≤ strictParticleInteriorSize x}

private theorem isCompact_compactStrictParticleSet (N n : ℕ) :
    IsCompact (compactStrictParticleSet N n) := by
  have hc : IsClosed {x : Fin N → ℝ | Antitone x} := by
    rw [show {x : Fin N → ℝ | Antitone x} = ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i ≤ j,
      {x : Fin N → ℝ | x j ≤ x i} by ext x; simp [Antitone]]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply j) (continuous_apply i)
  exact ((isCompact_closedBall _ _).inter_right hc).inter_right
    (isClosed_le continuous_const continuous_strictParticleInteriorSize)

private theorem compactStrictParticleSet_subset (N n : ℕ) :
    compactStrictParticleSet N n ⊆ strictPositiveFiniteChamber N := by
  intro x hx
  have hp : 0 < strictParticleInteriorSize x := lt_of_lt_of_le (by positivity) hx.2
  have hprod : 0 ≤ ∏ i, max (x i) 0 := Finset.prod_nonneg fun i _ => le_max_right _ _
  have hV : 0 < descendingVandermonde x := by
    by_contra! hv
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg hv hprod)
  have hinj : Function.Injective x := by
    by_contra hnot
    exact hV.ne' (descendingVandermonde_eq_zero_of_not_injective x hnot)
  refine ⟨hx.1.2.strictAnti_of_injective hinj, fun i => ?_⟩
  by_contra! hi
  have hz : (∏ j, max (x j) 0) = 0 :=
    Finset.prod_eq_zero (mem_univ i) (max_eq_right hi)
  exact hp.ne' (by simp [strictParticleInteriorSize, hz])

private theorem compactStrictParticleSet_exhausts {K : Set (Fin N → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ strictPositiveFiniteChamber N) :
    ∃ n : ℕ, K ⊆ compactStrictParticleSet N n := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn :
    ContinuousOn (id : (Fin N → ℝ) → Fin N → ℝ) K)
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le' continuous_strictParticleInteriorSize.continuousOn
    (fun x hx => strictParticleInteriorSize_pos (hKU hx))
  let n : ℕ := ⌈max R (1 / δ)⌉₊
  have hnR : R ≤ (n:ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hnδ : 1 / δ ≤ (n:ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hbound : 1 / ((n:ℝ)+1) ≤ δ := by
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    linarith [(div_le_iff₀ hδ).mp hnδ]
  refine ⟨n, fun x hx => ⟨⟨?_, (hKU hx).1.antitone⟩, hbound.trans (hδK x hx)⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hR x hx).trans hnR

/-- Pathwise uniqueness on the same particle Brownian space, within the
class of continuous solutions staying in the strict positive chamber. -/
theorem StrictParticleSolution.pathwise_unique {D : SourceBrownianBasis N Ω P}
    {η : ℝ} {x : strictPositiveFiniteChamber N} (X Y : StrictParticleSolution D η x) :
    ∀ᵐ w ∂P, ∀ t, X.X t w = Y.X t w := by
  have hEq (S : StrictParticleSolution D η x) :
      ∀ᵐ w ∂P, ∀ T : ℝ≥0, ∀ i : Fin N, S.X T w i - S.X 0 w i -
          (∫ r in Ioc (0:ℝ) (T:ℝ), unscaledInteractingDrift η (S.X r.toNNReal w) i) =
          unscaledParticleLocalIto D S.X S.adapted S.continuous i T w := by
    filter_upwards [S.initial, S.equation] with w h₀ hw
    intro T i
    change S.X 0 w = x.val at h₀
    rw [h₀]
    linarith only [hw T i]
  have h₀ := X.initial.trans Y.initial.symm
  have hEach (n : ℕ) := unscaledParticle_pathwise_unique_on_compact_prefix D η
    (isCompact_compactStrictParticleSet N n) (compactStrictParticleSet_subset N n) X.X Y.X
    X.adapted Y.adapted X.continuous Y.continuous h₀
    ((hEq X).mono fun _ hw T _ => hw T) ((hEq Y).mono fun _ hw T _ => hw T)
  filter_upwards [X.strict, Y.strict, X.continuous, Y.continuous, ae_all_iff.mpr hEach]
    with w hx hy hxc hyc hUniq
  intro T
  let K := (fun t => X.X t w) '' Icc (0:ℝ≥0) T ∪ (fun t => Y.X t w) '' Icc (0:ℝ≥0) T
  have hK : IsCompact K := (isCompact_Icc.image hxc).union (isCompact_Icc.image hyc)
  have hKU : K ⊆ strictPositiveFiniteChamber N := by
    rintro z (⟨t,_,rfl⟩ | ⟨t,_,rfl⟩)
    · exact hx t
    · exact hy t
  obtain ⟨n,hn⟩ := compactStrictParticleSet_exhausts hK hKU
  exact hUniq n T (fun s hs => ⟨hn (Or.inl (mem_image_of_mem _ ⟨bot_le,hs⟩)),
    hn (Or.inr (mem_image_of_mem _ ⟨bot_le,hs⟩))⟩) T le_rfl

end ISDE.Finite
