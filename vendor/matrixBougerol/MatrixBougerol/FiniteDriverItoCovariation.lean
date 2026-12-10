module

public import MatrixBougerol.SameDriverItoCovariation
public import LaguerreEvolution.Internal.UniformTimeWeightSum









@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal MatrixBougerol.SameDriverItoCovariation

namespace MatrixBougerol.FiniteDriverItoCovariation

/-- Pairwise increment error, with a diagonal-only covariance compensator. -/
noncomputable def weightedDriverPairError {ι Ω : Type*} [DecidableEq ι]
    (M N K H : ι → ℝ≥0 → Ω → ℝ) (a b : ι) (t : ℕ → ℝ≥0)
    (ξ : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range m, ξ i ω *
    ((M a (t (i + 1)) ω - M a (t i) ω) * (N b (t (i + 1)) ω - N b (t i) ω) -
      if a = b then K a (t i) ω * H b (t i) ω * ((t (i + 1) : ℝ) - t i) else 0)

lemma weightedDriverPairError_diag {ι Ω : Type*} [DecidableEq ι]
    (M N K H : ι → ℝ≥0 → Ω → ℝ) (a : ι) (t : ℕ → ℝ≥0)
    (ξ : ℕ → Ω → ℝ) (m : ℕ) :
    weightedDriverPairError M N K H a a t ξ m =
      weightedSameDriverCovariationError (M a) (N a) (K a) (H a) t ξ m := by
  funext ω
  simp [weightedDriverPairError, weightedSameDriverCovariationError]

lemma weightedDriverPairError_offDiag {ι Ω : Type*} [DecidableEq ι]
    (M N K H : ι → ℝ≥0 → Ω → ℝ) (a b : ι) (hab : a ≠ b) (t : ℕ → ℝ≥0)
    (ξ : ℕ → Ω → ℝ) (m : ℕ) :
    weightedDriverPairError M N K H a b t ξ m = fun ω =>
      ∑ i ∈ Finset.range m, ξ i ω *
        ((M a (t (i + 1)) ω - M a (t i) ω) * (N b (t (i + 1)) ω - N b (t i) ω)) := by
  funext ω
  simp only [weightedDriverPairError, ite_eq_right hab, sub_zero]

/-- Literal covariance error of the two finite sums of integral processes. -/
noncomputable def finiteDriverCovariationError {ι Ω : Type*} [Fintype ι]
    (M N K H : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0)
    (ξ : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range m, ξ i ω *
    (((∑ a, M a (t (i + 1)) ω) - ∑ a, M a (t i) ω) *
      ((∑ b, N b (t (i + 1)) ω) - ∑ b, N b (t i) ω) -
        (∑ a, K a (t i) ω * H a (t i) ω) * ((t (i + 1) : ℝ) - t i))

lemma finite_bilinear_compensator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b k h : ι → ℝ) (dt : ℝ) :
    (∑ i, a i) * (∑ j, b j) - (∑ i, k i * h i) * dt =
      ∑ i, ∑ j, (a i * b j - if i = j then k i * h j * dt else 0) := by
  simp [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma finiteDriverCovariationError_eq_sum_pairs {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (M N K H : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0)
    (ξ : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    finiteDriverCovariationError M N K H t ξ m ω =
      ∑ a, ∑ b, weightedDriverPairError M N K H a b t ξ m ω := by
  let e := fun i a b => ξ i ω *
    ((M a (t (i + 1)) ω - M a (t i) ω) * (N b (t (i + 1)) ω - N b (t i) ω) -
      if a = b then K a (t i) ω * H b (t i) ω * ((t (i + 1) : ℝ) - t i) else 0)
  calc
    _ = ∑ i ∈ Finset.range m, ∑ a, ∑ b, e i a b := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [e]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        finite_bilinear_compensator, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
    _ = ∑ a, ∑ b, ∑ i ∈ Finset.range m, e i a b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = _ := rfl

variable {ι Ω : Type*} [DecidableEq ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
  (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : ∀ a, StronglyAdapted ℱ (B a))
  (hind : ∀ a s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
    IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
  (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap
      (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (ℱ s) P)
  (K H : ι → ℝ≥0 → Ω → ℝ)
  (hKa : ∀ a, StronglyAdapted ℱ (K a)) (hHa : ∀ a, StronglyAdapted ℱ (H a))
  (hKc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => K a t ω))
  (hHc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => H a t ω)) (CK CH : ι → ℝ≥0)
  (hKb : ∀ a, ∀ᵐ ω ∂P, ∀ t, ‖K a t ω‖ ≤ (CK a : ℝ))
  (hHb : ∀ a, ∀ᵐ ω ∂P, ∀ t, ‖H a t ω‖ ≤ (CH a : ℝ))
  (M N : ι → ℝ≥0 → Ω → ℝ)
  (hMI : ∀ a S, ∃ G : predictableL2Closure ℱ P,
    (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K a) S ∧
      M a S =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) G)
  (hNI : ∀ a S, ∃ G : predictableL2Closure ℱ P,
    (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (H a) S ∧
      N a S =ᵐ[P] itoTerminalIsometry (hB a).toIsPreBrownianReal ℱ (hBa a) (hind a) G)

include hB hBa hind hcross hjoint hKa hHa hKc hHc CK CH hKb hHb hMI hNI in
set_option backward.isDefEq.respectTransparency false in
/-- Diagonal pairs use same-driver covariance; distinct pairs use independence of drivers. -/
lemma bounded_driver_pair_covariation_limits (a b : ι) (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i)) (A : ℝ≥0)
    (hξb : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ (A : ℝ)) :
    (∀ n, Integrable
      (weightedDriverPairError M N K H a b (uniformItoTime T n) (ξ n) (n + 1)) P) ∧
    (Tendsto (fun n => ∫ ω,
      |weightedDriverPairError M N K H a b (uniformItoTime T n) (ξ n) (n + 1) ω| ∂P)
      atTop (nhds 0)) ∧
    TendstoInMeasure P
      (fun n => weightedDriverPairError M N K H a b (uniformItoTime T n) (ξ n) (n + 1))
      atTop (fun _ => 0) := by
  by_cases hab : a = b
  · subst b
    have h := bounded_same_driver_ito_covariation_limits (hB a) ℱ (hBa a) (hind a)
      (K a) (H a) (hKa a) (hHa a) (hKc a) (hHc a) (CK a) (CH a)
      (hKb a) (hHb a) (M a) (N a) (hMI a) (hNI a) T ξ hξ A hξb
    simpa only [weightedDriverPairError_diag] using h
  · have h := bounded_ito_weighted_cross_limits (hB a) (hB b) ℱ (hBa a) (hBa b)
      (hind a) (hind b) (hcross a b hab) (hjoint a b hab)
      (K a) (H b) (hKa a) (hHa b) (hKc a) (hHc b) (CK a) (CH b)
      (hKb a) (hHb b) (M a) (N b) (hMI a) (hNI b) T ξ hξ A hξb
    simp_rw [weightedDriverPairError_offDiag M N K H a b hab]
    refine ⟨?_, h⟩
    · intro n
      apply integrable_finsetSum
      intro i hi
      have hM2 (s) : MemLp (M a s) 2 P := by
        obtain ⟨G, _, hMG⟩ := hMI a s
        exact (Lp.memLp (itoTerminalIsometry (hB a).toIsPreBrownianReal
          ℱ (hBa a) (hind a) G)).ae_eq hMG.symm
      have hN2 (s) : MemLp (N b s) 2 P := by
        obtain ⟨G, _, hNG⟩ := hNI b s
        exact (Lp.memLp (itoTerminalIsometry (hB b).toIsPreBrownianReal
          ℱ (hBa b) (hind b) G)).ae_eq hNG.symm
      have hp : Integrable (fun ω =>
          (M a (uniformItoTime T n (i + 1)) ω - M a (uniformItoTime T n i) ω) *
            (N b (uniformItoTime T n (i + 1)) ω - N b (uniformItoTime T n i) ω)) P := by
        convert! ((hM2 _).sub (hM2 _)).integrable_mul ((hN2 _).sub (hN2 _)) using 1
      exact hp.bdd_mul ((hξ n i).mono (ℱ.le _)).aestronglyMeasurable (hξb n i)

variable [Fintype ι]

include hB hBa hind hcross hjoint hKa hHa hKc hHc CK CH hKb hHb hMI hNI in
set_option backward.isDefEq.respectTransparency false in
/-- Actual fixed-horizon covariance of finite sums of supplied scalar Itô integrals. -/
lemma bounded_finite_driver_ito_covariation_limits (T : ℝ≥0)
    (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i)) (A : ℝ≥0)
    (hξb : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ (A : ℝ)) :
    (∀ n, Integrable
      (finiteDriverCovariationError M N K H (uniformItoTime T n) (ξ n) (n + 1)) P) ∧
    (Tendsto (fun n => ∫ ω,
      |finiteDriverCovariationError M N K H (uniformItoTime T n) (ξ n) (n + 1) ω| ∂P)
      atTop (nhds 0)) ∧
    TendstoInMeasure P
      (fun n => finiteDriverCovariationError M N K H (uniformItoTime T n) (ξ n) (n + 1))
      atTop (fun _ => 0) := by
  let Q := fun n => finiteDriverCovariationError M N K H
    (uniformItoTime T n) (ξ n) (n + 1)
  let E := fun a b n => weightedDriverPairError M N K H a b
    (uniformItoTime T n) (ξ n) (n + 1)
  have hpair (a b) := bounded_driver_pair_covariation_limits hB ℱ hBa hind hcross hjoint
    K H hKa hHa hKc hHc CK CH hKb hHb M N hMI hNI a b T ξ hξ A hξb
  have hEInt (a b n) : Integrable (E a b n) P := (hpair a b).1 n
  have hQInt (n) : Integrable (Q n) P := by
    apply (integrable_finsetSum Finset.univ (fun a _ =>
      integrable_finsetSum Finset.univ (fun b _ => hEInt a b n))).congr
    exact Filter.Eventually.of_forall (fun ω =>
      (finiteDriverCovariationError_eq_sum_pairs M N K H
        (uniformItoTime T n) (ξ n) (n + 1) ω).symm)
  have hAbsInt (a n) : Integrable (fun ω => ∑ b, |E a b n ω|) P :=
    integrable_finsetSum Finset.univ (fun b _ => by
      simpa only [Real.norm_eq_abs] using (hEInt a b n).norm)
  have hlim : Tendsto (fun n => ∑ a, ∑ b, ∫ ω, |E a b n ω| ∂P)
      atTop (nhds 0) := by
    have h := tendsto_finsetSum Finset.univ (fun a _ =>
      tendsto_finsetSum Finset.univ (fun b _ => (hpair a b).2.1))
    simpa only [Finset.sum_const_zero] using h
  have hQAbs : Tendsto (fun n => ∫ ω, |Q n ω| ∂P) atTop (nhds 0) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hlim
    intro n
    calc
      _ ≤ ∫ ω, ∑ a, ∑ b, |E a b n ω| ∂P := by
        apply integral_mono_ae (by simpa only [Real.norm_eq_abs] using (hQInt n).norm)
          (integrable_finsetSum Finset.univ (fun a _ => hAbsInt a n))
        exact Filter.Eventually.of_forall fun ω => by
          change |Q n ω| ≤ ∑ a, ∑ b, |E a b n ω|
          rw [show Q n ω = ∑ a, ∑ b, E a b n ω from
            finiteDriverCovariationError_eq_sum_pairs M N K H
              (uniformItoTime T n) (ξ n) (n + 1) ω]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
            (fun a _ => Finset.abs_sum_le_sum_abs _ _))
      _ = _ := by
        rw [integral_finsetSum Finset.univ (fun a _ => hAbsInt a n)]
        apply Finset.sum_congr rfl
        intro a ha
        exact integral_finsetSum Finset.univ (fun b _ => by
          simpa only [Real.norm_eq_abs] using (hEInt a b n).norm)
  refine ⟨hQInt, hQAbs, ?_⟩
  exact real_tendstoInMeasure_of_mean_abs_tendsto Q (fun _ => 0)
    (fun n => by simpa only [sub_zero] using hQInt n) (by simpa only [sub_zero] using hQAbs)

include hB hBa hind hcross hjoint hKa hHa hKc hHc CK CH hKb hHb hMI hNI in
set_option backward.isDefEq.respectTransparency false in
/-- Unweighted finite-driver integral products converge to the integrated coefficient pairing. -/
lemma bounded_finite_driver_ito_covariation_tendstoInMeasure (T : ℝ≥0) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (n + 1),
      ((∑ a, M a (uniformItoTime T n (i + 1)) ω) - ∑ a, M a (uniformItoTime T n i) ω) *
      ((∑ b, N b (uniformItoTime T n (i + 1)) ω) - ∑ b, N b (uniformItoTime T n i) ω))
      atTop (fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ),
        ∑ a, K a s.toNNReal ω * H a s.toNNReal ω) := by
  let Q := fun n ω => ∑ i ∈ Finset.range (n + 1),
    ((∑ a, M a (uniformItoTime T n (i + 1)) ω) - ∑ a, M a (uniformItoTime T n i) ω) *
    ((∑ b, N b (uniformItoTime T n (i + 1)) ω) - ∑ b, N b (uniformItoTime T n i) ω)
  let E := fun n => finiteDriverCovariationError M N K H
    (uniformItoTime T n) (fun _ _ => 1) (n + 1)
  let ρ := fun t ω => ∑ a, K a t ω * H a t ω
  let V := fun n => uniformTimeWeightSum ρ T n
  let J := fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ), ρ s.toNNReal ω
  have hEConv : TendstoInMeasure P E atTop (fun _ => 0) :=
    (bounded_finite_driver_ito_covariation_limits hB ℱ hBa hind hcross hjoint
      K H hKa hHa hKc hHc CK CH hKb hHb M N hMI hNI T
      (fun _ _ _ => 1) (fun _ _ => stronglyMeasurable_const) 1
      (fun _ _ => Filter.Eventually.of_forall (fun _ => by norm_num))).2.2
  have hρc : ∀ᵐ ω ∂P, Continuous (fun t => ρ t ω) := by
    filter_upwards [ae_all_iff.mpr hKc, ae_all_iff.mpr hHc] with ω hKω hHω
    exact continuous_finsetSum Finset.univ (fun a _ => (hKω a).mul (hHω a))
  have hV : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (nhds (J ω)) :=
    uniformTimeWeightSum_tendsto_ae ρ T hρc
  have hEQ (n) (ω : Ω) : E n ω + V n ω = Q n ω := by
    dsimp only [E, V, Q, finiteDriverCovariationError, uniformTimeWeightSum, ρ]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hM2 (s) : MemLp (fun ω => ∑ a, M a s ω) 2 P := by
    apply memLp_finsetSum
    intro a ha
    obtain ⟨G, _, hMG⟩ := hMI a s
    exact (Lp.memLp (itoTerminalIsometry (hB a).toIsPreBrownianReal
      ℱ (hBa a) (hind a) G)).ae_eq hMG.symm
  have hN2 (s) : MemLp (fun ω => ∑ a, N a s ω) 2 P := by
    apply memLp_finsetSum
    intro a ha
    obtain ⟨G, _, hNG⟩ := hNI a s
    exact (Lp.memLp (itoTerminalIsometry (hB a).toIsPreBrownianReal
      ℱ (hBa a) (hind a) G)).ae_eq hNG.symm
  have hQInt (n) : Integrable (Q n) P := by
    apply integrable_finsetSum
    intro i hi
    convert! ((hM2 _).sub (hM2 _)).integrable_mul ((hN2 _).sub (hN2 _)) using 1
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hQInt n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hE⟩ := (hEConv.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hE, hV] with ω hEω hVω
  have h := hEω.add (hVω.comp (hns.comp hφ).tendsto_atTop)
  have hc := h.congr' (Filter.Eventually.of_forall (fun n => hEQ (ns (φ n)) ω))
  simpa only [Function.comp_def, zero_add] using hc

end MatrixBougerol.FiniteDriverItoCovariation
