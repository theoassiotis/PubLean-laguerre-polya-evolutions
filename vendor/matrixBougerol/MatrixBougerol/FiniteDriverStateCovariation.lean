module

public import LaguerreEvolution.Internal.BilinearDriftPerturbation
public import MatrixBougerol.FiniteDriverItoCovariation

/-!
Finite-variation drift does not change the covariation of finite-driver Itô
states. Drift mesh estimates are produced from pathwise interval integrability.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteDriverItoCovariation

namespace MatrixBougerol.FiniteDriverStateCovariation

/-- Analytic stability lemma: finite-variation mesh errors vanish in measure
when the two martingale squared-increment sums converge in measure. -/
lemma weighted_bilinear_perturbation_error_inMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (a b m p w : ℕ → ℕ → Ω → ℝ) (N : ℕ → ℕ)
    (C : ℝ≥0) (hw : ∀ᵐ ω ∂P, ∀ n i, i < N n → |w n i ω| ≤ (C : ℝ))
    (ha : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range (N n), a n i ω ^ 2)
      atTop (nhds 0))
    (hb : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ Finset.range (N n), b n i ω ^ 2)
      atTop (nhds 0)) (qm qp : Ω → ℝ)
    (hm : TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (N n), m n i ω ^ 2)
      atTop qm)
    (hp : TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (N n), p n i ω ^ 2)
      atTop qp)
    (hF : ∀ n, AEStronglyMeasurable (fun ω => ∑ i ∈ Finset.range (N n),
      w n i ω * ((a n i ω + m n i ω) * (b n i ω + p n i ω) -
        m n i ω * p n i ω)) P) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (N n),
      w n i ω * ((a n i ω + m n i ω) * (b n i ω + p n i ω) -
        m n i ω * p n i ω)) atTop (fun _ => 0) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hF).mpr
  intro ns hns
  obtain ⟨φ, hφ, hma⟩ := (hm.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hpa⟩ := (hp.comp (hns.comp hφ).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  filter_upwards [ha, hb, hw, hma, hpa] with ω haω hbω hwω hmω hpω
  exact weighted_bilinear_perturbation_tendsto
    (fun n i => a (ns (φ (ψ n))) i ω) (fun n i => b (ns (φ (ψ n))) i ω)
    (fun n i => m (ns (φ (ψ n))) i ω) (fun n i => p (ns (φ (ψ n))) i ω)
    (fun n i => w (ns (φ (ψ n))) i ω) (fun n => N (ns (φ (ψ n)))) C
    (fun n i hi => hwω _ i hi)
    (haω.comp (hns.comp (hφ.comp hψ)).tendsto_atTop)
    (hbω.comp (hns.comp (hφ.comp hψ)).tendsto_atTop)
    (qm ω) (qp ω) (hmω.comp hψ.tendsto_atTop) hpω

/-- The weighted difference between state and martingale covariation sums. -/
noncomputable def stateMartingaleCovariationError {Ω ι : Type*} [Fintype ι]
    (X Y : ℝ≥0 → Ω → ℝ) (M N : ι → ℝ≥0 → Ω → ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range m, ξ i ω *
    ((X (t (i + 1)) ω - X (t i) ω) * (Y (t (i + 1)) ω - Y (t i) ω) -
      ((∑ j, M j (t (i + 1)) ω) - ∑ j, M j (t i) ω) *
        ((∑ j, N j (t (i + 1)) ω) - ∑ j, N j (t i) ω))

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
  (hB : ∀ j, IsBrownianReal (B j) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : ∀ j, StronglyAdapted ℱ (B j))
  (hind : ∀ j s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ j k, j ≠ k → ∀ s t, s ≤ t →
    IndepFun (fun ω => B j t ω - B j s ω) (fun ω => B k t ω - B k s ω) P)
  (hjoint : ∀ j k, j ≠ k → ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap
      (fun ω => (B j t ω - B j s ω, B k t ω - B k s ω)) inferInstance) (ℱ s) P)
  (K H : ι → ℝ≥0 → Ω → ℝ)
  (hKa : ∀ j, StronglyAdapted ℱ (K j)) (hHa : ∀ j, StronglyAdapted ℱ (H j))
  (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
  (hHc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => H j t ω)) (CK CH : ι → ℝ≥0)
  (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (CK j : ℝ))
  (hHb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖H j t ω‖ ≤ (CH j : ℝ))
  (M N : ι → ℝ≥0 → Ω → ℝ)
  (hMI : ∀ j S, ∃ G : predictableL2Closure ℱ P,
    (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K j) S ∧
      M j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G)
  (hNI : ∀ j S, ∃ G : predictableL2Closure ℱ P,
    (G.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (H j) S ∧
      N j S =ᵐ[P] itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G)
  (X Y a b : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
  (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
  (hb : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t)
  (hXM : ∀ S, (fun ω => X S ω - X 0 ω -
    ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j, M j S ω)
  (hYN : ∀ S, (fun ω => Y S ω - Y 0 ω -
    ∫ r in Ioc (0 : ℝ) (S : ℝ), b r.toNNReal ω) =ᵐ[P] fun ω => ∑ j, N j S ω)

include hB hBa hind hcross hjoint hKa hHa hKc hHc CK CH hKb hHb hMI hNI
  hXa hYa ha hb hXM hYN in
/-- Locally time-integrable drift leaves finite-driver covariation unchanged. -/
lemma bounded_finite_driver_state_martingale_error_tendstoInMeasure
    (T : ℝ≥0) (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i)) (A : ℝ≥0)
    (hξb : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ (A : ℝ)) :
    TendstoInMeasure P
      (fun n => stateMartingaleCovariationError X Y M N
        (uniformItoTime T n) (ξ n) (n + 1)) atTop (fun _ => 0) := by
  let VA := fun t ω => timeIntegralPrimitive (fun r : ℝ => a r.toNNReal ω) t
  let VB := fun t ω => timeIntegralPrimitive (fun r : ℝ => b r.toNNReal ω) t
  let SM := fun t ω => ∑ j, M j t ω
  let SN := fun t ω => ∑ j, N j t ω
  let da := fun n i ω => VA (uniformItoTime T n (i + 1)) ω - VA (uniformItoTime T n i) ω
  let db := fun n i ω => VB (uniformItoTime T n (i + 1)) ω - VB (uniformItoTime T n i) ω
  let dm := fun n i ω => SM (uniformItoTime T n (i + 1)) ω - SM (uniformItoTime T n i) ω
  let dn := fun n i ω => SN (uniformItoTime T n (i + 1)) ω - SN (uniformItoTime T n i) ω
  let qm := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
    ∑ j, K j r.toNNReal ω * K j r.toNNReal ω
  let qn := fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
    ∑ j, H j r.toNNReal ω * H j r.toNNReal ω
  have hMM := bounded_finite_driver_ito_covariation_tendstoInMeasure hB ℱ hBa hind
    hcross hjoint K K hKa hKa hKc hKc CK CK hKb hKb M M hMI hMI T
  have hNN := bounded_finite_driver_ito_covariation_tendstoInMeasure hB ℱ hBa hind
    hcross hjoint H H hHa hHa hHc hHc CH CH hHb hHb N N hNI hNI T
  have hdm : TendstoInMeasure P
      (fun n ω => ∑ i ∈ Finset.range (n + 1), dm n i ω ^ 2) atTop qm := by
    simpa only [dm, SM, pow_two] using hMM
  have hdn : TendstoInMeasure P
      (fun n ω => ∑ i ∈ Finset.range (n + 1), dn n i ω ^ 2) atTop qn := by
    simpa only [dn, SN, pow_two] using hNN
  have hda : ∀ᵐ ω ∂P, Tendsto
      (fun n => ∑ i ∈ Finset.range (n + 1), da n i ω ^ 2) atTop (nhds 0) := by
    filter_upwards [ha] with ω haω
    exact timeIntegralPrimitive_uniform_quadratic_tendsto _ haω T
  have hdb : ∀ᵐ ω ∂P, Tendsto
      (fun n => ∑ i ∈ Finset.range (n + 1), db n i ω ^ 2) atTop (nhds 0) := by
    filter_upwards [hb] with ω hbω
    exact timeIntegralPrimitive_uniform_quadratic_tendsto _ hbω T
  have hnodesX : ∀ᵐ ω ∂P, ∀ n i,
      X (uniformItoTime T n i) ω - X 0 ω - VA (uniformItoTime T n i) ω =
        SM (uniformItoTime T n i) ω :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => hXM (uniformItoTime T n i)
  have hnodesY : ∀ᵐ ω ∂P, ∀ n i,
      Y (uniformItoTime T n i) ω - Y 0 ω - VB (uniformItoTime T n i) ω =
        SN (uniformItoTime T n i) ω :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => hYN (uniformItoTime T n i)
  have hincs : ∀ᵐ ω ∂P, ∀ n i,
      (X (uniformItoTime T n (i + 1)) ω - X (uniformItoTime T n i) ω = da n i ω + dm n i ω) ∧
      (Y (uniformItoTime T n (i + 1)) ω - Y (uniformItoTime T n i) ω = db n i ω + dn n i ω) := by
    filter_upwards [hnodesX, hnodesY] with ω hXω hYω
    intro n i
    constructor
    · dsimp only [da, dm]
      linarith only [hXω n (i + 1), hXω n i]
    · dsimp only [db, dn]
      linarith only [hYω n (i + 1), hYω n i]
  have hM2 (j t) : MemLp (M j t) 2 P := by
    obtain ⟨G, _, hMG⟩ := hMI j t
    exact (Lp.memLp (itoTerminalIsometry (hB j).toIsPreBrownianReal
      ℱ (hBa j) (hind j) G)).ae_eq hMG.symm
  have hN2 (j t) : MemLp (N j t) 2 P := by
    obtain ⟨G, _, hNG⟩ := hNI j t
    exact (Lp.memLp (itoTerminalIsometry (hB j).toIsPreBrownianReal
      ℱ (hBa j) (hind j) G)).ae_eq hNG.symm
  have hSM2 (t) : MemLp (SM t) 2 P := memLp_finsetSum _ (fun j _ => hM2 j t)
  have hSN2 (t) : MemLp (SN t) 2 P := memLp_finsetSum _ (fun j _ => hN2 j t)
  have hE (n) : AEStronglyMeasurable (stateMartingaleCovariationError X Y M N
      (uniformItoTime T n) (ξ n) (n + 1)) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i hi
    exact ((hξ n i).mono (ℱ.le _)).aestronglyMeasurable.mul
      (((((hXa _).mono (ℱ.le _)).aestronglyMeasurable.sub
        ((hXa _).mono (ℱ.le _)).aestronglyMeasurable).mul
        (((hYa _).mono (ℱ.le _)).aestronglyMeasurable.sub
          ((hYa _).mono (ℱ.le _)).aestronglyMeasurable)).sub
        (((hSM2 _).aestronglyMeasurable.sub (hSM2 _).aestronglyMeasurable).mul
          ((hSN2 _).aestronglyMeasurable.sub (hSN2 _).aestronglyMeasurable)))
  have hFeq (n) : stateMartingaleCovariationError X Y M N
      (uniformItoTime T n) (ξ n) (n + 1) =ᵐ[P]
      fun ω => ∑ i ∈ Finset.range (n + 1), ξ n i ω *
        ((da n i ω + dm n i ω) * (db n i ω + dn n i ω) - dm n i ω * dn n i ω) := by
    filter_upwards [hincs] with ω hω
    apply Finset.sum_congr rfl
    intro i hi
    rw [(hω n i).1, (hω n i).2]
  have hξall : ∀ᵐ ω ∂P, ∀ n i, i < n + 1 → |ξ n i ω| ≤ (A : ℝ) := by
    filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => hξb n i] with ω hω
    intro n i hi
    exact hω n i
  have hlim := weighted_bilinear_perturbation_error_inMeasure da db dm dn ξ
    (fun n => n + 1) A hξall hda hdb qm qn hdm hdn
    (fun n => (hE n).congr (hFeq n))
  exact TendstoInMeasure.congr_left (fun n => (hFeq n).symm) hlim

include hB hBa hind hcross hjoint hKa hHa hKc hHc CK CH hKb hHb hMI hNI
  hXa hYa ha hb hXM hYN in
/-- Unweighted state covariation converges to the integral of the shared-driver coefficient products. -/
lemma bounded_finite_driver_state_covariation_tendstoInMeasure (T : ℝ≥0) :
    TendstoInMeasure P
      (fun n ω => ∑ i ∈ Finset.range (n + 1),
        (X (uniformItoTime T n (i + 1)) ω - X (uniformItoTime T n i) ω) *
          (Y (uniformItoTime T n (i + 1)) ω - Y (uniformItoTime T n i) ω)) atTop
      (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∑ j, K j r.toNNReal ω * H j r.toNNReal ω) := by
  let E := fun n => stateMartingaleCovariationError X Y M N
    (uniformItoTime T n) (fun _ _ => 1) (n + 1)
  let Q := fun n ω => ∑ i ∈ Finset.range (n + 1),
    ((∑ j, M j (uniformItoTime T n (i + 1)) ω) - ∑ j, M j (uniformItoTime T n i) ω) *
      ((∑ j, N j (uniformItoTime T n (i + 1)) ω) - ∑ j, N j (uniformItoTime T n i) ω)
  let R := fun n ω => ∑ i ∈ Finset.range (n + 1),
    (X (uniformItoTime T n (i + 1)) ω - X (uniformItoTime T n i) ω) *
      (Y (uniformItoTime T n (i + 1)) ω - Y (uniformItoTime T n i) ω)
  have hE : TendstoInMeasure P E atTop (fun _ => 0) :=
    bounded_finite_driver_state_martingale_error_tendstoInMeasure hB ℱ hBa hind
      hcross hjoint K H hKa hHa hKc hHc CK CH hKb hHb M N hMI hNI
      X Y a b hXa hYa ha hb hXM hYN T (fun _ _ => 1)
      (fun _ _ => stronglyMeasurable_const) 1 (fun _ _ => by simp)
  have hQ : TendstoInMeasure P Q atTop (fun ω => ∫ r in Ioc (0 : ℝ) (T : ℝ),
      ∑ j, K j r.toNNReal ω * H j r.toNNReal ω) :=
    bounded_finite_driver_ito_covariation_tendstoInMeasure hB ℱ hBa hind
      hcross hjoint K H hKa hHa hKc hHc CK CH hKb hHb M N hMI hNI T
  have hR (n) : AEStronglyMeasurable (R n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i hi
    exact (((hXa _).mono (ℱ.le _)).aestronglyMeasurable.sub
      ((hXa _).mono (ℱ.le _)).aestronglyMeasurable).mul
      (((hYa _).mono (ℱ.le _)).aestronglyMeasurable.sub
        ((hYa _).mono (ℱ.le _)).aestronglyMeasurable)
  have hEq (n) (ω : Ω) : E n ω + Q n ω = R n ω := by
    simp only [E, Q, R, stateMartingaleCovariationError, one_mul,
      Finset.sum_sub_distrib, sub_add_cancel]
  apply (exists_seq_tendstoInMeasure_atTop_iff hR).mpr
  intro ns hns
  obtain ⟨φ, hφ, hEa⟩ := (hE.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hQa⟩ := (hQ.comp (hns.comp hφ).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  filter_upwards [hEa, hQa] with ω hEω hQω
  have hsum := (hEω.comp hψ.tendsto_atTop).add hQω
  simpa only [Function.comp_def, hEq, zero_add] using hsum

include hB hBa hind hcross hjoint hKa hHa hKc hHc CK CH hKb hHb hMI hNI
  hXa hYa ha hb hXM hYN in
/-- Bounded predictable weights preserve the compensated state covariation limit. -/
lemma bounded_finite_driver_weighted_state_covariation_error_tendstoInMeasure
    (T : ℝ≥0) (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ n i, StronglyMeasurable[ℱ (uniformItoTime T n i)] (ξ n i)) (A : ℝ≥0)
    (hξb : ∀ n i, ∀ᵐ ω ∂P, ‖ξ n i ω‖ ≤ (A : ℝ)) :
    TendstoInMeasure P
      (fun n ω => ∑ i ∈ Finset.range (n + 1), ξ n i ω *
        ((X (uniformItoTime T n (i + 1)) ω - X (uniformItoTime T n i) ω) *
          (Y (uniformItoTime T n (i + 1)) ω - Y (uniformItoTime T n i) ω) -
            (∑ j, K j (uniformItoTime T n i) ω * H j (uniformItoTime T n i) ω) *
              ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i)))
      atTop (fun _ => 0) := by
  let E := fun n => stateMartingaleCovariationError X Y M N
    (uniformItoTime T n) (ξ n) (n + 1)
  let Q := fun n => finiteDriverCovariationError M N K H
    (uniformItoTime T n) (ξ n) (n + 1)
  let R := fun n ω => ∑ i ∈ Finset.range (n + 1), ξ n i ω *
    ((X (uniformItoTime T n (i + 1)) ω - X (uniformItoTime T n i) ω) *
      (Y (uniformItoTime T n (i + 1)) ω - Y (uniformItoTime T n i) ω) -
        (∑ j, K j (uniformItoTime T n i) ω * H j (uniformItoTime T n i) ω) *
          ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i))
  have hE : TendstoInMeasure P E atTop (fun _ => 0) :=
    bounded_finite_driver_state_martingale_error_tendstoInMeasure hB ℱ hBa hind
      hcross hjoint K H hKa hHa hKc hHc CK CH hKb hHb M N hMI hNI
      X Y a b hXa hYa ha hb hXM hYN T ξ hξ A hξb
  have hQ : TendstoInMeasure P Q atTop (fun _ => 0) :=
    (bounded_finite_driver_ito_covariation_limits hB ℱ hBa hind
      hcross hjoint K H hKa hHa hKc hHc CK CH hKb hHb M N hMI hNI T ξ hξ A hξb).2.2
  have hR (n) : AEStronglyMeasurable (R n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i hi
    apply ((hξ n i).mono (ℱ.le _)).aestronglyMeasurable.mul
    apply AEStronglyMeasurable.sub
    · exact (((hXa _).mono (ℱ.le _)).aestronglyMeasurable.sub
        ((hXa _).mono (ℱ.le _)).aestronglyMeasurable).mul
        (((hYa _).mono (ℱ.le _)).aestronglyMeasurable.sub
          ((hYa _).mono (ℱ.le _)).aestronglyMeasurable)
    · apply AEStronglyMeasurable.mul_const
      apply Finset.aestronglyMeasurable_fun_sum
      intro j hj
      exact ((hKa j _).mono (ℱ.le _)).aestronglyMeasurable.mul
        ((hHa j _).mono (ℱ.le _)).aestronglyMeasurable
  have hEq (n) (ω : Ω) : E n ω + Q n ω = R n ω := by
    dsimp only [E, Q, R, stateMartingaleCovariationError, finiteDriverCovariationError]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  apply (exists_seq_tendstoInMeasure_atTop_iff hR).mpr
  intro ns hns
  obtain ⟨φ, hφ, hEa⟩ := (hE.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hQa⟩ := (hQ.comp (hns.comp hφ).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  filter_upwards [hEa, hQa] with ω hEω hQω
  have hsum := (hEω.comp hψ.tendsto_atTop).add hQω
  simpa only [Function.comp_def, hEq, zero_add] using hsum

end MatrixBougerol.FiniteDriverStateCovariation
