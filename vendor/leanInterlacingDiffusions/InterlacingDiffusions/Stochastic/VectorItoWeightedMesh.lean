module

public import InterlacingDiffusions.Stochastic.VectorItoFiniteVariation
import Mathlib.Tactic

/-! The spatial mesh limits in the reflected finite-variation Itô proof.
The weights are processes in their own right. The proof extracts the common
weighted-sum argument from `VectorItoFiniteVariation`, using the pinned Laguerre
Brownian quadratic, cross and finite-variation perturbation results. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

def spatialMeshIncrement {Ω ι : Type*} (X : ℝ≥0 → Ω → ι → ℝ)
    (T : ℝ≥0) (n k : ℕ) (ω : Ω) (i : ι) : ℝ :=
  X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i

def spatialLinearMesh {Ω ι : Type*} (X : ℝ≥0 → Ω → ι → ℝ)
    (L : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (i : ι) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), L i (uniformItoTime T n k) ω * spatialMeshIncrement X T n k ω i

def spatialBilinearMesh {Ω ι : Type*} (X : ℝ≥0 → Ω → ι → ℝ)
    (W : ι → ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (i j : ι) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), W i j (uniformItoTime T n k) ω *
    (spatialMeshIncrement X T n k ω i * spatialMeshIncrement X T n k ω j)

def spatialVariationIntegral {Ω ι : Type*} (a : ℝ≥0 → Ω → ι → ℝ)
    (L : ι → ℝ≥0 → Ω → ℝ) (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (T : ℝ≥0) (i : ι) (ω : Ω) : ℝ :=
  (∫ r in Ioc (0 : ℝ) (T : ℝ), L i r.toNNReal ω * a r.toNNReal ω i) +
    ((∫ t in Icc (0 : ℝ≥0) T, L i t ω ∂(kL i ω).measure) -
      (∫ t in Icc (0 : ℝ≥0) T, L i t ω ∂(kU i ω).measure))

def spatialQuadraticIntegral {Ω ι : Type*} (K : ℝ≥0 → Ω → ι → ℝ)
    (W : ι → ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (i : ι) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ) (T : ℝ), W i i r.toNNReal ω * K r.toNNReal ω i ^ 2

set_option backward.isDefEq.respectTransparency false in
theorem vectorIto_weighted_mesh_limits {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ i, StronglyAdapted ℱ (B i))
    (hind : ∀ i s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X a K : ℝ≥0 → Ω → ι → ℝ) (hXa : StronglyAdapted ℱ X)
    (ha : ∀ i, ∀ᵐ ω ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume s t)
    (hKa : ∀ i, StronglyAdapted ℱ (fun t ω => K t ω i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K t ω i)) (C : ι → ℝ≥0)
    (hKb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖K t ω i‖ ≤ (C i : ℝ))
    (kL kU : ι → Ω → StieltjesFunction ℝ≥0)
    (hkL : ∀ i, ∀ᵐ ω ∂P, Continuous (kL i ω))
    (hkU : ∀ i, ∀ᵐ ω ∂P, Continuous (kU i ω))
    (hXI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        (fun ω => X S ω i - X 0 ω i - (∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω i) - (kL i ω S - kU i ω S)) =ᵐ[P]
          itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H)
    (L : ι → ℝ≥0 → Ω → ℝ) (W : ι → ι → ℝ≥0 → Ω → ℝ)
    (hLa : ∀ i, StronglyAdapted ℱ (L i)) (hWa : ∀ i j, StronglyAdapted ℱ (W i j))
    (hLc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => L i t ω))
    (hWc : ∀ i j, ∀ᵐ ω ∂P, Continuous (fun t => W i j t ω))
    (C₁ C₂ : ℝ≥0)
    (hLb : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖L i t ω‖ ≤ (C₁ : ℝ))
    (hWb : ∀ i j, ∀ᵐ ω ∂P, ∀ t, ‖W i j t ω‖ ≤ (C₂ : ℝ))
    (T : ℝ≥0) :
    ∃ H : ι → predictableL2Closure ℱ P,
      (∀ i, ((H i).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => L i t ω * K t ω i) T) ∧
      TendstoInMeasure P (fun n ω => ∑ i, spatialLinearMesh X L T i n ω) atTop
        (fun ω => ∑ i, (itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H i) ω +
          spatialVariationIntegral a L kL kU T i ω)) ∧
      TendstoInMeasure P (fun n ω => ∑ i, ∑ j, spatialBilinearMesh X W T i j n ω) atTop
        (fun ω => ∑ i, spatialQuadraticIntegral K W T i ω) ∧
      TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1), ∑ i,
        (spatialMeshIncrement X T n k ω i)^2) atTop
        (fun ω => ∑ i, ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω i ^ 2) := by
  classical
  let A : ι → ℝ≥0 → Ω → ℝ := fun i t ω => timeIntegralPrimitive (fun r : ℝ => a r.toNNReal ω i) t + (kL i ω t - kU i ω t)
  let M : ι → ℝ≥0 → Ω → ℝ := fun i t ω => X t ω i - X 0 ω i - A i t ω
  have hMI : ∀ i S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (fun t ω => K t ω i) S ∧
        M i S =ᵐ[P] itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) H := by
    intro i S
    obtain ⟨H, hH, hM⟩ := hXI i S
    refine ⟨H, hH, ?_⟩
    simpa only [M, A, timeIntegralPrimitive, sub_add_eq_sub_sub] using hM
  have hXi (i) : StronglyAdapted ℱ (fun t ω => X t ω i) := fun t =>
    (continuous_apply i).comp_stronglyMeasurable (hXa t)
  let S := fun i n ω => spatialLinearMesh X L T i n ω
  have hSi (i) := bounded_ito_fv_process_weighted_sum_tendsto (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i)
    (fun t ω => X t ω i) (fun t ω => a t ω i) (L i) (fun t ω => K t ω i)
    (hXi i) (ha i) (hLa i) (hKa i) (hLc i) (hKc i) C₁ (C i) T (hLb i) (hKb i) (kL i) (kU i) (hkL i) (hkU i) (hXI i)
  choose H hH hS using hSi
  let I := fun i => itoTerminalIsometry (hB i).toIsPreBrownianReal ℱ (hBa i) (hind i) (H i)
  let D := fun i ω => spatialVariationIntegral a L kL kU T i ω
  let Z := fun i ω => spatialQuadraticIntegral K W T i ω
  have hXm (i t) : StronglyMeasurable (fun ω => X t ω i) := (hXi i t).mono (ℱ.le t)
  have hSm (i n) : StronglyMeasurable (S i n) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact ((hLa i _).mono (ℱ.le _)).mul ((hXm i _).sub (hXm i _))
  have hST := finite_sum_tendstoInMeasure Finset.univ S (fun i ω => I i ω + D i ω)
    (fun i _ n => (hSm i n).aestronglyMeasurable) (fun i _ => by simpa only [S, D, I, spatialLinearMesh, spatialMeshIncrement, spatialVariationIntegral, add_assoc] using hS i)
  let da : ι → ℕ → ℕ → Ω → ℝ := fun i n k ω => A i (uniformItoTime T n (k + 1)) ω - A i (uniformItoTime T n k) ω
  let dm : ι → ℕ → ℕ → Ω → ℝ := fun i n k ω => M i (uniformItoTime T n (k + 1)) ω - M i (uniformItoTime T n k) ω
  have hinc (i n k ω) : da i n k ω + dm i n k ω =
      X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i := by
    dsimp only [da, dm, M]
    ring
  let V := fun i ω => ∫ r in Ioc (0 : ℝ) (T : ℝ), K r.toNNReal ω i ^ 2
  have hQM (i) : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1), dm i n k ω ^ 2) atTop (V i) :=
    bounded_ito_quadratic_variation_of_terminal (hB i) ℱ (hBa i) (hind i)
      (fun t ω => K t ω i) (hKa i) (hKc i) (C i) (hKb i) (M i) (hMI i) T
  have hQA (i) : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), da i n k ω ^ 2) atTop (nhds 0) :=
    by
      filter_upwards [ha i, hkL i, hkU i] with ω haω hkLω hkUω
      exact timePrimitive_add_stieltjesNet_uniformIto_square_tendsto
        (fun r : ℝ => a r.toNNReal ω i) haω (kL i ω) (kU i ω) hkLω hkUω T
  let Q := fun i j n ω => spatialBilinearMesh X W T i j n ω
  have hQm (i j n) : StronglyMeasurable (Q i j n) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact ((hWa i j _).mono (ℱ.le _)).mul (((hXm i _).sub (hXm i _)).mul ((hXm j _).sub (hXm j _)))
  have hQref (i j) : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (n + 1),
      W i j (uniformItoTime T n k) ω * (dm i n k ω * dm j n k ω)) atTop (fun ω => if j = i then Z i ω else 0) := by
    by_cases heq : j = i
    · subst j
      simpa only [ite_true, Z, spatialQuadraticIntegral, dm, pow_two] using bounded_ito_weighted_quadratic_tendsto (hB i) ℱ (hBa i) (hind i)
        (W i i) (fun t ω => K t ω i) (hWa i i) (hKa i) (hWc i i) (hKc i) C₂ (C i) T
        (hWb i i) (hKb i) (M i) (hMI i)
    · simpa only [heq, ite_false] using (bounded_ito_weighted_cross_limits (hB i) (hB j) ℱ (hBa i) (hBa j)
        (hind i) (hind j) (hcross i j (Ne.symm heq)) (hjoint i j (Ne.symm heq))
        (fun t ω => K t ω i) (fun t ω => K t ω j) (hKa i) (hKa j) (hKc i) (hKc j)
        (C i) (C j) (hKb i) (hKb j) (M i) (M j) (hMI i) (hMI j) T
        (fun n k => W i j (uniformItoTime T n k)) (fun _ _ => hWa i j _) C₂
        (fun _ _ => (hWb i j).mono fun _ hb => hb _)).2
  have hQij (i j) : TendstoInMeasure P (Q i j) atTop (fun ω => if j = i then Z i ω else 0) := by
    have ht := weighted_bilinear_perturbation_inMeasure (da i) (da j) (dm i) (dm j)
      (fun n k => W i j (uniformItoTime T n k)) (fun n => n + 1) C₂
      ((hWb i j).mono fun ω hb n k _ => by simpa only [Real.norm_eq_abs] using hb (uniformItoTime T n k))
      (hQA i) (hQA j) (V i) (V j) (fun ω => if j = i then Z i ω else 0) (hQM i) (hQM j) (hQref i j)
      (fun n => by simpa only [Q, spatialBilinearMesh, spatialMeshIncrement, hinc] using (hQm i j n).aestronglyMeasurable)
    simpa only [Q, spatialBilinearMesh, spatialMeshIncrement, hinc] using ht
  let QR := fun i n ω => ∑ j, Q i j n ω
  have hQRm (i n) : StronglyMeasurable (QR i n) :=
    Finset.stronglyMeasurable_fun_sum _ (fun j _ => hQm i j n)
  have hQR (i) : TendstoInMeasure P (QR i) atTop (Z i) := by
    have h := finite_sum_tendstoInMeasure Finset.univ (Q i) (fun j ω => if j = i then Z i ω else 0)
      (fun j _ n => (hQm i j n).aestronglyMeasurable) (fun j _ => hQij i j)
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  have hQT := finite_sum_tendstoInMeasure Finset.univ QR Z
    (fun i _ n => (hQRm i n).aestronglyMeasurable) (fun i _ => hQR i)
  let QState := fun i n ω => brownianQuadraticSum (fun t ω => X t ω i)
    (uniformItoTime T n) (n + 1) ω
  have hQi (i) : TendstoInMeasure P (QState i) atTop (V i) :=
    bounded_ito_fv_process_quadratic_tendsto (hB i) ℱ (hBa i) (hind i)
      (fun t ω => X t ω i) (fun t ω => a t ω i) (fun t ω => K t ω i)
      (hXi i) (ha i) (hKa i) (hKc i) (C i) (hKb i) (kL i) (kU i) (hkL i) (hkU i) (hXI i) T
  have hQm (i n) : AEStronglyMeasurable (QState i n) P := by
    apply StronglyMeasurable.aestronglyMeasurable
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact (((continuous_apply i).comp_stronglyMeasurable ((hXa _).mono (ℱ.le _))).sub
      ((continuous_apply i).comp_stronglyMeasurable ((hXa _).mono (ℱ.le _)))).pow 2
  have hQ := finite_sum_tendstoInMeasure Finset.univ QState V (fun i _ n => hQm i n) (fun i _ => hQi i)
  rw [show (fun n ω => ∑ i, QState i n ω) = (fun n ω => ∑ k ∈ Finset.range (n + 1), ∑ i,
      (spatialMeshIncrement X T n k ω i)^2) from by
    funext n ω
    exact Finset.sum_comm] at hQ
  exact ⟨H, hH, hST, hQT, hQ⟩

end InterlacingDiffusions.Stochastic
