module

public import MatrixBougerol.GeneralSDEInitialStabilitySource
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Sequences

/-! Weak continuity of actual finite-time SDE laws in a deterministic initial
state. No joint measurability of a chosen solution family is presumed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.GeneralSDEInitialStability MatrixBougerol.L2PicardMomentProfile

namespace MatrixBougerol.GeneralSDETransitionLaw

/-- Mean-square convergence of finite real vectors implies convergence in measure. -/
theorem vector_tendstoInMeasure_of_mean_square_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (n : ℕ)
    (F : ℕ → Ω → Fin n → ℝ) (G : Ω → Fin n → ℝ)
    (hF : ∀ k, MemLp (fun ω => F k ω-G ω) 2 P)
    (hlim : Tendsto (fun k => ∫ ω, ‖F k ω-G ω‖^2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P F atTop G := by
  have hp := real_tendstoInMeasure_of_mean_square_tendsto
    (fun k ω => ‖F k ω-G ω‖) (fun _ => 0)
    (fun k => by simpa only [sub_zero] using (hF k).norm)
    (by simpa only [sub_zero] using hlim)
  rw [tendstoInMeasure_iff_norm] at hp ⊢
  simpa only [sub_zero, Real.norm_eq_abs, abs_norm] using hp

/-- The actual fixed-time probability law of a process. -/
noncomputable def lawAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) :
    ProbabilityMeasure (Fin n → ℝ) := ⟨P.map (X T), inferInstance⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (n m : ℕ) (B : Fin m → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
  (hind : ∀ a s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
  (hcross : ∀ a c, a ≠ c → ∀ s t, s ≤ t →
    IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B c t ω - B c s ω) P)
  (hjoint : ∀ a c, a ≠ c → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
    (fun ω => (B a t ω - B a s ω, B c t ω - B c s ω)) inferInstance) (ℱ s) P)
  (b : (Fin n → ℝ) → Fin n → ℝ) (σ : (Fin n → ℝ) → Fin n → Fin m → ℝ)
  (Lb Lσ : ℝ≥0) (hb : ∀ i, LipschitzWith Lb (fun z => b z i))
  (hσ : ∀ i a, LipschitzWith Lσ (fun z => σ z i a))


include hcross hjoint hb

/-- For any actual solution family, its fixed-time laws depend weakly
continuously on the deterministic initial state. Only each individual
solution's adaptation, continuity and canonical SDE are inputs. -/
theorem continuous_lawAt_of_solution_family
    (X : (Fin n → ℝ) → ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : ∀ x, StronglyAdapted ℱ (X x))
    (hXc : ∀ x, ∀ᵐ ω ∂P, Continuous (fun t => X x t ω))
    (hXeq : ∀ x i T, (fun ω => X x T ω i) =ᵐ[P] fun ω => x i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X x r.toNNReal ω) i) +
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => σ (X x t ω) i a)
        (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hXa x t))
        ((hXc x).mono fun _ hc => (hσ i a).continuous.comp hc) T ω)
    (T : ℝ≥0) : Continuous (fun x => lawAt (P := P) (X x) T) := by
  apply continuous_iff_seqContinuous.mpr
  intro xs x hx
  have hmoment k := globally_lipschitz_solution_uniformL2 n m B hB ℱ hBa hind hcross hjoint
    b σ Lb Lσ hb hσ (xs k) (X (xs k)) (hXa _) (hXc _) (hXeq _)
  have hmomentx := globally_lipschitz_solution_uniformL2 n m B hB ℱ hBa hind hcross hjoint
    b σ Lb Lσ hb hσ x (X x) (hXa _) (hXc _) (hXeq _)
  have hbnd k := globally_lipschitz_initial_stability n m B hB ℱ hBa hind hcross hjoint
    b σ Lb Lσ hb hσ (xs k) x (X (xs k)) (X x) (hXa _) (hXa _) (hXc _) (hXc _)
    (hXeq _) (hXeq _) T T le_rfl
  have hnorm : Tendsto (fun k => ‖xs k-x‖^2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((hx.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))).norm.pow 2)
  have he : Tendsto (fun k => ∫ ω, ‖X (xs k) T ω-X x T ω‖^2 ∂P) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) hbnd
    simpa only [mul_zero, zero_mul] using
      (hnorm.const_mul (4*(n:ℝ))).mul_const
        (Real.exp (finiteDriverPicardRate n m 0 0 Lb Lσ T*T))
  have hp := vector_tendstoInMeasure_of_mean_square_tendsto n
    (fun k => X (xs k) T) (X x T)
    (fun k => ((hmoment k).1 T).sub (hmomentx.1 T)) he
  exact (hp.tendstoInDistribution (fun k =>
    ((hXa (xs k) T).mono (ℱ.le T)).measurable.aemeasurable)).tendsto

/-- Strong solutions for every deterministic start are constructed internally.
Their actual fixed-time probability laws are weakly continuous in the start. -/
theorem exists_continuous_solution_laws :
    ∃ X : (Fin n → ℝ) → ℝ≥0 → Ω → Fin n → ℝ,
    ∃ hXa : ∀ x, StronglyAdapted ℱ (X x),
    ∃ hXc : ∀ x, ∀ᵐ ω ∂P, Continuous (fun t => X x t ω),
      (∀ x i T, (fun ω => X x T ω i) =ᵐ[P] fun ω => x i +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X x r.toNNReal ω) i) +
        ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
          (fun t ω => σ (X x t ω) i a)
          (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hXa x t))
          ((hXc x).mono fun _ hc => (hσ i a).continuous.comp hc) T ω) ∧
      ∀ T, Continuous (fun x => lawAt (P := P) (X x) T) := by
  classical
  let Cb : ℝ≥0 := ‖b 0‖₊ + Lb
  let Cσ : ℝ≥0 := ‖σ 0‖₊ + Lσ
  have hbg z i : ‖b z i‖ ≤ (Cb : ℝ) * (1+‖z‖) := by
    apply (GeneralL2SDEUniqueness.lipschitz_linearGrowth_bound n (fun z => b z i) Lb (hb i) z).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change ‖b 0 i‖ + (Lb : ℝ) ≤ ‖b 0‖ + (Lb : ℝ)
    linarith only [norm_le_pi_norm (b 0) i]
  have hσg z i a : ‖σ z i a‖ ≤ (Cσ : ℝ) * (1+‖z‖) := by
    apply (GeneralL2SDEUniqueness.lipschitz_linearGrowth_bound n (fun z => σ z i a) Lσ (hσ i a) z).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change ‖σ 0 i a‖ + (Lσ : ℝ) ≤ ‖σ 0‖ + (Lσ : ℝ)
    linarith only [(norm_le_pi_norm (σ 0 i) a).trans (norm_le_pi_norm (σ 0) i)]
  have hex (x : Fin n → ℝ) : ∃ X : ℝ≥0 → Ω → Fin n → ℝ,
      ∃ hXa : StronglyAdapted ℱ X,
      ∃ hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
      ∀ i T, (fun ω => X T ω i) =ᵐ[P] fun ω => x i +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), b (X r.toNNReal ω) i) +
        ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
          (fun t ω => σ (X t ω) i a)
          (fun t => (hσ i a).continuous.comp_stronglyMeasurable (hXa t))
          (hXc.mono fun _ hc => (hσ i a).continuous.comp hc) T ω := by
    obtain ⟨X,hXa,hXc,J,_hX2,hX0,_hXcap,_hJ,hXI⟩ :=
      GeneralL2PicardSDE.exists_general_sde n m B hB ℱ hBa hind b σ Lb Lσ Cb Cσ
        hb hσ hbg hσg (fun _ => x) stronglyMeasurable_const (memLp_const _)
    refine ⟨X,hXa,hXc,fun i T => ?_⟩
    filter_upwards [hXI,hX0] with ω hx h0
    have he := hx T i
    have hi : X 0 ω i = x i := congrFun h0 i
    linarith only [he,hi]
  choose X hXa hXc hXeq using hex
  exact ⟨X,hXa,hXc,hXeq,fun T => continuous_lawAt_of_solution_family n m B hB ℱ hBa hind
    hcross hjoint b σ Lb Lσ hb hσ X hXa hXc hXeq T⟩

end MatrixBougerol.GeneralSDETransitionLaw
