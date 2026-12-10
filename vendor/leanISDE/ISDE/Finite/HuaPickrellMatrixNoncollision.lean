import ISDE.Finite.HuaPickrellMatrixIto
import ISDE.Finite.HuaPickrellMatrixBarrier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import LaguerreEvolution.Internal.JacobiClosedGapExit

/-! Persistence of simple spectra for the actual matrix Hua–Pickrell
diffusion, by the logarithmic Vandermonde and bounded closed exits. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ISDE.Finite

open LaguerreGeneral.Internal

section LogBarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A locally C² real test on an open set of a finite-dimensional real
space admits a global compactly supported C² cutoff near any compact subset. -/
theorem exists_compactlySupported_contDiff_cutoff {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (F : E → ℝ)
    (hF : ∀ x ∈ U, ContDiffAt ℝ 2 F x) :
    ∃ f : E → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] F := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn :
    ContinuousOn (id : E → E) K)
  let O := U ∩ Metric.ball 0 (R + 1)
  have hO : IsOpen O := hU.inter Metric.isOpen_ball
  have hKO : K ⊆ O := by
    intro x hx
    refine ⟨hKU hx, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (hR x hx).trans_lt (lt_add_one R)
  obtain ⟨D, hDo, hKD, hDO⟩ := hK.exists_isOpen_closure_subset (hO.mem_nhdsSet.mpr hKO)
  obtain ⟨W, hWo, hKW, hWD⟩ := hK.exists_isOpen_closure_subset (hDo.mem_nhdsSet.mpr hKD)
  obtain ⟨ψ, hψ, _, hψsupp, hψone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 2) hDo (isClosed_closure (s := W)) hWD
  let f := fun x => ψ x * F x
  have hψtop : tsupport ψ = closure D := by
    change closure (Function.support ψ) = closure D
    rw [hψsupp]
  refine ⟨f, ?_, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ closure D
    · exact hψ.contDiffAt.mul (hF x (hDO hx).1)
    · have hzero : ψ =ᶠ[𝓝 x] (fun _ => 0) :=
        notMem_tsupport_iff_eventuallyEq.mp (hψtop ▸ hx)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp only [f, hy, zero_mul]
  · have hfS : tsupport f ⊆ tsupport ψ := tsupport_mul_subset_left
    apply (isCompact_closedBall (0 : E) (R + 1)).of_isClosed_subset isClosed_closure
    intro x hx
    have hxD : x ∈ closure D := hψtop ▸ hfS hx
    exact Metric.ball_subset_closedBall (hDO hxD).2
  · intro x hx
    filter_upwards [hWo.mem_nhds (hKW hx)] with y hy
    simp only [f, (hψone y).mp (subset_closure hy), one_mul]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → E)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (x₀ : E) (hX0 : X 0 =ᵐ[P] fun _ => x₀)
    (V : E → ℝ) (hV : Continuous V)
    (G : (E → ℝ) → E → ℝ) (c : ℝ)
    (hLog : ∀ x, 0 < V x → ContDiffAt ℝ 2 (Real.log ∘ V) x)
    (hG : ∀ f, ContDiff ℝ 2 f → Continuous (G f))
    (hGerm : ∀ {f g x}, f =ᶠ[𝓝 x] g → G f x = G g x)
    (hLower : ∀ x, 0 < V x → c ≤ G (Real.log ∘ V) x)
    (hStopped : ∀ (f : E → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
      ∀ (g : ℝ≥0 → Ω → ℝ), StronglyAdapted ℱ g → (∀ᵐ ω ∂P, Continuous (fun t => g t ω)) →
      ∀ (T : ℝ≥0), ∃ J : Ω → ℝ, Integrable J P ∧ (∫ ω, J ω ∂P) = 0 ∧
        ∀ᵐ ω ∂P, f (X (boundedClosedExitTime g T ω) ω) - f (X 0 ω) = J ω +
          ∫ r in Ioc (0 : ℝ) (boundedClosedExitTime g T ω : ℝ), G f (X r.toNNReal ω))

private noncomputable def barrierContactEvent (T : ℝ≥0) (R ε : ℝ) : Set Ω :=
  closedPrefixEvent (fun t ω => V (X t ω) - ε) T \
    closedPrefixEvent (fun t ω => R - ‖X t ω‖) T

set_option maxHeartbeats 1300000 in
include hXa hXc hX0 hV hLog hG hGerm hLower hStopped in
private theorem barrierContact_probability_bound (T : ℝ≥0) (R ε C : ℝ) (hε : 0 < ε)
    (hR0 : ‖x₀‖ ≤ R) (hε0 : ε ≤ V x₀)
    (hC : ∀ x, ‖x‖ ≤ R → 0 < V x → Real.log (V x) ≤ C) :
    P.real (barrierContactEvent X V T R ε) * (C - Real.log ε) ≤
      C - Real.log (V x₀) + |c| * (T : ℝ) := by
  let K : Set E := Metric.closedBall 0 R ∩ {x | ε ≤ V x}
  have hx₀ : x₀ ∈ K := ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hR0, hε0⟩
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hV)
  obtain ⟨f, hf, hfs, hfK⟩ := exists_compactlySupported_contDiff_cutoff
    (isOpen_lt continuous_const hV) hK (fun _ hx => hε.trans_le hx.2) (Real.log ∘ V) hLog
  let a (t : ℝ≥0) (ω : Ω) := V (X t ω) - ε
  let b (t : ℝ≥0) (ω : Ω) := R - ‖X t ω‖
  let g (t : ℝ≥0) (ω : Ω) := min (b t ω) (a t ω)
  have ha : StronglyAdapted ℱ a := fun t =>
    (hV.sub continuous_const).comp_stronglyMeasurable (hXa t)
  have hb : StronglyAdapted ℱ b := fun t =>
    (continuous_const.sub continuous_norm).comp_stronglyMeasurable (hXa t)
  have hga : StronglyAdapted ℱ g := fun t =>
    (continuous_fst.min continuous_snd : Continuous (fun p : ℝ × ℝ => min p.1 p.2)).comp_stronglyMeasurable
      ((hb t).prodMk (ha t))
  have hac : ∀ᵐ ω ∂P, Continuous (fun t => a t ω) :=
    hXc.mono fun _ hc => (hV.comp hc).sub continuous_const
  have hbc : ∀ᵐ ω ∂P, Continuous (fun t => b t ω) :=
    hXc.mono fun _ hc => continuous_const.sub hc.norm
  have hgc : ∀ᵐ ω ∂P, Continuous (fun t => g t ω) := by
    filter_upwards [hac, hbc] with ω hA hB
    exact hB.min hA
  let ρ := boundedClosedExitTime g T
  let A := barrierContactEvent X V T R ε
  have hAm : MeasurableSet A :=
    ((ℱ.le T) _ (closedPrefixEvent_measurable ℱ a ha T)).diff
      ((ℱ.le T) _ (closedPrefixEvent_measurable ℱ b hb T))
  have hCap : ∀ᵐ ω ∂P, ∀ t ≤ ρ ω, X t ω ∈ K := by
    filter_upwards [hX0, hgc] with ω h0 hc t ht
    have h0' : 0 ≤ g 0 ω := by
      change 0 ≤ min (R - ‖X 0 ω‖) (V (X 0 ω) - ε)
      rw [h0]
      exact le_min (sub_nonneg.mpr hR0) (sub_nonneg.mpr hε0)
    have h := le_min_iff.mp (boundedClosedExitTime_nonneg_through g T ω hc h0' t ht)
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using sub_nonneg.mp h.1,
      sub_nonneg.mp h.2⟩
  obtain ⟨J, hJi, hJ0, hJ⟩ := hStopped f hf hfs g hga hgc T
  let d := Real.log (V x₀) - C - |c| * (T : ℝ)
  have hCompare : ∀ᵐ ω ∂P, d + J ω ≤ A.indicator (fun _ => Real.log ε - C) ω := by
    filter_upwards [hXc, hX0, hac, hbc, hgc, hCap, hJ]
      with ω hXω h0 hacω hbcω hgcω hcap hIto
    let F (r : ℝ) := G f (X r.toNNReal ω)
    have hFc : Continuous F := (hG f hf).comp (hXω.comp continuous_real_toNNReal)
    have hFd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (ρ ω : ℝ)) : -|c| ≤ F r := by
      have hrρ : r.toNNReal ≤ ρ ω := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hx := hcap _ hrρ
      change -|c| ≤ G f (X r.toNNReal ω)
      rw [hGerm (hfK _ hx)]
      exact (neg_abs_le _).trans (hLower _ (hε.trans_le hx.2))
    have hDrift : -|c| * (T : ℝ) ≤ ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), F r := by
      calc
        _ ≤ -|c| * (ρ ω : ℝ) :=
          mul_le_mul_of_nonpos_left (NNReal.coe_le_coe.mpr (boundedClosedExitTime_le g T ω))
            (neg_nonpos.mpr (abs_nonneg _))
        _ = ∫ _ in (0 : ℝ)..(ρ ω : ℝ), (-|c|) := by
          simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ r in (0 : ℝ)..(ρ ω : ℝ), F r :=
          intervalIntegral.integral_mono_on (ρ ω).coe_nonneg
            (continuous_const.intervalIntegrable _ _) (hFc.intervalIntegrable _ _) hFd
        _ = _ := intervalIntegral.integral_of_le (ρ ω).coe_nonneg
    have hL : d + J ω ≤ f (X (ρ ω) ω) - C := by
      change f (X (ρ ω) ω) - f (X 0 ω) = J ω + ∫ r in Ioc (0 : ℝ) (ρ ω : ℝ), F r at hIto
      rw [h0, (hfK x₀ hx₀).eq_of_nhds] at hIto
      dsimp only [Function.comp_apply] at hIto
      dsimp only [d]
      linarith only [hIto, hDrift]
    refine hL.trans ?_
    have hKω := hcap (ρ ω) le_rfl
    have hpω : 0 < V (X (ρ ω) ω) := hε.trans_le hKω.2
    rw [(hfK _ hKω).eq_of_nhds]
    change Real.log (V (X (ρ ω) ω)) - C ≤ _
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      obtain ⟨t, ht, haω⟩ := (closedPrefixEvent_iff a T ω hacω).mp hω.1
      have hg : ω ∈ closedPrefixEvent g T :=
        (closedPrefixEvent_iff g T ω hgcω).mpr ⟨t, ht, (min_le_right _ _).trans haω⟩
      have hAt := boundedClosedExitTime_contact_of_closedPrefixEvent g T ω hgcω hg
      have hbω : 0 < b (ρ ω) ω := lt_of_not_ge fun h =>
        hω.2 ((closedPrefixEvent_iff b T ω hbcω).mpr ⟨ρ ω, boundedClosedExitTime_le g T ω, h⟩)
      have haρ : a (ρ ω) ω ≤ 0 := le_of_not_gt fun h => (not_lt_of_ge hAt) (lt_min hbω h)
      exact sub_le_sub_right (Real.log_le_log hpω (sub_nonpos.mp haρ)) _
    · rw [Set.indicator_of_notMem hω]
      have hNorm : ‖X (ρ ω) ω‖ ≤ R :=
        by simpa only [Metric.mem_closedBall, dist_zero_right] using hKω.1
      exact sub_nonpos.mpr (hC _ hNorm hpω)
  have hI := integral_mono_ae ((integrable_const d).add hJi)
    ((integrable_const _).indicator hAm) hCompare
  simp only [Pi.add_apply] at hI
  rw [integral_add (integrable_const _) hJi, hJ0, integral_indicator_const _ hAm, smul_eq_mul] at hI
  simp only [integral_const, probReal_univ, one_smul, add_zero] at hI
  dsimp only [d] at hI
  linarith only [hI]

include hXa hXc hX0 hV hLog hG hGerm hLower hStopped in
private theorem barrierContact_zero (T : ℝ≥0) (R : ℝ) (hR : ‖x₀‖ ≤ R)
    (h0 : 0 < V x₀) : P (barrierContactEvent X V T R 0) = 0 := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let v₀ := Real.log (V x₀)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hV.continuousOn
  let C := Real.log (max M 1)
  have hC (x : E) (hx : ‖x‖ ≤ R) (hpos : 0 < V x) : Real.log (V x) ≤ C := by
    apply Real.log_le_log hpos
    exact (Real.le_norm_self _).trans
      ((hM x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)).trans (le_max_left _ _))
  have hC₀ : v₀ ≤ C := hC x₀ hR h0
  let ε (m : ℕ) := Real.exp (v₀ - ((m : ℝ) + 1))
  have hε (m : ℕ) : 0 < ε m := Real.exp_pos _
  have hε0 (m : ℕ) : ε m ≤ V x₀ := by
    apply (Real.exp_le_exp.mpr (sub_le_self _ (by positivity : 0 ≤ (m : ℝ) + 1))).trans_eq
    exact Real.exp_log h0
  let A := barrierContactEvent X V T R 0
  have hmono (m : ℕ) : P.real A ≤ P.real (barrierContactEvent X V T R (ε m)) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hXc] with ω hXω hω
    have hv := hV.comp hXω
    obtain ⟨t, ht, hvt⟩ :=
      (closedPrefixEvent_iff _ T ω (hv.sub continuous_const)).mp hω.1
    refine ⟨(closedPrefixEvent_iff _ T ω (hv.sub continuous_const)).mpr ⟨t, ht, ?_⟩, hω.2⟩
    change V (X t ω) - 0 ≤ 0 at hvt
    linarith only [hvt, hε m]
  have hI (m : ℕ) : P.real A * ((m : ℝ) + 1) ≤ C - v₀ + |c| * (T : ℝ) := by
    have he : Real.log (ε m) = v₀ - ((m : ℝ) + 1) := Real.log_exp _
    have hd : (m : ℝ) + 1 ≤ C - Real.log (ε m) := by rw [he]; linarith only [hC₀]
    refine (mul_le_mul (hmono m) hd (by positivity) measureReal_nonneg).trans ?_
    exact barrierContact_probability_bound ℱ X hXa hXc x₀ hX0 V hV G c hLog hG hGerm
      hLower hStopped T R (ε m) C (hε m) hR (hε0 m) hC
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! hp
  obtain ⟨m, hm⟩ := exists_nat_gt ((C - v₀ + |c| * (T : ℝ)) / P.real A)
  have hm' := (div_lt_iff₀ hp).mp hm
  nlinarith only [hm', hI m, hp]

include hXa hXc hX0 hV hLog hG hGerm hLower hStopped in
private theorem ae_positive_of_log_barrier (h0 : 0 < V x₀) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < V (X t ω) := by
  let R (m : ℕ) := ‖x₀‖ + (m : ℝ) + 1
  have hR (m : ℕ) : ‖x₀‖ ≤ R m := by
    dsimp only [R]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hAvoid (n m : ℕ) : ∀ᵐ ω ∂P, ω ∉ barrierContactEvent X V (n : ℝ≥0) (R m) 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      barrierContact_zero ℱ X hXa hXc x₀ hX0 V hV G c hLog hG hGerm hLower hStopped
        (n : ℝ≥0) (R m) (hR m) h0
  filter_upwards [hXc, ae_all_iff.mpr (fun n => ae_all_iff.mpr (hAvoid n))] with ω hXω hNone
  intro t
  let n := ⌈t⌉₊
  have ht : t ≤ (n : ℝ≥0) := Nat.le_ceil t
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) (n : ℝ≥0))).exists_bound_of_continuousOn
    hXω.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_gt M
  have hNorm (u : ℝ≥0) (hu : u ≤ (n : ℝ≥0)) : ‖X u ω‖ < R m :=
    (hM u ⟨bot_le, hu⟩).trans_lt (hm.trans_le (by
      dsimp only [R]
      linarith only [norm_nonneg x₀]))
  by_contra! hVt
  apply hNone n m
  have ha : Continuous (fun u => V (X u ω) - 0) := (hV.comp hXω).sub continuous_const
  have hb : Continuous (fun u => R m - ‖X u ω‖) := continuous_const.sub hXω.norm
  refine ⟨(closedPrefixEvent_iff _ _ ω ha).mpr ⟨t, ht, by simpa only [sub_zero] using hVt⟩, ?_⟩
  intro h
  obtain ⟨u, hu, hval⟩ := (closedPrefixEvent_iff _ _ ω hb).mp h
  exact (not_le_of_gt (sub_pos.mpr (hNorm u hu))) hval

end LogBarrier

open CauchyMoments
open MatrixBougerol.ContinuousPredictableL2
open MatrixBougerol.Equation6CompactDynkin
open MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.HuaPickrellInfinitesimalInvariance
open MatrixBougerol.MatrixItoProduct

/-- A compact C² test makes its actual derivative integral a true
martingale, so the bounded closed-exit value is integrable with mean zero. -/
theorem huaPickrellMatrixTestIto_closedExit
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : (Fin N × Fin N × Bool) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (U : ℝ≥0 → Ω → HermitianMatrix N) (hUa : StronglyAdapted ℱ U)
    (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    (g : ℝ≥0 → Ω → ℝ) (hga : StronglyAdapted ℱ g)
    (hgc : ∀ᵐ ω ∂P, Continuous (fun t => g t ω)) (T : ℝ≥0) (a : Fin N × Fin N × Bool) :
    let J (ω : Ω) := huaPickrellMatrixTestIto hB ℱ hBa hind U hUa hUc f hf a
      (boundedClosedExitTime g T ω) ω
    Integrable J P ∧ (∫ ω, J ω ∂P) = 0 := by
  let F := fun H => huaPickrellMatrixTestNoise f H a
  let K := fun t ω => F (U t ω)
  have hF : Continuous F := continuous_huaPickrellMatrixTestNoise f hf a
  have hKa : StronglyAdapted ℱ K := fun t => hF.comp_stronglyMeasurable (hUa t)
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) :=
    hUc.mono fun _ hu => hF.comp hu
  have hFs : HasCompactSupport F := by
    apply hfs.mono'
    intro H hH
    by_contra hNot
    have h0 : fderiv ℝ f H = 0 := fderiv_of_notMem_tsupport ℝ hNot
    exact hH (by simp [F, huaPickrellMatrixTestNoise, h0])
  obtain ⟨C, hC⟩ := hFs.exists_bound_of_continuous hF
  let C' : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hKb : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C' : ℝ) :=
    Eventually.of_forall fun ω t => (hC (U t ω)).trans (le_max_left _ _)
  have hEnergy (S : ℝ≥0) : MemLp (horizonIntegrand K S) 2 (volume.prod P) :=
    horizonIntegrand_memLp_two ℱ K hKa hKc C' S hKb
  let J := huaPickrellMatrixTestIto hB ℱ hBa hind U hUa hUc f hf a
  have hJm : Martingale J ℱ P :=
    continuousLocalIto_martingale_of_memLp (hB a) ℱ (hBa a) (hind a) K hKa hKc hEnergy
  have hJc : ∀ᵐ ω ∂P, Continuous (fun t => J t ω) :=
    (continuousLocalIto_spec (hB a) ℱ (hBa a) (hind a) K hKa hKc).2.1
  have hJ0 : J 0 =ᵐ[P] 0 :=
    continuousLocalIto_zero_time (hB a) ℱ (hBa a) (hind a) K hKa hKc
  obtain ⟨hJI, _, hJM⟩ := continuous_martingale_closed_exit_mean ℱ g hga hgc J hJm hJc T
  exact ⟨hJI, hJM.trans (by rw [integral_congr_ae hJ0]; simp)⟩

open ISDE.Approximation

/-- Every actual equation-(6) matrix solution started at a simple row
has simple spectrum at every time on a single event of full probability. -/
theorem huaPickrellMatrix_ae_simple
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Fin N × Fin N × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (H₀ : HermitianMatrix N)
    (X : ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ)
    (hXa : StronglyAdapted (naturalFiltration mB) X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXH : ∀ t ω, (X t ω).IsHermitian)
    (hX0 : X 0 =ᵐ[P] fun _ => (H₀ : Matrix (Fin N) (Fin N) ℂ))
    (hXI : ∀ r i j T, (fun ω => matrixEntryCoordinate X r i j T ω -
      matrixEntryCoordinate X r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => MatrixBougerol.SDECoefficients.drift s (X t ω))
          r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
        (fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
          (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv) X hXa hXc r i j T)
    (hSimple : StrictAnti (orderedHermitianEigenvalues H₀)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      StrictAnti (orderedHermitianEigenvalues (⟨X t ω, (hXH t ω).isSelfAdjoint⟩ : HermitianMatrix N)) := by
  let U (t : ℝ≥0) (ω : Ω) : HermitianMatrix N := ⟨X t ω, (hXH t ω).isSelfAdjoint⟩
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
    (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv
  have hUa : StronglyAdapted ℱ U := fun t => ((hXa t).measurable.subtype_mk).stronglyMeasurable
  have hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) :=
    hXc.mono fun ω hc => hc.subtype_mk (fun t => (hXH t ω).isSelfAdjoint)
  have hU0 : U 0 =ᵐ[P] fun _ => H₀ := hX0.mono fun _ h => Subtype.ext h
  let V (H : HermitianMatrix N) := descendingVandermonde (orderedHermitianEigenvalues H)
  have hV : Continuous V := contDiff_descendingVandermonde.continuous.comp continuous_orderedHermitianEigenvalues
  have hPos (H : HermitianMatrix N) : 0 < V H ↔ StrictAnti (orderedHermitianEigenvalues H) := by
    refine ⟨fun h => ?_, descendingVandermonde_pos⟩
    have hInj : Function.Injective (orderedHermitianEigenvalues H) := by
      by_contra hNot
      exact h.ne' (descendingVandermonde_eq_zero_of_not_injective _ hNot)
    exact (antitone_orderedHermitianEigenvalues H).strictAnti_of_injective hInj
  have hGerm {f g : HermitianMatrix N → ℝ} {H : HermitianMatrix N}
      (h : f =ᶠ[𝓝 H] g) : noiseGenerator s f H = noiseGenerator s g H := by
    unfold noiseGenerator
    rw [h.fderiv_eq, (h.fderiv).fderiv_eq]
  have hStop (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
      (g : ℝ≥0 → Ω → ℝ) (hga : StronglyAdapted ℱ g)
      (hgc : ∀ᵐ ω ∂P, Continuous (fun t => g t ω)) (T : ℝ≥0) :
      ∃ J : Ω → ℝ, Integrable J P ∧ (∫ ω, J ω ∂P) = 0 ∧
        ∀ᵐ ω ∂P, f (U (boundedClosedExitTime g T ω) ω) - f (U 0 ω) = J ω +
          ∫ r in Ioc (0 : ℝ) (boundedClosedExitTime g T ω : ℝ),
            noiseGenerator s f (U r.toNNReal ω) := by
    let ρ := boundedClosedExitTime g T
    let J (ω : Ω) := ∑ a, huaPickrellMatrixTestIto hB ℱ hBa hind U hUa hUc f hf a (ρ ω) ω
    have hI a := huaPickrellMatrixTestIto_closedExit hB ℱ hBa hind U hUa hUc f hf hfs g hga hgc T a
    refine ⟨J, integrable_finsetSum _ (fun a _ => (hI a).1), ?_, ?_⟩
    · dsimp only [J]
      rw [integral_finsetSum _ (fun a _ => (hI a).1)]
      exact Finset.sum_eq_zero fun a _ => (hI a).2
    · exact (huaPickrellMatrix_ito_C2_natural B hB mB hpath s H₀ X hXa hXc hXH hX0 hXI f hf).mono
        fun ω h => h (ρ ω)
  have h := ae_positive_of_log_barrier ℱ U hUa hUc H₀ hU0 V hV (noiseGenerator s)
    (HuaPickrell.eigenvalue s N)
    (fun H hH => contDiffAt_huaPickrellMatrixLogVandermonde H ((hPos H).mp hH))
    (fun f hf => continuous_noiseGenerator s f hf) (fun he => hGerm he)
    (fun H hH => huaPickrellMatrixLogVandermonde_generator_lower s H ((hPos H).mp hH))
    hStop ((hPos H₀).mpr hSimple)
  exact h.mono fun ω hω t => (hPos (U t ω)).mp (hω t)

end ISDE.Finite
