module

public import LaguerreEvolution.Internal.ItoProcessWeightedSum
public import LaguerreEvolution.Internal.VectorItoTaylorRemainder

/-!
# First-order weighted sums for finitely many Brownian drivers

A scalar state is given by an actual drift primitive and a finite sum of
actual scalar Brownian integrals. Its left-endpoint weighted mesh sums
converge in measure to the drift integral plus the actual integrals of the
product integrands. Cross-driver independence is not needed at first order.
The drift is only pathwise locally interval-integrable; no expectation bound
or assumed Riemann-sum limit is introduced.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory

namespace MatrixBougerol.FiniteDriverItoSums

open LaguerreGeneral.Internal

/-- A finite-driver first-order Itô-sum limit, using explicit all-horizon
terminal-integral characterizations for both original and product integrands.
These are conditional calculus data, not an existence theorem for the state. -/
theorem bounded_finite_driver_weighted_state_sum_tendstoInMeasure
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsPreBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (X a F : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (ha : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t)
    (hFa : StronglyAdapted ℱ F) (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω))
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (CF : ℝ≥0) (CK : ι → ℝ≥0)
    (hFb : ∀ᵐ ω ∂P, ∀ t, ‖F t ω‖ ≤ (CF : ℝ))
    (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (CK j : ℝ))
    (I J : ι → ℝ≥0 → Ω → ℝ)
    (hI : ∀ j S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P] horizonIntegrand (K j) S ∧
        I j S =ᵐ[P] itoTerminalIsometry (hB j) ℱ (hBa j) (hind j) H)
    (hJ : ∀ j S, ∃ H : predictableL2Closure ℱ P,
      (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
        horizonIntegrand (fun t ω => F t ω * K j t ω) S ∧
        J j S =ᵐ[P] itoTerminalIsometry (hB j) ℱ (hBa j) (hind j) H)
    (hXI : ∀ S, (fun ω => X S ω - X 0 ω -
      ∫ r in Ioc (0 : ℝ) (S : ℝ), a r.toNNReal ω) =ᵐ[P]
        fun ω => ∑ j, I j S ω) (T : ℝ≥0) :
    TendstoInMeasure P
      (fun n ω => ∑ k ∈ Finset.range (n + 1), F (uniformItoTime T n k) ω *
        (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω)) atTop
      (fun ω => (∫ r in Ioc (0 : ℝ) (T : ℝ), F r.toNNReal ω * a r.toNNReal ω) +
        ∑ j, J j T ω) := by
  classical
  let A := fun t ω => timeIntegralPrimitive (fun r : ℝ => a r.toNNReal ω) t
  let S := fun j n ω => ∑ k ∈ Finset.range (n + 1), F (uniformItoTime T n k) ω *
    (I j (uniformItoTime T n (k + 1)) ω - I j (uniformItoTime T n k) ω)
  let V := fun n ω => ∑ k ∈ Finset.range (n + 1), F (uniformItoTime T n k) ω *
    (A (uniformItoTime T n (k + 1)) ω - A (uniformItoTime T n k) ω)
  have hI2 (j t) : MemLp (I j t) 2 P := by
    obtain ⟨H, _, hIH⟩ := hI j t
    exact (Lp.memLp (itoTerminalIsometry (hB j) ℱ (hBa j) (hind j) H)).ae_eq hIH.symm
  have hSm (j n) : AEStronglyMeasurable (S j n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro k _
    exact (((hFa _).mono (ℱ.le _)).aestronglyMeasurable).mul
      ((hI2 j _).aestronglyMeasurable.sub (hI2 j _).aestronglyMeasurable)
  have hSj (j) : TendstoInMeasure P (S j) atTop (J j T) := by
    obtain ⟨G, hG, hlim⟩ := weightedItoSum_tendstoInMeasure (hB j) ℱ (hBa j) (hind j)
      F (K j) hFa (hKa j) hFc (hKc j) CF (CK j) T hFb (hKb j) (I j) (hI j)
    obtain ⟨H, hH, hJH⟩ := hJ j T
    have he : G = H := Subtype.ext (Lp.ext (hG.trans hH.symm))
    rw [he] at hlim
    exact TendstoInMeasure.congr_right hJH.symm hlim
  have hST := finite_sum_tendstoInMeasure Finset.univ S (fun j => J j T)
    (fun j _ n => hSm j n) (fun j _ => hSj j)
  have hV : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop
      (nhds (∫ r in Ioc (0 : ℝ) (T : ℝ), F r.toNNReal ω * a r.toNNReal ω)) := by
    filter_upwards [ha, hFc] with ω haω hFω
    exact timeIntegralPrimitive_weightedSum_tendsto _ haω _ hFω T
  have hnodes : ∀ᵐ ω ∂P, ∀ n k,
      X (uniformItoTime T n k) ω - X 0 ω - A (uniformItoTime T n k) ω =
        ∑ j, I j (uniformItoTime T n k) ω :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => hXI (uniformItoTime T n k)
  have hXm (t) : StronglyMeasurable (X t) := (hXa t).mono (ℱ.le t)
  have hFm (n) : StronglyMeasurable (fun ω => ∑ k ∈ Finset.range (n + 1),
      F (uniformItoTime T n k) ω *
        (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω)) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro k _
    exact ((hFa _).mono (ℱ.le _)).mul ((hXm _).sub (hXm _))
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hFm n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨φ, hφ, hSa⟩ := (hST.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hV, hSa, hnodes] with ω hVω hSω hnodesω
  have hsum := (hVω.comp (hns.comp hφ).tendsto_atTop).add hSω
  have hinc (n k) : X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω =
      A (uniformItoTime T n (k + 1)) ω - A (uniformItoTime T n k) ω +
        ∑ j, (I j (uniformItoTime T n (k + 1)) ω - I j (uniformItoTime T n k) ω) := by
    rw [Finset.sum_sub_distrib]
    linarith only [hnodesω n (k + 1), hnodesω n k]
  have heq (n) : V n ω + (∑ j, S j n ω) =
      ∑ k ∈ Finset.range (n + 1), F (uniformItoTime T n k) ω *
        (X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω) := by
    dsimp only [V, S]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum, ← mul_add, ← hinc n k]
  simpa only [Function.comp_def, heq] using hsum

end MatrixBougerol.FiniteDriverItoSums
