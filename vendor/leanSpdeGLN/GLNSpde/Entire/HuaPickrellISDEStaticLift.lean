import GLNSpde.Entire.HuaPickrellISDEBesselBridge
import GLNSpde.Entire.HuaPickrellISDEEquilibrium
import ISDE.Intertwiners.HuaPickrellExplicitEquilibrium

/-! The exact signed equilibrium in Theorem 1.6. The state homeomorphism
preserves the factorial measures, square mass and principal-value trace. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft

private theorem huaPickrellEquilibrium_particle_reindex (w : OrbitalBeta.Draft.Omega)
    (i : ℕ ⊕ ℕ) :
    signedParticle (signedISDEOmegaHomeomorph.symm w) ((Equiv.sumComm ℕ ℕ) i) =
      ISDE.huaPickrellSignedPoint w i := by
  cases i <;> rfl

private theorem huaPickrell_factorialStatistic_reindex {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞)
    (w : OrbitalBeta.Draft.Omega) :
    (∑' e : Fin n ↪ (ℕ ⊕ ℕ),
      if ∀ i, signedParticle (signedISDEOmegaHomeomorph.symm w) (e i) ∈ {x | x ≠ 0} then
        f (fun i => signedParticle (signedISDEOmegaHomeomorph.symm w) (e i)) else 0) =
      ISDE.huaPickrellFactorialStatistic f w := by
  let E := Equiv.embeddingCongr (Equiv.refl (Fin n)) (Equiv.sumComm ℕ ℕ)
  unfold ISDE.huaPickrellFactorialStatistic
  rw [← E.tsum_eq]
  apply tsum_congr
  intro e
  have h (i : Fin n) : signedParticle (signedISDEOmegaHomeomorph.symm w) (E e i) =
      ISDE.huaPickrellSignedPoint w (e i) := huaPickrellEquilibrium_particle_reindex w (e i)
  simp only [h, Set.indicator, Set.mem_ofPred_eq, ISDE.huaPickrellPointSpace]
  by_cases hne : ∀ i, ISDE.huaPickrellSignedPoint w (e i) ≠ 0
  · simp only [ite_eq_left hne]
  · simp only [ite_eq_right hne]

/-- Transport the actual factorial law on the punctured line. Any kernel
equal there to the pinned ISDE kernel gives the same determinants. -/
theorem huaPickrellISDEEnhancedEquilibrium_isDPP (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (K : ℝ → ℝ → ℝ)
    (hK : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → K x y = ISDE.huaPickrellBesselKernel s x y) :
    isDPP (huaPickrellISDEEnhancedEquilibrium s hs : Measure Upsilon) {x | x ≠ 0}
      signedParticle K := by
  have hs' : (-1 / 2 : ℝ) < s := by simpa only [neg_div] using hs
  let M := (ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
    (by simpa only [Complex.ofReal_re] using hs') : Measure OrbitalBeta.Draft.Omega)
  let E := signedISDEOmegaHomeomorph.symm
  have hD : ISDE.IsHuaPickrellDeterminantal s M :=
    ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s hs'
  rw [show (huaPickrellISDEEnhancedEquilibrium s hs : Measure Upsilon) = M.map E from rfl]
  constructor
  · change ∀ᵐ v ∂M.map E, ∀ i j, signedParticle v i ∈ {x | x ≠ 0} →
      signedParticle v i = signedParticle v j → i = j
    rw [E.measurableEmbedding.ae_map_iff]
    filter_upwards [hD.ae_signedPoint_simple] with w hw i j hi hij
    let C := Equiv.sumComm ℕ ℕ
    apply C.injective
    apply hw (C i) (C j)
    · cases i <;> exact hi
    · cases i <;> cases j <;> exact hij
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let A : Set (Fin (k+1) → ℝ) := {q | ∀ i, q i ≠ 0}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {q : Fin (k+1) → ℝ | q i ≠ 0} from by ext q; simp [A]]
    exact MeasurableSet.iInter fun i => (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl
  have hdet : correlationDeterminant K =ᵐ[(volume : Measure (Fin (k+1) → ℝ)).restrict A]
      ISDE.huaPickrellCorrelation s := by
    filter_upwards [ae_restrict_mem hA] with q hq
    unfold correlationDeterminant ISDE.huaPickrellCorrelation
    congr 1
    ext i j
    exact hK (q i) (q j) (hq i) (hq j)
  obtain ⟨hnonneg, hcorr⟩ := hD k
  change (∀ᵐ q ∂(volume : Measure (Fin (k+1) → ℝ)).restrict A, 0 ≤ ISDE.huaPickrellCorrelation s q) at hnonneg
  rw [← volume_pi]
  refine ⟨?_, ?_⟩
  · filter_upwards [hdet, hnonneg] with q hq hnq
    exact hq ▸ hnq
  intro f hf
  rw [E.measurableEmbedding.lintegral_map]
  refine (lintegral_congr_ae (ae_of_all M fun w => ?_)).trans ((hcorr f hf).trans ?_)
  · rw [← huaPickrell_factorialStatistic_reindex f w]
    apply tsum_congr
    intro e
    dsimp only [E]
    by_cases he : ∀ i, signedParticle (signedISDEOmegaHomeomorph.symm w) (e i) ∈ {x | x ≠ 0}
    · simp only [ite_eq_left he]
    · simp only [ite_eq_right he]
  exact lintegral_congr_ae (hdet.symm.mono fun q h => congrArg (fun t => f q * ENNReal.ofReal t) h)

private theorem summable_huaPickrellCutoff (x : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ x i)
    (h : Summable (fun i => (x i) ^ 2)) {r : ℝ} (hr : 0 < r) :
    Summable (fun i => if r < x i then x i else 0) := by
  apply Summable.of_nonneg_of_le _ _ (h.div_const r)
  · intro i
    split <;> simp [h₀ i]
  · intro i
    split
    · rename_i hi
      apply (le_div_iff₀ hr).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hi.le (h₀ i)]
    · positivity

set_option maxHeartbeats 800000 in
private theorem principalCutoff_signedStateOfISDEOmega (w : OrbitalBeta.Draft.Omega) (k : ℕ) :
    principalCutoff (signedISDEOmegaHomeomorph.symm w) k =
      ISDE.huaPickrellPrincipalValueCutoff (ISDE.huaPickrellPrincipalValueRadius k) w := by
  let r : ℝ := ISDE.huaPickrellPrincipalValueRadius k
  have hr : 0 < r := by unfold r ISDE.huaPickrellPrincipalValueRadius; positivity
  let m (i : ℕ) := if r < w.alphaMinus i then w.alphaMinus i else 0
  let p (i : ℕ) := if r < w.alphaPlus i then w.alphaPlus i else 0
  have hm : Summable m := summable_huaPickrellCutoff _ w.minus_nonneg w.minus_sq_summable hr
  have hp : Summable p := summable_huaPickrellCutoff _ w.plus_nonneg w.plus_sq_summable hr
  unfold principalCutoff ISDE.huaPickrellPrincipalValueCutoff
  have he : (fun i : ℕ ⊕ ℕ =>
      if (((k+1 : ℕ) : ℝ)⁻¹)^2 < |signedParticle (signedISDEOmegaHomeomorph.symm w) i| then
        signedParticle (signedISDEOmegaHomeomorph.symm w) i else 0) =
      Sum.elim (fun i => -(m i)) p := by
    have hrad : (((k+1 : ℕ) : ℝ)⁻¹)^2 = r := by
      simp only [r, ISDE.huaPickrellPrincipalValueRadius, Nat.cast_add, Nat.cast_one, inv_pow]
    funext i
    rw [hrad]
    cases i with
    | inl i =>
      change (if r < |-w.alphaMinus i| then -w.alphaMinus i else 0) = -(m i)
      simp [m, abs_of_nonneg (w.minus_nonneg i), neg_ite]
    | inr i =>
      change (if r < |w.alphaPlus i| then w.alphaPlus i else 0) = p i
      rw [abs_of_nonneg (w.plus_nonneg i)]
  rw [he, Summable.tsum_sum hm.neg hp]
  change (∑' i, -m i) + (∑' i, p i) = (∑' i, p i) - ∑' i, m i
  rw [tsum_neg, sub_eq_add_neg]
  exact add_comm _ _

/-- Transport the exact lift of Definition 5.2. The deterministic cutoff
radii have no atoms, so the receiving strict cutoff gives the same trace. -/
theorem huaPickrellISDEEnhancedEquilibrium_exact (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∀ᵐ v ∂(huaPickrellISDEEnhancedEquilibrium s hs : Measure Upsilon),
      v.1.2.2.2 = sumSquares v.1 ∧
      Tendsto (principalCutoff v) atTop (𝓝 v.1.2.2.1) := by
  have hs' : (-1 / 2 : ℝ) < s := by simpa only [neg_div] using hs
  have hsC : (-1 / 2 : ℝ) < (s : ℂ).re := by simpa only [Complex.ofReal_re] using hs'
  let M := (ISDE.huaPickrellBoundaryEquilibrium (s : ℂ) hsC : Measure OrbitalBeta.Draft.Omega)
  let E := signedISDEOmegaHomeomorph.symm
  change ∀ᵐ v ∂M.map E, _
  rw [E.measurableEmbedding.ae_map_iff]
  have hNative := ISDE.huaPickrellExplicitEquilibrium s hs'
  filter_upwards [hNative.2.1, hNative.1.ae_closedCutoff_eq_strict] with w hw hCut
  rcases hw with ⟨hz, ht⟩
  constructor
  · rw [signed_sumSquares_eq]
    change w.delta = (∑' i, (w.alphaPlus i)^2) + ∑' i, (w.alphaMinus i)^2
    unfold OrbitalBeta.Draft.Omega.delta
    rw [hz]
    ring
  · change Tendsto (principalCutoff (signedISDEOmegaHomeomorph.symm w)) atTop (𝓝 w.gamma1)
    refine ht.congr (fun k => (hCut k).trans ?_)
    exact (principalCutoff_signedStateOfISDEOmega w k).symm

/-- The actual equilibrium satisfies the receiving determinantal and
enhancement specification with the signed kernel. -/
theorem huaPickrellISDEEnhancedEquilibrium_stateLaw (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    huaPickrellStateLaw (huaPickrellKernelFromOrbital s) (huaPickrellISDEEnhancedEquilibrium s hs) :=
  ⟨huaPickrellISDEEnhancedEquilibrium_isDPP s hs _
      (fun _ _ => huaPickrellKernelFromOrbital_eq_isde s hs),
    huaPickrellISDEEnhancedEquilibrium_exact s hs⟩

/-- The full Cauchy branch of the receiving Theorem 1.6. -/
theorem theorem16Cauchy_proved (s : ℂ) :
    theorem16Cauchy s (1 / 2) (huaPickrellKernelFromOrbital s.re) :=
  theorem16Cauchy_of_equilibriumIdentification s _
    (fun _ hs => huaPickrellISDEEnhancedEquilibrium_stateLaw s.re hs)

end GLNSpde
