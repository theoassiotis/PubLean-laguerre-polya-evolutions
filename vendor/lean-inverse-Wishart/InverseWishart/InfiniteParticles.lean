module

public import InverseWishart.ParticleVariance
public import InverseWishart.SmallParticles

/-! Proposition 4.4 follows from divergence of the ordinary Bessel diagonal mass. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical

namespace InverseWishart

open Draft

private theorem inverseBesselKernel_symm_of_hardEdge (hK : LaguerreHardEdgeLimit)
    (ν : ℝ) (hν : -1 < ν) (x y : Positive) :
    inverseBesselKernel ν x y = inverseBesselKernel ν y x := by
  have hK' := inverseLaguerreKernelLimit_of_hardEdge hK
  apply tendsto_nhds_unique (tendsto_inverseBesselKernel_of_limit hK' ν hν x y)
  apply (tendsto_inverseBesselKernel_of_limit hK' ν hν y x).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hc : 0 < (2 / (N : ℝ)) := div_pos (by norm_num) (by exact_mod_cast hN)
  rw [scaledKernel_eq_reciprocal ν hN hc rfl y x, scaledKernel_eq_reciprocal ν hN hc rfl x y,
    mul_comm y.val x.val]
  congr 1
  simp only [laguerreKernel_eq_projection ν hν, mul_comm]

private theorem inverseBesselKernel_diag_nonneg_of_hardEdge (hK : LaguerreHardEdgeLimit)
    (ν : ℝ) (hν : -1 < ν) (x : Positive) : 0 ≤ inverseBesselKernel ν x x := by
  have h := inverseBesselKernelDet_nonneg_of_limit (inverseLaguerreKernelLimit_of_hardEdge hK)
    ν hν (fun _ : Fin 1 => x)
  unfold kernelDet at h
  rwa [Matrix.det_fin_one] at h

private theorem weighted_inverseBessel_reciprocal (ν : ℝ) (f : Positive → ℝ) (t : Positive) :
    (8 / t.val ^ 2) *
      (f (reciprocalEight t) * inverseBesselKernel ν (reciprocalEight t) (reciprocalEight t)) =
    f (reciprocalEight t) * besselKernel ν t t := by
  have he : reciprocalEight (reciprocalEight t) = t := by
    apply Subtype.ext
    change (8 : ℝ) / (8 / t.val) = t.val
    field_simp [t.property.ne']
  rw [inverseBesselKernel, he]
  have hcoef : (8 / t.val ^ 2 : ℝ) * (8 / ((reciprocalEight t).val * (reciprocalEight t).val)) = 1 := by
    change (8 / t.val ^ 2 : ℝ) * (8 / ((8 / t.val) * (8 / t.val))) = 1
    field_simp [t.property.ne']
  linear_combination (f (reciprocalEight t) * besselKernel ν t t) * hcoef

private theorem unbounded_inverseBessel_weighted_mean {ν : ℝ} (hν : -1 < ν)
    (hB : BesselDiagonalMassDiverges) (hK : LaguerreHardEdgeLimit)
    {m : ProbabilityMeasure Omega}
    (h : HasDeterminantalPositiveSpectrum m (inverseBesselKernel ν)) :
    ∀ B : ℝ, ∃ f : ContinuousMap Positive ℝ, HasCompactSupport f ∧
      (∀ x, f x ∈ Icc 0 1) ∧ B ≤ ∫ ω, weightedParticleSum f ω ∂(m : Measure Omega) := by
  intro B
  obtain ⟨R, hmass⟩ := (tendsto_atTop.mp (hB ν hν) B).exists
  let S : Set Positive := Subtype.val ⁻¹' Icc 1 R
  let T : Set Positive := reciprocalEight '' S
  let U : Set Positive := Subtype.val ⁻¹' Iio 9
  have hc : (0 : ℝ) < 8 := by norm_num
  have hr : (reciprocalPositive hc : Positive → Positive) = reciprocalEight := rfl
  have hS : IsCompact S := by
    rw [Subtype.isCompact_iff]
    have he : Subtype.val '' S = Icc (1 : ℝ) R := by
      ext x
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hx
        have hx₀ : 0 < x := zero_lt_one.trans_le hx.1
        exact ⟨⟨x, hx₀⟩, hx, rfl⟩
    rw [he]
    exact isCompact_Icc
  have hT : IsCompact T := hS.image (hr ▸ (reciprocalPositive hc).continuous)
  have hU : IsOpen U := isOpen_Iio.preimage continuous_subtype_val
  have hTU : T ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    change 8 / t.val < 9
    have h₁ : 1 ≤ t.val := ht.1
    exact (div_le_iff₀ t.property).mpr (by linarith) |>.trans_lt (by norm_num : (8 : ℝ) < 9)
  have : LocallyCompactSpace Positive := isOpen_Ioi.locallyCompactSpace
  obtain ⟨f, hOne, hfs, hfU, hf⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hT hU hTU
  refine ⟨f, hfs, hf, ?_⟩
  obtain ⟨_, hI, hE⟩ := weightedParticleSum_integral h f.continuous hfs
  let g := fun x : Positive => f x * inverseBesselKernel ν x x
  let g' := fun t : Positive => (8 / t.val^2) * g (reciprocalPositive hc t)
  have hInt : B ≤ ∫ t in S, besselKernel ν t t ∂positiveLebesgue := hmass
  have hSmeas : MeasurableSet S := measurable_subtype_coe measurableSet_Icc
  have hrec := reciprocalPositive_smallIntegral hc (by norm_num : (0 : ℝ) < 9) g
  dsimp only at hrec
  have hE' : (∫ ω, weightedParticleSum f ω ∂(m : Measure Omega)) =
      ∫ t in {t : Positive | 8 / 9 < t.val}, g' t ∂positiveLebesgue := by
    rw [hE, ← hrec.2]
    change (∫ x, g x ∂positiveLebesgue) = ∫ x in U, g x ∂positiveLebesgue
    rw [← integral_indicator hU.measurableSet]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ U
    · exact (indicator_of_mem hx _).symm
    · have hfx : f x = 0 := by
        by_contra hn
        exact hx (hfU (subset_tsupport _ hn))
      rw [indicator_of_notMem hx]
      change f x * _ = 0
      rw [hfx, zero_mul]
  rw [hE']
  have hEq : EqOn (fun t => besselKernel ν t t) g' S := by
    intro t ht
    change besselKernel ν t t = (8 / t.val^2) * g (reciprocalEight t)
    unfold g
    rw [weighted_inverseBessel_reciprocal ν f t, hOne (mem_image_of_mem _ ht), Pi.one_apply, one_mul]
  refine hInt.trans ((setIntegral_congr_fun hSmeas hEq).trans_le ?_)
  have hgi : IntegrableOn g' {t : Positive | 8 / 9 < t.val} positiveLebesgue :=
    hrec.1.mp hI.integrableOn
  apply setIntegral_mono_set hgi
  · exact Eventually.of_forall fun t => mul_nonneg (by positivity)
      (mul_nonneg (hf (reciprocalPositive hc t)).1
        (inverseBesselKernel_diag_nonneg_of_hardEdge hK ν hν _))
  · apply Eventually.of_forall
    intro t ht
    change 8 / 9 < t.val
    have h₁ : 1 ≤ t.val := ht.1
    linarith

/-- Proposition 4.4 on the actual recovered law, conditional on the ordinary
Bessel diagonal mass divergence and the compact Laguerre hard-edge limit. -/
theorem recovered_alphaPlus_pos_of_besselMass (hW : FiniteWeylFormula)
    (hK : LaguerreHardEdgeLimit) (hB : BesselDiagonalMassDiverges) {ν : ℝ} (hν : -1 < ν)
    {M : ProbabilityMeasure InfiniteHermitian} (hM : IsInverseWishart ν M)
    {R : InfiniteHermitian → Omega} (hR : Measurable R)
    (hrec : ∀ᵐ A ∂(M : Measure InfiniteHermitian), Recovers A (R A))
    {m : ProbabilityMeasure Omega} (hm : (M : Measure InfiniteHermitian).map R = (m : Measure Omega)) :
    ∀ᵐ ω ∂(m : Measure Omega), ∀ i, 0 < alphaPlus ω i := by
  have h := hasDeterminantalPositiveSpectrum_of_hardEdge hW hK hν hM hR hrec hm
  exact ae_alphaPlus_pos_of_unbounded_mean h (inverseBesselKernel_symm_of_hardEdge hK ν hν)
    (inverseBesselKernel_diag_nonneg_of_hardEdge hK ν hν)
    (unbounded_inverseBessel_weighted_mean hν hB hK h)

end InverseWishart
