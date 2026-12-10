module

public import InverseWishart.SmallParticles
public import InverseWishart.SmallParticlePowers

/-! Proposition 5.2 from the two Szegő wavefunction estimates, and hence Proposition 5.1. -/

@[expose] public section

open scoped BigOperators Classical
open Filter Finset MeasureTheory Set

namespace InverseWishart

open Draft

private theorem laguerreWavefunction_sq (ν : ℝ) (hν : -1 < ν) (n : ℕ) (y : Positive) :
    laguerreWavefunction ν n y ^ 2 = laguerreWavefunctionSq ν n y.val := by
  rw [laguerreWavefunction, div_pow, mul_pow, Real.sq_sqrt (laguerreWeight_pos ν y).le,
    Real.sq_sqrt (laguerreNormSq_pos hν n).le, laguerreWavefunctionSq, mul_comm]

private theorem summands_laguerreKernel_diagonal (ν : ℝ) (hν : -1 < ν)
    {N : ℕ} (hN : 0 < N) (y : Positive) :
    laguerreKernel ν N y y = laguerreWavefunction ν 0 y ^ 2 +
      ∑ n ∈ (range N).erase 0, laguerreWavefunction ν n y ^ 2 := by
  rw [laguerreKernel_eq_projection ν hν]
  have hsum : (∑ i : Fin N, laguerreWavefunction ν i y * laguerreWavefunction ν i y) =
      ∑ i ∈ range N, laguerreWavefunction ν i y ^ 2 := by
    simp only [pow_two]
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => laguerreWavefunction ν i y *
      laguerreWavefunction ν i y) N
  rw [hsum]
  exact (add_sum_erase _ _ (mem_range.mpr hN)).symm

private theorem laguerreDiagonal_decompose {ν : ℝ} (hν : -1 < ν) {N : ℕ} (hN : 0 < N)
    {w A B : ℝ} (hw : 1 ≤ w) (hA : 0 < A) (hB : 0 < B)
    (hlarge : ∀ (n : ℕ), 0 < n → ∀ (x : ℝ), (n : ℝ)⁻¹ ≤ x → x ≤ w →
        laguerreWavefunctionSq ν n x ≤ A * x ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hsmall : ∀ (n : ℕ), 0 < n → ∀ (x : ℝ), 0 < x → x ≤ (n : ℝ)⁻¹ →
        laguerreWavefunctionSq ν n x ≤ B * x ^ ν * (n : ℝ) ^ ν)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (y : Positive) (hy : c / d < y.val) :
    c * (laguerreKernel ν N y y / y.val) ≤
      d * (laguerreWavefunction ν 0 y ^ 2) + (c / w) * laguerreKernel ν N y y +
        (c * A * (2 * Real.sqrt (N : ℝ))) * y.val ^ (-(3 / 2 : ℝ)) +
        (c * B * (min ν 0 + 1)⁻¹) * y.val ^ (-2 : ℝ) := by
  let t := y.val
  let W (n : ℕ) := laguerreWavefunction ν n y ^ 2
  let K := laguerreKernel ν N y y
  let s := (range N).erase 0
  let M := (min ν 0 + 1)⁻¹
  have hm : 0 < M :=
    inv_pos.mpr (by linarith [lt_min hν (by norm_num : (-1 : ℝ) < 0)])
  have ht : 0 < t := y.property
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hk : 0 ≤ K := by
    rw [show K = W 0 + ∑ n ∈ s, W n from summands_laguerreKernel_diagonal ν hν hN y]
    exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hc0 : c / t ≤ d := by
    have hh : c < t * d := (div_lt_iff₀ hd).mp hy
    exact (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using hh.le)
  by_cases htw : w ≤ t
  · have hle : c / t ≤ c / w := div_le_div_of_nonneg_left hc.le hw' htw
    change c * (K / t) ≤ d * W 0 + (c / w) * K +
      (c * A * (2 * Real.sqrt (N : ℝ))) * t ^ (-(3 / 2 : ℝ)) +
      (c * B * M) * t ^ (-2 : ℝ)
    calc
      _ = (c / t) * K := by ring
      _ ≤ (c / w) * K := mul_le_mul_of_nonneg_right hle hk
      _ ≤ _ := by
        have h0 : 0 ≤ d * W 0 := mul_nonneg hd.le (sq_nonneg _)
        have h1 : 0 ≤ (c * A * (2 * Real.sqrt (N : ℝ))) * t ^ (-(3 / 2 : ℝ)) := by positivity
        have h2 : 0 ≤ (c * B * M) * t ^ (-2 : ℝ) := by positivity
        linarith
  · have htw' : t ≤ w := (lt_of_not_ge htw).le
    let s₁ := s.filter fun (n : ℕ) => (n : ℝ)⁻¹ ≤ t
    let s₂ := s.filter fun (n : ℕ) => ¬(n : ℝ)⁻¹ ≤ t
    have hS (n : ℕ) (hn : n ∈ s) : 0 < n ∧ n ≤ N := by
      have hh := mem_erase.mp hn
      exact ⟨Nat.pos_of_ne_zero hh.1, (mem_range.mp hh.2).le⟩
    have hP₁ : (∑ n ∈ s₁, (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 2 * Real.sqrt (N : ℝ) := by
      have H := sum_rpow_le_of_mem_interval (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
        (by norm_num) s₁ N (fun n hn => hS n (mem_filter.mp hn).1)
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at H
      linarith
    have hP₂ : (∑ n ∈ s₂, (n : ℝ) ^ ν * t ^ ν) ≤ M / t := by
      apply sum_rpow_mul_le_inv hν ht
      intro n hn
      obtain ⟨hn, hh⟩ := mem_filter.mp hn
      have hn0 := (hS n hn).1
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      refine ⟨hn0, ?_⟩
      rw [mul_comm, ← le_div_iff₀ hnR, one_div]
      exact (lt_of_not_ge hh).le
    have hS₁ : (∑ n ∈ s₁, W n) ≤ (A * t ^ (-(1 / 2 : ℝ))) * (2 * Real.sqrt (N : ℝ)) := by
      refine le_trans (b := ∑ n ∈ s₁, (A * t ^ (-(1 / 2 : ℝ))) *
        (n : ℝ) ^ (-(1 / 2 : ℝ))) (sum_le_sum fun n hn => ?_) ?_
      · obtain ⟨hn, hh⟩ := mem_filter.mp hn
        change laguerreWavefunction ν n y ^ 2 ≤ _
        rw [laguerreWavefunction_sq ν hν]
        exact hlarge n (hS n hn).1 t hh htw'
      · rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hP₁ (by positivity)
    have hS₂ : (∑ n ∈ s₂, W n) ≤ B * (M / t) := by
      have H : (∑ n ∈ s₂, W n) ≤ ∑ n ∈ s₂, B * ((n : ℝ) ^ ν * t ^ ν) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn, hh⟩ := mem_filter.mp hn
        change laguerreWavefunction ν n y ^ 2 ≤ _
        rw [laguerreWavefunction_sq ν hν, ← mul_assoc, mul_right_comm B]
        exact hsmall n (hS n hn).1 t ht (lt_of_not_ge hh).le
      rw [← mul_sum] at H
      exact H.trans (mul_le_mul_of_nonneg_left hP₂ hB.le)
    have hk' : K = W 0 + (∑ n ∈ s₁, W n) + ∑ n ∈ s₂, W n := by
      rw [add_assoc, show (∑ n ∈ s₁, W n) + ∑ n ∈ s₂, W n = ∑ n ∈ s, W n from
        sum_filter_add_sum_filter_not s (fun (n : ℕ) => (n : ℝ)⁻¹ ≤ t) W]
      exact summands_laguerreKernel_diagonal ν hν hN y
    have he₁ : (c / t) * ((A * t ^ (-(1 / 2 : ℝ))) * (2 * Real.sqrt (N : ℝ))) =
        (c * A * (2 * Real.sqrt (N : ℝ))) * t ^ (-(3 / 2 : ℝ)) := by
      calc
        _ = (c * A * (2 * Real.sqrt (N : ℝ))) * (t⁻¹ * t ^ (-(1 / 2 : ℝ))) := by ring
        _ = _ := by rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; norm_num
    have he₂ : (c / t) * (B * (M / t)) = (c * B * M) * t ^ (-2 : ℝ) := by
      rw [Real.rpow_neg ht.le, Real.rpow_two]
      ring
    change c * (K / t) ≤ d * W 0 + (c / w) * K +
      (c * A * (2 * Real.sqrt (N : ℝ))) * t ^ (-(3 / 2 : ℝ)) +
      (c * B * M) * t ^ (-2 : ℝ)
    calc
      _ = (c / t) * W 0 + (c / t) * (∑ n ∈ s₁, W n) + (c / t) * ∑ n ∈ s₂, W n := by
        rw [hk']
        ring
      _ ≤ d * W 0 + (c / t) * ((A * t ^ (-(1 / 2 : ℝ))) * (2 * Real.sqrt (N : ℝ))) +
          (c / t) * (B * (M / t)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc0 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hS₁ (div_nonneg hc.le ht.le)))
          (mul_le_mul_of_nonneg_left hS₂ (div_nonneg hc.le ht.le))
      _ ≤ _ := by
        rw [he₁, he₂]
        have htail : 0 ≤ (c / w) * K := mul_nonneg (div_nonneg hc.le hw'.le) hk
        linarith

private theorem positive_rpow_tail {a p : ℝ} (ha : 0 < a) (hp : p < -1) :
    IntegrableOn (fun x : Positive => x.val ^ p) {x | a < x.val} positiveLebesgue ∧
    (∫ x in {x : Positive | a < x.val}, x.val ^ p ∂positiveLebesgue) =
      -a ^ (p + 1) / (p + 1) := by
  let μ := positiveLebesgue.restrict {x : Positive | a < x.val}
  let g : ℝ → ℝ := fun x => x ^ p
  have hm := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))
  have hmap : μ.map (Subtype.val : Positive → ℝ) = volume.restrict (Ioi a) := by
    change (positiveLebesgue.restrict (Subtype.val ⁻¹' Ioi a)).map Subtype.val = _
    rw [← hm.restrict_map, positiveLebesgue_map_coe,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ha.le)]
  constructor
  · change Integrable (g ∘ Subtype.val) μ
    rw [← hm.integrable_map_iff, hmap]
    exact integrableOn_Ioi_rpow_of_lt hp ha
  · change (∫ x, g x.val ∂μ) = _
    rw [← hm.integral_map, hmap, integral_Ioi_rpow_of_lt hp ha]

/-- A uniform bound at every cutoff, conditional on the two ranges of Lemma 5.3. -/
theorem scaledInverseLaguerre_smallIntegral_bound (ν : ℝ) (hν : -1 < ν)
    {w A B : ℝ} (hw : 1 ≤ w) (hA : 0 < A) (hB : 0 < B)
    (hlarge : ∀ (n : ℕ), 0 < n → ∀ (x : ℝ), (n : ℝ)⁻¹ ≤ x → x ≤ w →
        laguerreWavefunctionSq ν n x ≤ A * x ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (hsmall : ∀ (n : ℕ), 0 < n → ∀ (x : ℝ), 0 < x → x ≤ (n : ℝ)⁻¹ →
        laguerreWavefunctionSq ν n x ≤ B * x ^ ν * (n : ℝ) ^ ν)
    {N : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun x : Positive => x.val * scaledInverseLaguerreKernel ν N x x)
        {x | x.val < d} positiveLebesgue ∧
    (∫ x in {x : Positive | x.val < d}, x.val * scaledInverseLaguerreKernel ν N x x
      ∂positiveLebesgue) ≤ d + 2 / w + 8 * A * Real.sqrt d + d * B * (min ν 0 + 1)⁻¹ := by
  let c := 2 / (N : ℝ)
  let a := c / d
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < c := div_pos (by norm_num) hn
  have ha : 0 < a := div_pos hc hd
  let S := {x : Positive | a < x.val}
  let K := fun x : Positive => laguerreKernel ν N x x
  let W := fun x : Positive => laguerreWavefunction ν 0 x ^ 2
  let M := (min ν 0 + 1)⁻¹
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_subtype_coe
  have hKpos (x : Positive) : 0 ≤ K x := by
    simp only [K, laguerreKernel_eq_projection ν hν]
    exact sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨hKi, hKe⟩ := laguerreKernel_integral_diagonal ν hν N
  obtain ⟨hWi, hWe⟩ := laguerreWavefunction_orthonormal ν hν 0 0
  have hWi' : Integrable W positiveLebesgue := by simpa only [W, pow_two] using hWi
  have hWe' : (∫ x, W x ∂positiveLebesgue) = 1 := by simpa only [W, pow_two, ite_true] using hWe
  have hf : IntegrableOn (fun x : Positive => c * (K x / x.val)) S positiveLebesgue := by
    apply (hKi.integrableOn.const_mul d).mono
    · simp only [div_eq_mul_inv]
      exact (hKi.integrableOn.aestronglyMeasurable.mul
        measurable_subtype_coe.inv.aestronglyMeasurable).const_mul c
    · filter_upwards [ae_restrict_mem hS] with x hx
      have hx' : c / d < x.val := hx
      have hle : c / x.val ≤ d := by
        apply (div_le_iff₀ x.property).mpr
        simpa only [mul_comm] using ((div_lt_iff₀ hd).mp hx').le
      change ‖c * (K x / x.val)‖ ≤ ‖d * K x‖
      rw [Real.norm_of_nonneg (mul_nonneg hc.le (div_nonneg (hKpos x) x.property.le)),
        Real.norm_of_nonneg (mul_nonneg hd.le (hKpos x))]
      calc
        _ = (c / x.val) * K x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hle (hKpos x)
  have hI₁ : IntegrableOn (fun x : Positive => x.val ^ (-(3 / 2 : ℝ))) S positiveLebesgue :=
    (positive_rpow_tail ha (by norm_num : -(3 / 2 : ℝ) < -1)).1
  have hI₂ : IntegrableOn (fun x : Positive => x.val ^ (-2 : ℝ)) S positiveLebesgue :=
    (positive_rpow_tail ha (by norm_num : (-2 : ℝ) < -1)).1
  have he₁ : (∫ x in S, x.val ^ (-(3 / 2 : ℝ)) ∂positiveLebesgue) =
      2 * a ^ (-(1 / 2 : ℝ)) := by
    rw [(positive_rpow_tail ha (by norm_num : -(3 / 2 : ℝ) < -1)).2,
      show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
    ring
  have he₂ : (∫ x in S, x.val ^ (-2 : ℝ) ∂positiveLebesgue) = a⁻¹ := by
    rw [(positive_rpow_tail ha (by norm_num : (-2 : ℝ) < -1)).2,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  have hM : 0 < M := inv_pos.mpr (by linarith [lt_min hν (by norm_num : (-1 : ℝ) < 0)])
  let C₁ := c * A * (2 * Real.sqrt (N : ℝ))
  let C₂ := c * B * M
  have hWle : (∫ x in S, W x ∂positiveLebesgue) ≤ 1 :=
    (setIntegral_le_integral hWi' (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq hWe'
  have hKle : (∫ x in S, K x ∂positiveLebesgue) ≤ (N : ℝ) :=
    (setIntegral_le_integral hKi (Eventually.of_forall hKpos)).trans_eq hKe
  have hpart : (∫ x in S, c * (K x / x.val) ∂positiveLebesgue) ≤
      d + (c / w) * (N : ℝ) + C₁ * (2 * a ^ (-(1 / 2 : ℝ))) + C₂ * a⁻¹ := by
    calc
      _ ≤ ∫ x in S, d * W x + (c / w) * K x +
          C₁ * x.val ^ (-(3 / 2 : ℝ)) + C₂ * x.val ^ (-2 : ℝ) ∂positiveLebesgue :=
        setIntegral_mono_on hf
          (((hWi'.integrableOn.const_mul d).add (hKi.integrableOn.const_mul (c / w))).add
            (hI₁.const_mul C₁) |>.add (hI₂.const_mul C₂)) hS
          (fun x hx => laguerreDiagonal_decompose hν hN hw hA hB hlarge hsmall hc hd x hx)
      _ = d * (∫ x in S, W x ∂positiveLebesgue) +
          (c / w) * (∫ x in S, K x ∂positiveLebesgue) +
          C₁ * (2 * a ^ (-(1 / 2 : ℝ))) + C₂ * a⁻¹ := by
        let f₁ := fun x : Positive => d * W x
        let f₂ := fun x : Positive => (c / w) * K x
        let f₃ := fun x : Positive => C₁ * x.val ^ (-(3 / 2 : ℝ))
        let f₄ := fun x : Positive => C₂ * x.val ^ (-2 : ℝ)
        have hi₁ : IntegrableOn f₁ S positiveLebesgue := hWi'.integrableOn.const_mul d
        have hi₂ : IntegrableOn f₂ S positiveLebesgue := hKi.integrableOn.const_mul (c / w)
        have hi₃ : IntegrableOn f₃ S positiveLebesgue := hI₁.const_mul C₁
        have hi₄ : IntegrableOn f₄ S positiveLebesgue := hI₂.const_mul C₂
        let μ := positiveLebesgue.restrict S
        calc
          _ = integral μ (f₁ + f₂ + f₃) + integral μ f₄ :=
            integral_add ((hi₁.add hi₂).add hi₃) hi₄
          _ = (integral μ f₁ + integral μ f₂ + integral μ f₃) + integral μ f₄ := by
            have h12 : integral μ (f₁ + f₂) = integral μ f₁ + integral μ f₂ :=
              integral_add hi₁ hi₂
            have h123 : integral μ (f₁ + f₂ + f₃) = integral μ (f₁ + f₂) + integral μ f₃ :=
              integral_add (hi₁.add hi₂) hi₃
            rw [h123, h12]
          _ = _ := by
            change (∫ x in S, d * W x ∂positiveLebesgue) +
              (∫ x in S, c / w * K x ∂positiveLebesgue) +
              (∫ x in S, C₁ * x.val ^ (-(3 / 2 : ℝ)) ∂positiveLebesgue) +
              (∫ x in S, C₂ * x.val ^ (-2 : ℝ) ∂positiveLebesgue) = _
            simp only [integral_const_mul, he₁, he₂]
      _ ≤ _ := by
        simpa only [mul_one] using add_le_add (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hWle hd.le)
            (mul_le_mul_of_nonneg_left hKle (div_nonneg hc.le hw'.le))) (le_refl _)) (le_refl _)
  have hmass : (c / w) * (N : ℝ) = 2 / w := by
    dsimp [c]
    field_simp [hn.ne', hw'.ne']
  have hsmallterm : C₂ * a⁻¹ = d * B * M := by
    dsimp [C₂, a]
    field_simp [hc.ne', hd.ne']
  have hinv : a⁻¹ = (N : ℝ) * d / 2 := by
    dsimp [a, c]
    field_simp [hn.ne', hd.ne']
  have hmid : C₁ * (2 * a ^ (-(1 / 2 : ℝ))) ≤ 8 * A * Real.sqrt d := by
    have hroot : a ^ (-(1 / 2 : ℝ)) = Real.sqrt ((N : ℝ) * (d / 2)) := by
      rw [Real.rpow_neg ha.le, ← Real.inv_rpow ha.le, ← Real.sqrt_eq_rpow, hinv]
      congr 1
      ring
    have hrootle : a ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt (N : ℝ) * Real.sqrt d := by
      rw [hroot, Real.sqrt_mul hn.le]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    calc
      _ ≤ C₁ * (2 * (Real.sqrt (N : ℝ) * Real.sqrt d)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrootle (by norm_num))
          (by dsimp [C₁]; positivity)
      _ = _ := by
        dsimp [C₁, c]
        rw [show ∀ c A x y : ℝ, c * A * (2 * x) * (2 * (x * y)) = 4 * c * A * x ^ 2 * y
          from fun _ _ _ _ => by ring, Real.sq_sqrt hn.le]
        field_simp [hn.ne']
        ring
  obtain ⟨hI, hE⟩ := scaledInverseLaguerre_smallIntegral ν hN hd
  refine ⟨hI.mpr hf, ?_⟩
  rw [hE]
  calc
    _ ≤ d + 2 / w + C₁ * (2 * a ^ (-(1 / 2 : ℝ))) + d * B * M := by
      rw [← hsmallterm, ← hmass]
      exact hpart
    _ ≤ _ := by linarith

/-- Proposition 5.1 from the precise input in Lemma 5.3. -/
theorem uniformSmallParticles_of_wavefunctionBounds (h : LaguerreWavefunctionBounds) :
    UniformSmallParticles := by
  intro ν hν ε hε
  let w := max 1 (16 / ε)
  have hw : 1 ≤ w := le_max_left ..
  have hw' : 0 < w := zero_lt_one.trans_le hw
  obtain ⟨hA', B, hB, hsmall⟩ := h ν hν
  obtain ⟨A, hA, hlarge⟩ := hA' w hw
  let M := (min ν 0 + 1)⁻¹
  have hM : 0 < M := inv_pos.mpr (by linarith [lt_min hν (by norm_num : (-1 : ℝ) < 0)])
  have hBM : 0 < 1 + B * M := by positivity
  let d := min (ε / (4 * (1 + B * M))) ((ε / (32 * A)) ^ 2)
  have hd : 0 < d := lt_min (div_pos hε (by positivity)) (sq_pos_of_pos (div_pos hε (by positivity)))
  refine ⟨d, hd, fun N hN => ?_⟩
  obtain ⟨hi, he⟩ := scaledInverseLaguerre_smallIntegral_bound ν hν hw hA hB hlarge hsmall hN hd
  refine ⟨hi, he.trans_lt ?_⟩
  have h1 : d * (1 + B * M) ≤ ε / 4 := by
    have hh : d ≤ (ε / 4) / (1 + B * M) := by
      rw [div_div]
      change min (ε / (4 * (1 + B * M))) _ ≤ _
      exact min_le_left _ _
    exact (le_div_iff₀ hBM).mp hh
  have h2 : 2 / w ≤ ε / 8 := by
    apply (div_le_iff₀ hw').mpr
    have hh : 16 ≤ w * ε := (div_le_iff₀ hε).mp (le_max_right ..)
    nlinarith
  have h3 : 8 * A * Real.sqrt d ≤ ε / 4 := by
    have hdiv : 0 < ε / (32 * A) := div_pos hε (by positivity)
    have hh : Real.sqrt d ≤ ε / (32 * A) := by
      rw [← Real.sqrt_sq hdiv.le]
      exact Real.sqrt_le_sqrt (min_le_right ..)
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8 * A by positivity)
    have hx : 8 * A * (ε / (32 * A)) = ε / 4 := by
      field_simp [hA.ne']
      ring
    exact hm.trans_eq hx
  change d + 2 / w + 8 * A * Real.sqrt d + d * B * M < ε
  nlinarith

end InverseWishart
