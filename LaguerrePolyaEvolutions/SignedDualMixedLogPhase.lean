module

public import GLNSpde.Finite.LogDoobPhaseIto

/-! Comparison of the corrected reference phase with the canonical
logarithmic drift residual, using only the time prefix of the path. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory GLNSpde GLNSpde.Draft LaguerreGeneral.Internal
open scoped BigOperators NNReal

namespace LaguerrePolyaEvolutions

theorem adaptedTimePrimitive_eq_of_prefix {Ω Ω' : Type*}
    (f : Time → Ω → ℝ) (g : Time → Ω' → ℝ) (t : Time) (ω : Ω) (ω' : Ω')
    (h : ∀ r ≤ t, f r ω = g r ω') :
    adaptedTimePrimitive f t ω = adaptedTimePrimitive g t ω' := by
  unfold adaptedTimePrimitive
  congr 1
  funext m
  unfold uniformTimeWeightSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [h _ (uniformItoTime_le t m j (Finset.mem_range.mp hj).le)]

/-- A continuous cutoff correction gives the exact canonical residual on
each prefix on which the cutoff agrees with the drift correction. -/
theorem glLogPhase_eq_projection_of_prefix {n : ℕ} (θ : ℝ) (x ξ : Fin n → ℝ)
    {corr b : (Fin n → ℝ) → Fin n → ℝ} (hcorr : Continuous corr)
    (t : Time) (ω : ConstructedLogBrownianSpace n)
    (hb : ∀ r ≤ t, ∀ i, b (constructedIndependentLogBrownian θ x r ω) i =
      glLogDrift θ n + corr (constructedIndependentLogBrownian θ x r ω) i) :
    glLogPhase θ x ξ corr t ω = ∑ i, ξ i *
      (constructedIndependentLogBrownian θ x t ω i -
        constructedIndependentLogBrownian θ x 0 ω i -
        adaptedTimePrimitive (fun r η => b (constructedIndependentLogBrownian θ x r η) i) t ω) := by
  let X := constructedIndependentLogBrownian θ x
  let μ := glLogDrift θ n
  let K (i : Fin n) (r : Time) (η : ConstructedLogBrownianSpace n) := corr (X r η) i
  have hK (i : Fin n) : Continuous (fun r => K i r ω) :=
    ((continuous_apply i).comp hcorr).comp (constructedIndependentLogBrownian_continuous θ x ω)
  have hI (i : Fin n) : IntegrableOn (fun r : ℝ => K i r.toNNReal ω) (Ioc 0 (t : ℝ)) :=
    ((hK i).comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hconst : (∫ r in Ioc 0 (t : ℝ), μ) = μ * (t : ℝ) := by
    rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le t.coe_nonneg,
      sub_zero, smul_eq_mul, mul_comm]
  have hprim (i : Fin n) :
      adaptedTimePrimitive (fun r η => b (X r η) i) t ω =
        μ * (t : ℝ) + ∫ r in Ioc 0 (t : ℝ), K i r.toNNReal ω := by
    rw [adaptedTimePrimitive_eq_of_prefix _ (fun r η => μ + K i r η) t ω ω
      (fun r hr => hb r hr i),
      adaptedTimePrimitive_eq_integral _ ω (continuous_const.add (hK i)),
      integral_add (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (hI i), hconst]
  have hphase : adaptedTimePrimitive (glLogPhaseDrift θ x ξ corr) t ω =
      -(∑ i, ξ i * ∫ r in Ioc 0 (t : ℝ), K i r.toNNReal ω) := by
    rw [adaptedTimePrimitive_eq_integral _ ω (glLogPhaseDrift_continuous θ x ξ hcorr ω)]
    change (∫ r in Ioc 0 (t : ℝ), -∑ i, ξ i * K i r.toNNReal ω) = _
    rw [integral_neg, integral_finsetSum _ (fun i _ => (hI i).const_mul (ξ i))]
    simp_rw [integral_const_mul]
  rw [glLogPhase, hphase, constructedIndependentLogBrownian_zero]
  change (∑ i, ξ i * constructedLogBrownianDriver n i t ω) + _ =
    ∑ i, ξ i * (X t ω i - x i - adaptedTimePrimitive (fun r η => b (X r η) i) t ω)
  simp_rw [hprim, show ∀ i, X t ω i = x i + μ * (t : ℝ) +
      constructedLogBrownianDriver n i t ω from fun _ => rfl]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

end LaguerrePolyaEvolutions
