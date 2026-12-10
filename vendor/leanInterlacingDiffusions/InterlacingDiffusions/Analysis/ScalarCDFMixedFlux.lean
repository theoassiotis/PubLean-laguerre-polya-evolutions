module

public import InterlacingDiffusions.Analysis.ScalarScaleDerivativePDE
public import InterlacingDiffusions.Analysis.ScalarCDFDerivative
public import InterlacingDiffusions.Analysis.ScalarDualSpeedFlux

/-! The mixed cumulative derivative is proved by finite-rectangle FTC and
actual differentiation under a compact integral. Full primal/dual cumulative
laws retain all exterior endpoint atoms. No mixed derivative or dual spatial
derivative is assumed in the flux producer. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology Interval ENNReal

namespace InterlacingDiffusions

/-- Actual full primal CDF terminal differentiation from an interior density.
Only interior singleton masses vanish; exterior endpoint atoms remain allowed. -/
theorem hasDerivAt_measureReal_Iic_of_interior_density
    (μ : Measure ℝ) [IsFiniteMeasure μ] (I : Set ℝ) (hI : IsOpen I) (p : ℝ → ℝ)
    (hdensity : μ.restrict I = (volume.restrict I).withDensity (fun r => ENNReal.ofReal (p r)))
    (hp : ContinuousOn p I) (hpn : ∀ r ∈ I, 0 ≤ p r) {u : ℝ} (hu : u ∈ I) :
    HasDerivAt (fun r => μ.real (Iic r)) (p u) u := by
  have hmass (r : ℝ) (hr : r ∈ I) : μ.real (Iic r) = μ.real univ - μ.real (Ici r) := by
    have hatom := measure_singleton_eq_zero_of_interior_density μ I p hdensity hr
    have hz : μ.real ({r} : Set ℝ) = 0 := by simp only [measureReal_def,hatom,ENNReal.toReal_zero]
    have hh := measureReal_union_add_inter (μ := μ) (s := Iic r) (t := Ici r) measurableSet_Ici
    rw [Iic_union_Ici,inter_comm (Iic r) (Ici r),Ici_inter_Iic,Icc_self,hz,add_zero] at hh
    linarith
  have hd := (hasDerivAt_const u (μ.real univ)).sub
    (hasDerivAt_measureReal_Ici_of_interior_density μ I hI p hdensity hp hpn hu)
  have hd' : HasDerivAt (fun r => μ.real univ - μ.real (Ici r)) (p u) u := by
    simpa only [Pi.sub_def,zero_sub,neg_neg] using hd
  apply hd'.congr_of_eventuallyEq
  filter_upwards [hI.mem_nhds hu] with r hr using hmass r hr

/-- Two genuine cumulative derivatives and jointly continuous primal density
and source derivative prove the reversed-dual source derivative, by the checked
finite-rectangle FTC mixed-derivative theorem. -/
theorem hasDerivAt_reversed_dual_of_cumulative
    {S I : Set ℝ} (hS : IsOpen S) (hSC : OrdConnected S) (hI : IsOpen I)
    (F p phat dp : ℝ → ℝ → ℝ)
    (hterminal : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun v => F y v) (p y u) u)
    (hstart : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun r => F r u) (-phat u y) y)
    (hpstart : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun r => p r u) (dp y u) y)
    (hp : ContinuousOn (uncurry p) (I ×ˢ S))
    (hdp : ContinuousOn (uncurry dp) (I ×ˢ S))
    {u y : ℝ} (hu : u ∈ S) (hy : y ∈ I) :
    HasDerivAt (fun v => phat v y) (-dp y u) u := by
  have hp' : ContinuousOn (fun q : ℝ × ℝ => p q.2 q.1) (S ×ˢ I) :=
    hp.comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩)
  have hdp' : ContinuousOn (fun q : ℝ × ℝ => dp q.2 q.1) (S ×ˢ I) :=
    hdp.comp continuous_swap.continuousOn (fun _ h => ⟨h.2,h.1⟩)
  have hm := Analysis.hasDerivAt_time_of_space_derivative hS hSC hI
    hterminal hstart hpstart hp' hdp' hu hy
  simpa only [Pi.neg_def,neg_neg] using hm.neg

/-- The literal C block is the genuine terminal derivative of the normalized
dual speed-density. The mixed interchange is discharged from actual cumulative
and primal-source derivatives, rather than supplied as a hypothesis. -/
theorem hasDerivAt_normalized_dual_C_of_cumulative
    {S I : Set ℝ} (hS : IsOpen S) (hSC : OrdConnected S) (hI : IsOpen I)
    (F p phat dp : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (hterminal : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun v => F y v) (p y u) u)
    (hstart : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun r => F r u) (-phat u y) y)
    (hpstart : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun r => p r u) (dp y u) y)
    (hp : ContinuousOn (uncurry p) (I ×ˢ S))
    (hdp : ContinuousOn (uncurry dp) (I ×ˢ S))
    {u y : ℝ} (hu : u ∈ S) (hy : y ∈ I) (hmy : mhat y ≠ 0)
    (hmu : ∀ v ∈ S, mhat v ≠ 0)
    (hsym : ∀ v ∈ S, phat v y * mhat v = phat y v * mhat y) :
    HasDerivAt (fun v => phat y v / mhat v) (diffusionTerminalC p mhat y u) u := by
  have hd := hasDerivAt_reversed_dual_of_cumulative hS hSC hI F p phat dp
    hterminal hstart hpstart hp hdp hu hy
  have hn := hasDerivAt_normalized_dual_speed phat mhat y u (-dp y u) hmy
    (Filter.Eventually.mono (hS.mem_nhds hu) fun v hv => hmu v hv)
    (Filter.Eventually.mono (hS.mem_nhds hu) fun v hv => hsym v hv) hd
  apply hn.congr_deriv
  rw [diffusionTerminalC,(hpstart u hu y hy).deriv]
  simp only [div_eq_mul_inv]
  ring

/-- Full primal and dual laws produce the true C terminal flux. Interior
density restrictions leave all endpoint atoms unrestricted, including a left
absorbing atom in the actual primal cumulative law. -/
theorem hasDerivAt_normalized_dual_C_of_full_laws
    {S I : Set ℝ} (hS : IsOpen S) (hSC : OrdConnected S) (hI : IsOpen I)
    (P Phat : ℝ → Measure ℝ) (F p phat dp : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (hPfinite : ∀ y ∈ I, IsFiniteMeasure (P y))
    (hPhatfinite : ∀ u ∈ S, IsFiniteMeasure (Phat u))
    (hpDensity : ∀ y ∈ I, (P y).restrict S =
      (volume.restrict S).withDensity (fun u => ENNReal.ofReal (p y u)))
    (hdualDensity : ∀ u ∈ S, (Phat u).restrict I =
      (volume.restrict I).withDensity (fun y => ENNReal.ofReal (phat u y)))
    (hCDF : ∀ y ∈ I, ∀ u ∈ S, F y u = (P y).real (Iic u))
    (hduality : ∀ u ∈ S, ∀ y ∈ I, F y u = (Phat u).real (Ici y))
    (hp : ContinuousOn (uncurry p) (I ×ˢ S))
    (hpn : ∀ y ∈ I, ∀ u ∈ S, 0 ≤ p y u)
    (hphat : ∀ u ∈ S, ContinuousOn (phat u) I)
    (hphatn : ∀ u ∈ S, ∀ y ∈ I, 0 ≤ phat u y)
    (hpstart : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun r => p r u) (dp y u) y)
    (hdp : ContinuousOn (uncurry dp) (I ×ˢ S))
    {u y : ℝ} (hu : u ∈ S) (hy : y ∈ I) (hmy : mhat y ≠ 0)
    (hmu : ∀ v ∈ S, mhat v ≠ 0)
    (hsym : ∀ v ∈ S, phat v y * mhat v = phat y v * mhat y) :
    HasDerivAt (fun v => phat y v / mhat v) (diffusionTerminalC p mhat y u) u := by
  have hterminal (v : ℝ) (hv : v ∈ S) (r : ℝ) (hr : r ∈ I) :
      HasDerivAt (fun z => F r z) (p r v) v := by
    let _ := hPfinite r hr
    have hpr : ContinuousOn (p r) S :=
      hp.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hr,hz⟩)
    apply (hasDerivAt_measureReal_Iic_of_interior_density (P r) S hS (p r)
      (hpDensity r hr) hpr (hpn r hr) hv).congr_of_eventuallyEq
    filter_upwards [hS.mem_nhds hv] with z hz using hCDF r hr z hz
  have hstart (v : ℝ) (hv : v ∈ S) (r : ℝ) (hr : r ∈ I) :
      HasDerivAt (fun z => F z v) (-phat v r) r := by
    let _ := hPhatfinite v hv
    exact hasDerivAt_cumulative_of_full_dual_density F phat Phat v I hI
      (hdualDensity v hv) (hphat v hv) (hphatn v hv) (hduality v hv) hr
  exact hasDerivAt_normalized_dual_C_of_cumulative hS hSC hI F p phat dp mhat
    hterminal hstart hpstart hp hdp hu hy hmy hmu hsym

/-- Finite interior C-row FTC. Continuity of the actual primal source
derivative supplies integrability; neither a mixed identity nor a dual
derivative nor the desired integral evaluation is assumed. -/
theorem integral_C_eq_normalized_dual_sub_of_cumulative
    {S I : Set ℝ} (hS : IsOpen S) (hSC : OrdConnected S) (hI : IsOpen I)
    (F p phat dp : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (hterminal : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun v => F y v) (p y u) u)
    (hstart : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun r => F r u) (-phat u y) y)
    (hpstart : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun r => p r u) (dp y u) y)
    (hp : ContinuousOn (uncurry p) (I ×ˢ S))
    (hdp : ContinuousOn (uncurry dp) (I ×ˢ S))
    {a b y : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hy : y ∈ I) (hmy : mhat y ≠ 0)
    (hmu : ∀ v ∈ S, mhat v ≠ 0)
    (hsym : ∀ v ∈ S, phat v y * mhat v = phat y v * mhat y) :
    (∫ u in a..b, diffusionTerminalC p mhat y u) = phat y b / mhat b - phat y a / mhat a := by
  have hseg := hSC.uIcc_subset ha hb
  have hc : ContinuousOn (diffusionTerminalC p mhat y) (uIcc a b) := by
    have hd : ContinuousOn (fun u => dp y u) (uIcc a b) :=
      hdp.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hy,hseg h⟩)
    apply (continuousOn_const.mul hd).congr
    intro u hu
    exact congrArg (fun r => -(mhat y)⁻¹ * r) (hpstart u (hseg hu) y hy).deriv
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _u hu => hasDerivAt_normalized_dual_C_of_cumulative hS hSC hI F p phat dp mhat
      hterminal hstart hpstart hp hdp (hseg hu) hy hmy hmu hsym) hc.intervalIntegrable

/-- Finite-interval C-row FTC allowing physical endpoints outside the open
terminal derivative domain. The genuine normalized dual trace and actual C
integrability are explicit endpoint inputs; all interior flux derivatives are
proved from cumulative differentiation by the preceding theorem. -/
theorem integral_C_eq_normalized_dual_sub_of_trace
    {S I : Set ℝ} (hS : IsOpen S) (hSC : OrdConnected S) (hI : IsOpen I)
    (F p phat dp : ℝ → ℝ → ℝ) (mhat : ℝ → ℝ)
    (hterminal : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun v => F y v) (p y u) u)
    (hstart : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun r => F r u) (-phat u y) y)
    (hpstart : ∀ u ∈ S, ∀ y ∈ I, HasDerivAt (fun r => p r u) (dp y u) y)
    (hp : ContinuousOn (uncurry p) (I ×ˢ S))
    (hdp : ContinuousOn (uncurry dp) (I ×ˢ S))
    {a b y : ℝ} (hab : a ≤ b) (hseg : Ioo a b ⊆ S) (hy : y ∈ I) (hmy : mhat y ≠ 0)
    (hmu : ∀ v ∈ S, mhat v ≠ 0)
    (hsym : ∀ v ∈ S, phat v y * mhat v = phat y v * mhat y)
    (htrace : ContinuousOn (fun u => phat y u / mhat u) (Icc a b))
    (hint : IntervalIntegrable (diffusionTerminalC p mhat y) volume a b) :
    (∫ u in a..b, diffusionTerminalC p mhat y u) = phat y b / mhat b - phat y a / mhat a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab htrace
    (fun _u hu => hasDerivAt_normalized_dual_C_of_cumulative hS hSC hI F p phat dp mhat
      hterminal hstart hpstart hp hdp (hseg hu) hy hmy hmu hsym) hint

end InterlacingDiffusions
