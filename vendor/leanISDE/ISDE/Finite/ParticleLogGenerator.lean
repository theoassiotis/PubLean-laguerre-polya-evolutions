import ISDE.Finite.StrictDoobLogCoordinates
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The formal generator on logarithmic particle phases within the open
strict chamber, and smooth compact tests agreeing with these phases locally. -/

open Filter Set
open scoped BigOperators ContDiff Topology

namespace ISDE.Finite

variable {N : ℕ}

/-- A projection of the particle logarithms centered at a fixed row. -/
noncomputable def particleLogPhase (θ z₀ z : Fin N → ℝ) : ℝ :=
  ∑ i, θ i * (Real.log (z i) - Real.log (z₀ i))

/-- The corresponding projection of the drift in logarithmic coordinates. -/
noncomputable def particleLogDirectionalDrift (η : ℝ) (θ z : Fin N → ℝ) : ℝ :=
  ∑ i, θ i * unscaledParticleLogDrift η z i

theorem contDiffAt_particleLogPhase (θ z₀ : Fin N → ℝ) {z : Fin N → ℝ}
    (hz : z ∈ strictPositiveFiniteChamber N) :
    ContDiffAt ℝ ∞ (particleLogPhase θ z₀) z := by
  unfold particleLogPhase
  apply ContDiffAt.sum
  intro i _
  have hi : ContDiffAt ℝ ∞ (fun w : Fin N → ℝ => w i) z :=
    (ContinuousLinearMap.proj (R := ℝ) i : (Fin N → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
  exact contDiffAt_const.mul ((hi.log (hz.2 i).ne').sub contDiffAt_const)

theorem continuousOn_particleLogDirectionalDrift (η : ℝ) (θ : Fin N → ℝ) :
    ContinuousOn (particleLogDirectionalDrift η θ) (strictPositiveFiniteChamber N) := by
  unfold particleLogDirectionalDrift
  exact continuousOn_finsetSum _ fun i _ => (continuousOn_unscaledParticleLogDrift η i).const_mul _

private theorem particleLogPhase_update (θ z₀ z : Fin N → ℝ) (i : Fin N) (u : ℝ) :
    particleLogPhase θ z₀ (Function.update z i u) =
      particleLogPhase θ z₀ z + θ i * (Real.log u - Real.log (z i)) := by
  classical
  have hs : (∑ j ∈ Finset.univ.erase i, θ j *
      (Real.log (Function.update z i u j) - Real.log (z₀ j))) =
      ∑ j ∈ Finset.univ.erase i, θ j * (Real.log (z j) - Real.log (z₀ j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hd (w : Fin N → ℝ) :
      particleLogPhase θ z₀ w =
        (∑ j ∈ Finset.univ.erase i, θ j * (Real.log (w j) - Real.log (z₀ j))) +
          θ i * (Real.log (w i) - Real.log (z₀ i)) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  rw [hd (Function.update z i u), hd z, hs, Function.update_self]
  ring

private theorem particleLogPhase_update_contDiffAt (θ z₀ z : Fin N → ℝ) (i : Fin N)
    (hz : z i ≠ 0) :
    ContDiffAt ℝ 2 (fun u => particleLogPhase θ z₀ (Function.update z i u)) (z i) := by
  simp_rw [particleLogPhase_update]
  exact contDiffAt_const.add
    (contDiffAt_const.mul ((Real.contDiffAt_log.mpr hz).sub contDiffAt_const))

private theorem deriv_particleLogPhase_update (θ z₀ z : Fin N → ℝ) (i : Fin N)
    (u : ℝ) (hu : u ≠ 0) :
    deriv (fun v => particleLogPhase θ z₀ (Function.update z i v)) u = θ i * u⁻¹ := by
  simp_rw [particleLogPhase_update]
  exact (((Real.hasDerivAt_log hu).sub_const _).const_mul (θ i) |>.const_add _).deriv

private theorem iteratedDeriv_two_particleLogPhase_update (θ z₀ z : Fin N → ℝ) (i : Fin N)
    (hz : z i ≠ 0) :
    iteratedDeriv 2 (fun u => particleLogPhase θ z₀ (Function.update z i u)) (z i) =
      -(θ i) / (z i)^2 := by
  have he : deriv (fun u => particleLogPhase θ z₀ (Function.update z i u)) =ᶠ[𝓝 (z i)]
      fun u => θ i * u⁻¹ :=
    (eventually_ne_nhds hz).mono fun u hu => deriv_particleLogPhase_update θ z₀ z i u hu
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq, ((hasDerivAt_inv hz).const_mul (θ i)).deriv]
  simp only [div_eq_mul_inv, mul_neg, neg_mul]

private theorem unscaledInteractingGenerator_particleLogPhase_comp
    (η : ℝ) (θ z₀ : Fin N → ℝ) {z : Fin N → ℝ} (hz : z ∈ strictPositiveFiniteChamber N)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    unscaledInteractingGenerator η (fun w => f (particleLogPhase θ z₀ w)) z =
      particleLogDirectionalDrift η θ z * deriv f (particleLogPhase θ z₀ z) +
        (∑ i, θ i ^ 2) / 2 * iteratedDeriv 2 f (particleLogPhase θ z₀ z) := by
  let Φ := particleLogPhase θ z₀
  let d := deriv f (Φ z)
  let dd := iteratedDeriv 2 f (Φ z)
  have hD (i : Fin N) :
      deriv (fun u => f (Φ (Function.update z i u))) (z i) = d * (θ i * (z i)⁻¹) := by
    let g (u : ℝ) := Φ (Function.update z i u)
    have hg := particleLogPhase_update_contDiffAt θ z₀ z i (hz.2 i).ne'
    change deriv (f ∘ g) (z i) = _
    rw [deriv_comp _ (hf.differentiable (by norm_num) _)
      (hg.differentiableAt (by norm_num)), deriv_particleLogPhase_update θ z₀ z i _ (hz.2 i).ne']
    simp [d, Φ]
  have hDD (i : Fin N) :
      iteratedDeriv 2 (fun u => f (Φ (Function.update z i u))) (z i) =
        dd * (θ i * (z i)⁻¹)^2 + d * (-(θ i) / (z i)^2) := by
    let g (u : ℝ) := Φ (Function.update z i u)
    have hg := particleLogPhase_update_contDiffAt θ z₀ z i (hz.2 i).ne'
    change iteratedDeriv 2 (f ∘ g) (z i) = _
    rw [iteratedDeriv_comp_two hf.contDiffAt hg,
      deriv_particleLogPhase_update θ z₀ z i _ (hz.2 i).ne',
      iteratedDeriv_two_particleLogPhase_update θ z₀ z i (hz.2 i).ne']
    simp [d, dd, Φ]
  change unscaledInteractingGenerator η (fun w => f (Φ w)) z =
    particleLogDirectionalDrift η θ z * d + (∑ i, θ i ^ 2) / 2 * dd
  simp only [unscaledInteractingGenerator, hD, hDD,
    particleLogDirectionalDrift, Finset.sum_mul, div_eq_mul_inv, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold unscaledParticleLogDrift
  field_simp [(hz.2 i).ne']
  ring

/-- The exact generator of a linear projection of the logarithmic coordinates. -/
theorem unscaledInteractingGenerator_particleLogPhase (η : ℝ) (θ z₀ : Fin N → ℝ)
    {z : Fin N → ℝ} (hz : z ∈ strictPositiveFiniteChamber N) :
    unscaledInteractingGenerator η (particleLogPhase θ z₀) z =
      particleLogDirectionalDrift η θ z := by
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using
    unscaledInteractingGenerator_particleLogPhase_comp η θ z₀ hz (fun u : ℝ => u) contDiff_id

/-- The strict generator on the logarithmic cosine test. -/
theorem unscaledInteractingGenerator_cos_particleLogPhase (η : ℝ) (θ z₀ : Fin N → ℝ)
    {z : Fin N → ℝ} (hz : z ∈ strictPositiveFiniteChamber N) :
    unscaledInteractingGenerator η (fun w => Real.cos (particleLogPhase θ z₀ w)) z =
      -particleLogDirectionalDrift η θ z * Real.sin (particleLogPhase θ z₀ z) -
        (∑ i, θ i ^ 2) / 2 * Real.cos (particleLogPhase θ z₀ z) := by
  rw [unscaledInteractingGenerator_particleLogPhase_comp η θ z₀ hz _ Real.contDiff_cos,
    iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_cos', deriv.fun_neg, Real.deriv_sin]
  ring

/-- The strict generator on the logarithmic sine test. -/
theorem unscaledInteractingGenerator_sin_particleLogPhase (η : ℝ) (θ z₀ : Fin N → ℝ)
    {z : Fin N → ℝ} (hz : z ∈ strictPositiveFiniteChamber N) :
    unscaledInteractingGenerator η (fun w => Real.sin (particleLogPhase θ z₀ w)) z =
      particleLogDirectionalDrift η θ z * Real.cos (particleLogPhase θ z₀ z) -
        (∑ i, θ i ^ 2) / 2 * Real.sin (particleLogPhase θ z₀ z) := by
  rw [unscaledInteractingGenerator_particleLogPhase_comp η θ z₀ hz _ Real.contDiff_sin,
    iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]
  ring

/-- The source generator only uses the germ of its test function. -/
theorem unscaledInteractingGenerator_congr_of_eventuallyEq (η : ℝ)
    {f g : (Fin N → ℝ) → ℝ} {z : Fin N → ℝ} (h : f =ᶠ[𝓝 z] g) :
    unscaledInteractingGenerator η f z = unscaledInteractingGenerator η g z := by
  unfold unscaledInteractingGenerator
  apply Finset.sum_congr rfl
  intro i _
  have hu := (contDiff_update_coordinate z i).continuous.continuousAt (x := z i)
  have h' : (fun r => f (Function.update z i r)) =ᶠ[𝓝 (z i)]
      fun r => g (Function.update z i r) :=
    h.comp_tendsto (by simpa only [Function.update_eq_self] using hu.tendsto)
  rw [h'.iteratedDeriv_eq 2, h'.deriv_eq]

/-- A smooth test on the strict chamber agrees near any designated compact
subset with a global smooth test whose closed support is compactly contained
in the chamber. -/
theorem exists_contDiff_strictParticleCutoff {K : Set (Fin N → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ strictPositiveFiniteChamber N)
    (F : (Fin N → ℝ) → ℝ)
    (hF : ∀ z ∈ strictPositiveFiniteChamber N, ContDiffAt ℝ ∞ F z) :
    ∃ f : (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ strictPositiveFiniteChamber N ∧
      ∀ z ∈ K, f =ᶠ[𝓝 z] F := by
  obtain ⟨V, hVo, hKV, hVU, hVcomp⟩ :=
    exists_open_between_and_isCompact_closure hK (isOpen_strictPositiveFiniteChamber N) hKU
  obtain ⟨W, hWo, hKW, hWV, _⟩ := exists_open_between_and_isCompact_closure hK hVo hKV
  obtain ⟨ψ, hψc, _, hψsupp, hψone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo (isClosed_closure (s := W)) hWV
  let f (z : Fin N → ℝ) := ψ z * F z
  have hψtop : tsupport ψ = closure V := by
    change closure (Function.support ψ) = closure V
    rw [hψsupp]
  have hsub : tsupport f ⊆ closure V := by
    rw [← hψtop]
    exact tsupport_mul_subset_left
  refine ⟨f, ?_, hVcomp.of_isClosed_subset isClosed_closure hsub, hsub.trans hVU, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ closure V
    · exact hψc.contDiffAt.mul (hF z (hVU hz))
    · have hzero : ψ =ᶠ[𝓝 z] (fun _ => 0) :=
        notMem_tsupport_iff_eventuallyEq.mp (hψtop ▸ hz)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp only [f, hy, zero_mul]
  · intro z hz
    filter_upwards [hWo.mem_nhds (hKW hz)] with y hy
    simp only [f, (hψone y).mp (subset_closure hy), one_mul]

end ISDE.Finite
