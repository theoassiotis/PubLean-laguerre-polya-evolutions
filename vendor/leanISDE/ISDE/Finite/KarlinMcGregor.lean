import ISDE.Finite.AlternatingTransitionTests
import ISDE.Finite.CollisionTimeCancellation
import ISDE.Finite.RestrictedDensityTests
import ISDE.Finite.ScalarTailIntertwining
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IntermediateValue

/-! The killed independent diffusion in equation (78) of arXiv:2408.00717v2.
Alternation removes exactly the paths that have collided by the terminal time. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal
open InterlacingDiffusions (determinantKernel)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem measurableSet_collisions_affine (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {N : ℕ} (x : Fin N → ℝ) (t : ℝ≥0) :
    MeasurableSet (collisionObservationEvent (independentAffineProcess D b x) t) :=
  (independentAffineDriverFiltration D N).le t _
    (measurableSet_collisionObservationEvent (independentAffineProcess D b x)
      (independentAffineDriverFiltration D N) (measurable_independentAffineProcess_natural D b x) t)

/-- The literal surviving terminal law, after killing the independent affine
system at its first equality of two distinct coordinates. -/
noncomputable def independentAffineKilledTransitionLaw (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {N : ℕ} (x : Fin N → ℝ) (t : ℝ≥0) : Measure (Fin N → ℝ) :=
  ((Measure.pi fun _ : Fin N => P).restrict
      (collisionObservationEvent (independentAffineProcess D b x) t)ᶜ).map
    (independentAffineProcess D b x t)

instance isFiniteMeasure_independentAffineKilledTransitionLaw (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {N : ℕ} (x : Fin N → ℝ) (t : ℝ≥0) :
    IsFiniteMeasure (independentAffineKilledTransitionLaw D b x t) := by
  unfold independentAffineKilledTransitionLaw
  infer_instance

theorem strictAnti_of_noCollision {N : ℕ} {T : ℝ≥0} {Y : ℝ≥0 → Fin N → ℝ}
    (hY : Continuous Y) (hzero : StrictAnti (Y 0))
    (hno : ¬ ∃ t : ℝ≥0, t ≤ T ∧ ∃ i j : Fin N, i ≠ j ∧ Y t i = Y t j) :
    StrictAnti (Y T) := by
  intro i j hij
  by_contra! hbad
  let q (t : ℝ) := Y t.toNNReal i - Y t.toNNReal j
  have hq : Continuous q := ((continuous_apply i).comp (hY.comp continuous_real_toNNReal)).sub
    ((continuous_apply j).comp (hY.comp continuous_real_toNNReal))
  have hlo : q (T : ℝ) ≤ 0 := by
    simpa only [q, Real.toNNReal_coe] using sub_nonpos.mpr hbad
  have hhi : 0 ≤ q 0 := by
    simpa only [q, Real.toNNReal_zero] using sub_nonneg.mpr (hzero hij).le
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' T.coe_nonneg hq.continuousOn ⟨hlo,hhi⟩
  have hrt : r.toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]
    exact hr.2
  exact hno ⟨r.toNNReal, hrt, i, j, hij.ne, sub_eq_zero.mp he⟩

/-- The surviving independent process remains strictly ordered and is
strictly positive at each positive terminal time. -/
theorem ae_independentAffineKilledTransitionLaw_mem_chamber (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) {N : ℕ} (x : Fin N → ℝ) (hx : StrictAnti x) (hx0 : ∀ i, 0 ≤ x i)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ y ∂independentAffineKilledTransitionLaw D b x t, y ∈ strictPositiveFiniteChamber N := by
  let μ := Measure.pi (fun _ : Fin N => P)
  let X := independentAffineProcess D b x
  let A := collisionObservationEvent X t
  have hA : MeasurableSet A := measurableSet_collisions_affine D b x t
  have hX : Measurable (X t) := measurable_independentAffineProcess D b x t
  have hX0 : ∀ᵐ w ∂μ, X 0 w = x := by
    have hi (i : Fin N) : ∀ᵐ w ∂μ, X 0 w i = x i :=
      (measurePreserving_eval (fun _ : Fin N => P) i).quasiMeasurePreserving.ae
        (ae_scalarAffineProcess_initial b (x i) (D.brownian 0).cont (D.brownian 0).eval_zero_ae_eq_zero)
    exact (ae_all_iff.mpr hi).mono fun _ hw => funext hw
  have hXpos : ∀ᵐ w ∂μ, ∀ i, 0 < X t w i := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin N => P) i).quasiMeasurePreserving.ae
      ((ae_scalarAffineProcess_pos b (hx0 i) (D.brownian 0).cont).mono fun w hw => hw t ht)
  change ∀ᵐ y ∂(μ.restrict Aᶜ).map (X t), y ∈ strictPositiveFiniteChamber N
  apply (ae_map_iff (μ := μ.restrict Aᶜ) hX.aemeasurable
    (isOpen_strictPositiveFiniteChamber N).measurableSet).mpr
  filter_upwards [ae_restrict_mem (μ := μ) hA.compl, ae_restrict_of_ae hX0,
    ae_restrict_of_ae hXpos, ae_restrict_of_ae (ae_continuous_independentAffineProcess D b x)] with w hw h0 hp hc
  have hno := fun h => hw ((mem_collisionObservationEvent_iff X t w hc).mpr h)
  have hinit : StrictAnti (X 0 w) := by rw [h0]; exact hx
  exact ⟨strictAnti_of_noCollision hc hinit hno, hp⟩

private theorem integrable_determinant_of_densities {N : ℕ} (p : Fin N → ℝ → ℝ)
    (hi : ∀ i, Integrable (p i)) : Integrable (fun y : Fin N → ℝ => (Matrix.of fun i j => p i (y j)).det) := by
  classical
  have hI (σ : Equiv.Perm (Fin N)) : Integrable (fun y : Fin N → ℝ => ∏ i, p (σ i) (y i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod fun i => hi (σ i)
  have hdet (y : Fin N → ℝ) : (Matrix.of fun i j => p i (y j)).det =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, p (σ i) (y i)) := by
    rw [Matrix.det_apply']
    rfl
  simp_rw [hdet]
  exact integrable_finsetSum univ (fun σ _ => (hI σ).const_mul _)

set_option maxHeartbeats 1500000 in
/-- The Karlin–McGregor density for the actual independent scalar diffusions
of (77), killed upon collision. The density is first shown to be real and
nonnegative almost everywhere on the simple positive chamber. -/
theorem independentAffineKilledTransitionLaw_eq_determinant_density
    (D : SourceBrownianBasis 1 Ω P) (η : ℝ) {N : ℕ} (x : Fin N → ℝ)
    (hx : StrictAnti x) (hx0 : ∀ i, 0 ≤ x i) (t : ℝ≥0) (ht : 0 < t) :
    let p := scalarRankTransitionDensity D η N t ht
    (∀ᵐ y ∂volume.restrict (strictPositiveFiniteChamber N),
      0 ≤ determinantKernel p x y) ∧
      independentAffineKilledTransitionLaw D (1-η/2-(N : ℝ)) x t =
        (volume.restrict (strictPositiveFiniteChamber N)).withDensity
          (fun y => ENNReal.ofReal (determinantKernel p x y)) := by
  let b := 1-η/2-(N : ℝ)
  let μ := Measure.pi (fun _ : Fin N => P)
  let X := independentAffineProcess D b x
  let A := collisionObservationEvent X t
  let K := independentAffineKilledTransitionLaw D b x t
  let U := strictPositiveFiniteChamber N
  let p := scalarRankTransitionDensity D η N t ht
  let w := fun y => determinantKernel p x y
  change (∀ᵐ y ∂volume.restrict U, 0 ≤ w y) ∧ K = (volume.restrict U).withDensity (fun y => ENNReal.ofReal (w y))
  have hp (i : Fin N) : Measurable (p (x i)) :=
    (measurable_scalarAffineTransitionDensity D b t ht).comp (measurable_const.prodMk measurable_id)
  have hpi (i : Fin N) : Integrable (p (x i)) := integrable_scalarRankTransitionDensity D η N t ht (x i)
  have hn (i : Fin N) (z : ℝ) : 0 ≤ p (x i) z :=
    scalarAffineTransitionDensity_nonneg D b t ht (x i).toNNReal z
  have hw : Measurable w := (continuous_id.matrix_det : Continuous (Matrix.det : Matrix (Fin N) (Fin N) ℝ → ℝ)).measurable.comp <|
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => (hp i).comp (measurable_pi_apply j)
  have hwi : IntegrableOn w U := (integrable_determinant_of_densities _ hpi).integrableOn
  have hKU : ∀ᵐ y ∂K, y ∈ U := ae_independentAffineKilledTransitionLaw_mem_chamber D b x hx hx0 ht
  apply nonneg_and_eq_withDensity_restrict_of_tests K volume (isOpen_strictPositiveFiniteChamber N)
    hKU w hw hwi
  intro g hg hbound hg0
  obtain ⟨C, hC⟩ := hbound
  let a := alternatingChamberTest g
  have hac : Continuous a := continuous_alternatingChamberTest hg
  have hab : ∀ y, ‖a y‖ ≤ (N.factorial : ℝ) * C := norm_alternatingChamberTest_le hC
  let aB : (Fin N → ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨a,hac⟩
    (2*((N.factorial : ℝ)*C)) (fun y z => by
      rw [dist_eq_norm]
      change ‖a y-a z‖ ≤ 2*((N.factorial : ℝ)*C)
      exact (norm_sub_le _ _).trans (by linarith [hab y, hab z]))
  have hTie (s : ℝ≥0) (y : Fin N → ℝ) (htie : ∃ i j, i ≠ j ∧ y i = y j) :
      (∫ z, aB z ∂Measure.pi (fun i => scalarAffineTransitionKernel D b s (y i))) = 0 := by
    obtain ⟨i,j,hij,he⟩ := htie
    exact integral_pi_transition_eq_zero_of_tie D b s hac.measurable (alternatingChamberTest_comp_perm g) hij he
  have hkill := setIntegral_independentAffineProcess_collision_eq_zero D b x t aB hTie
  have hA : MeasurableSet A := measurableSet_collisions_affine D b x t
  have hX : Measurable (X t) := measurable_independentAffineProcess D b x t
  have hia : Integrable (fun u => a (X t u)) μ :=
    (integrable_const ((N.factorial : ℝ)*C)).mono' (hac.measurable.comp hX).aestronglyMeasurable
      (Eventually.of_forall fun u => hab (X t u))
  have hcomp := integral_add_compl hA hia
  change (∫ u in A, a (X t u) ∂μ) = 0 at hkill
  rw [hkill, zero_add] at hcomp
  let ν (i : Fin N) := scalarAffineTransitionKernel D b t (x i)
  have hν (i : Fin N) : ν i = volume.withDensity (fun y => ENNReal.ofReal (p (x i) y)) := by
    have h := scalarAffineTransitionKernel_eq_withDensity D b t ht (x i).toNNReal
    rw [Real.coe_toNNReal _ (hx0 i)] at h
    exact h
  have hmap : μ.map (X t) = Measure.pi ν := map_independentAffineProcess_eq_pi_transition D b x t
  calc
    (∫ y, g y ∂K) = ∫ y, a y ∂K := by
      apply integral_congr_ae
      exact hKU.mono fun _ hy => (alternatingChamberTest_eq_on_chamber g hg0 hy).symm
    _ = ∫ y, a y ∂Measure.pi ν := by
      change (∫ y, a y ∂(μ.restrict Aᶜ).map (X t)) = _
      rw [integral_map hX.aemeasurable hac.aestronglyMeasurable, hcomp, ← hmap,
        integral_map hX.aemeasurable hac.aestronglyMeasurable]
    _ = ∫ y, w y * g y := integral_alternatingChamberTest_eq_determinant
      (fun i => p (x i)) hp hpi hn ν hν g hg.measurable C hC
    _ = ∫ y in U, w y * g y := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      simp [hg0 y hy]

/-- On the positive chamber Lebesgue measure ignores ties and zero faces. -/
theorem positiveChamberLebesgue_eq_strictPositive (N : ℕ) :
    positiveChamberLebesgue N = volume.restrict (strictPositiveFiniteChamber N) := by
  unfold positiveChamberLebesgue strictPositiveFiniteChamber
  apply Measure.restrict_congr_set
  have hinj : ∀ᵐ y : Fin N → ℝ ∂volume, Function.Injective y := by
    rw [volume_pi]
    exact InterlacingDiffusions.ae_injective_tuple volume N
  have hne : ∀ᵐ y : Fin N → ℝ ∂volume, ∀ i, y i ≠ 0 := by
    rw [volume_pi]
    exact eventually_all.mpr fun i => Measure.ae_eval_ne (fun _ => volume) i 0
  filter_upwards [hinj, hne] with y hy hz
  exact propext ⟨fun hm => ⟨hm.1.strictAnti_of_injective hy, fun i => lt_of_le_of_ne (hm.2 i) (hz i).symm⟩,
    fun hm => ⟨hm.1.antitone, fun i => (hm.2 i).le⟩⟩

/-- Continuity promotes the real killed determinant's nonnegativity
from almost everywhere to every point of the simple positive chamber. -/
theorem scalarRankTransitionDeterminant_nonneg (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) {N : ℕ} (t : ℝ≥0) (ht : 0 < t) (x y : Fin N → ℝ)
    (hx : x ∈ strictPositiveFiniteChamber N) (hy : y ∈ strictPositiveFiniteChamber N) :
    0 ≤ determinantKernel (scalarRankTransitionDensity D η N t ht) x y := by
  let U := strictPositiveFiniteChamber N
  let w := determinantKernel (scalarRankTransitionDensity D η N t ht) x
  have hneg := (independentAffineKilledTransitionLaw_eq_determinant_density D η x hx.1
    (fun i => (hx.2 i).le) t ht).1
  have hc : ContinuousOn w U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    let f (z : U) : ℝ≥0 × Ioi (0:ℝ) := ((x i).toNNReal, ⟨z.val j, z.property.2 j⟩)
    have hf : Continuous f := continuous_const.prodMk
      (((continuous_apply j).comp continuous_subtype_val).subtype_mk fun z => z.property.2 j)
    exact (continuous_scalarAffineTransitionDensity_positive D (1-η/2-(N : ℝ)) t ht).comp hf
  have he : (fun z => max (w z) 0) =ᵐ[volume.restrict U] w :=
    hneg.mono fun _ hz => max_eq_left hz
  have heq := Measure.eqOn_open_of_ae_eq he (isOpen_strictPositiveFiniteChamber N)
    (hc.sup continuousOn_const) hc hy
  exact (le_max_right _ _).trans_eq heq

end ISDE.Finite
