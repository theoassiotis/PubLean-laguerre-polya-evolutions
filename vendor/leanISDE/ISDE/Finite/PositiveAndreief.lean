import InterlacingDiffusions.Analysis.KarlinMcGregor

/-! The ordered Andréief identity in the descending nonnegative chamber
of arXiv:2408.00717v2. The difference between open and closed chamber
boundaries has Lebesgue measure zero. -/

open MeasureTheory Set

namespace ISDE.Finite

/-- The ambient measure of the positive finite chamber in the paper. -/
noncomputable def positiveChamberLebesgue (n : ℕ) : Measure (Fin n → ℝ) :=
  volume.restrict {x | Antitone x ∧ ∀ i, 0 ≤ x i}

private theorem measurableSet_antitoneTuple (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | Antitone x} := by
  simp only [Antitone, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

private theorem positiveChamberLebesgue_eq_pi_restrict (n : ℕ) :
    positiveChamberLebesgue n =
      (Measure.pi fun _ : Fin n => volume.restrict (Ioi (0 : ℝ))).restrict {x | Antitone x} := by
  rw [← Measure.restrict_pi_pi, ← volume_pi, Measure.restrict_restrict (measurableSet_antitoneTuple n)]
  unfold positiveChamberLebesgue
  apply Measure.restrict_congr_set
  have hne : ∀ᵐ x : Fin n → ℝ ∂volume, ∀ i, x i ≠ 0 := by
    rw [volume_pi]
    exact Filter.eventually_all.mpr fun i => Measure.ae_eval_ne (fun _ => volume) i 0
  filter_upwards [hne] with y hy
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Ioi]
  exact propext <| and_congr_right fun _ => forall_congr' fun i =>
    ⟨fun h => lt_of_le_of_ne h (hy i).symm, le_of_lt⟩

/-- Almost every integrated row is ordered and avoids all specified deterministic coordinates. -/
theorem ae_positiveChamberLebesgue_avoids {n m : ℕ} (x : Fin m → ℝ) :
    ∀ᵐ y ∂positiveChamberLebesgue n, Antitone y ∧ ∀ i j, y i ≠ x j := by
  rw [positiveChamberLebesgue_eq_pi_restrict]
  have h := ae_restrict_mem (μ := Measure.pi fun _ : Fin n => volume.restrict (Ioi (0 : ℝ)))
    (measurableSet_antitoneTuple n)
  have hne : ∀ᵐ y : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => volume.restrict (Ioi (0 : ℝ))),
      ∀ i j, y i ≠ x j :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      Measure.ae_eval_ne (fun _ => volume.restrict (Ioi (0 : ℝ))) i (x j)
  filter_upwards [h, ae_restrict_of_ae hne] with y hy hxy using ⟨hy, hxy⟩

private theorem antitoneTuple_ae_strictAnti (n : ℕ) (μ : Measure ℝ)
    [SigmaFinite μ] [NullSingletonClass μ] :
    ({x : Fin n → ℝ | Antitone x} : Set (Fin n → ℝ)) =ᵐ[Measure.pi fun _ : Fin n => μ]
      {x | StrictAnti x} := by
  filter_upwards [InterlacingDiffusions.ae_injective_tuple μ n] with y hy
  exact propext ⟨fun hm => hm.strictAnti_of_injective hy, StrictAnti.antitone⟩

private theorem permutedStrictChamber_revPerm (n : ℕ) :
    InterlacingDiffusions.permutedStrictChamber (Fin.revPerm : Equiv.Perm (Fin n)) =
      {x | StrictAnti x} := by
  ext x
  change StrictMono (x ∘ Fin.rev) ↔ StrictAnti x
  constructor
  · intro hx i j hij
    simpa using hx (Fin.rev_lt_rev.mpr hij)
  · intro hx i j hij
    exact hx (Fin.rev_lt_rev.mpr hij)

/-- The signed product of the two scalar determinants is integrable over
the actual closed positive chamber under pairwise scalar integrability. -/
theorem integrable_positiveAndreief {n : ℕ} (f g : Fin n → ℝ → ℝ)
    (hfg : ∀ i j, Integrable (fun t => f i t * g j t) (volume.restrict (Ioi (0 : ℝ)))) :
    Integrable (fun y : Fin n → ℝ =>
      (Matrix.of (fun i j => f i (y j))).det * (Matrix.of (fun i j => g i (y j))).det)
      (positiveChamberLebesgue n) := by
  rw [positiveChamberLebesgue_eq_pi_restrict]
  exact (InterlacingDiffusions.integrable_andreief _ f g hfg).integrableOn

/-- Andréief on the paper's descending nonnegative chamber under the
same pairwise integrability hypotheses as the pinned ascending version. -/
theorem integral_positiveAndreief {n : ℕ} (f g : Fin n → ℝ → ℝ)
    (hfg : ∀ i j, Integrable (fun t => f i t * g j t) (volume.restrict (Ioi (0 : ℝ)))) :
    (∫ y : Fin n → ℝ,
      (Matrix.of (fun i j => f i (y j))).det * (Matrix.of (fun i j => g i (y j))).det
      ∂positiveChamberLebesgue n) =
      (Matrix.of (fun i j => ∫ t in Ioi (0 : ℝ), f i t * g j t)).det := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hc : positiveChamberLebesgue n =
      (Measure.pi fun _ : Fin n => μ).restrict
        (InterlacingDiffusions.permutedStrictChamber Fin.revPerm) := by
    rw [positiveChamberLebesgue_eq_pi_restrict, permutedStrictChamber_revPerm]
    exact Measure.restrict_congr_set (antitoneTuple_ae_strictAnti n μ)
  rw [hc, InterlacingDiffusions.integral_permutedStrictChamber_eq μ _
    (InterlacingDiffusions.det_product_coordinatePerm f g)]
  exact InterlacingDiffusions.integral_ordered_andreief μ f g hfg

end ISDE.Finite
