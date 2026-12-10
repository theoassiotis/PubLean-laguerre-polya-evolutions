module

public import LaguerrePolyaEvolutions.PositiveDualGenerator
public import LaguerrePolyaEvolutions.SignedDual





@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open GLNSpde GLNSpde.Draft
open scoped BigOperators NNReal ENNReal

namespace LaguerrePolyaEvolutions

/-- Multiply time by two. -/
def doubleClock : C(Time, Time) := ⟨fun t => 2 * t, continuous_const.mul continuous_id⟩

/-- Read a continuous path at twice the given time. -/
def doublePath {S : Type} [TopologicalSpace S] (p : Path S) : Path S := p.comp doubleClock

lemma measurable_doublePath {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] : Measurable (doublePath (S := S)) :=
  (ContinuousMap.continuous_precomp _).measurable

/-- The original filtration read at twice the given time. -/
def doubleFiltration {Ω : Type} {mΩ : MeasurableSpace Ω} (F : Filtration Time mΩ) :
    Filtration Time mΩ where
  seq t := F (2 * t)
  mono' _ _ h := F.mono (mul_le_mul_of_nonneg_left h (by norm_num))
  le' t := F.le (2 * t)

/-- Read a Brownian path at twice the given time and restore unit variance. -/
def doubleBrownianPath (p : Path ℝ) : Path ℝ :=
  ⟨fun t => (Real.sqrt 2)⁻¹ * p (2 * t),
    continuous_const.mul (p.continuous.comp doubleClock.continuous)⟩

private lemma measurable_doubleBrownianPath : Measurable doubleBrownianPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_const.mul (ContinuousMap.measurable_eval (2*t))

/-- The rescaled paths form a standard Brownian family on the doubled filtration. -/
lemma doubleBrownianFamily {I Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration Time mΩ} {B : I → Ω → Path ℝ}
    (hB : isBrownianFamily P F B) :
    isBrownianFamily P (doubleFiltration F) (fun i ω => doubleBrownianPath (B i ω)) := by
  refine ⟨fun i => measurable_doubleBrownianPath.comp (hB.1 i),
    hB.2.1.comp (fun _ => doubleBrownianPath) (fun _ => measurable_doubleBrownianPath),
    ?_, ?_, ?_⟩
  · intro i
    simpa only [doubleBrownianPath, ContinuousMap.coe_mk, NNReal.coe_ofNat] using
      (hB.2.2.1 i).smul (c := 2) (by norm_num)
  · intro i t
    exact measurable_const.mul (hB.2.2.2.1 i (2*t))
  · intro s
    apply indep_of_indep_of_le_left (hB.2.2.2.2 (2*s))
    apply iSup_le
    intro i
    apply iSup_le
    intro u
    refine (MeasurableSpace.comap_le_comap_of_eq_comp
      (fun z : ℝ => (Real.sqrt 2)⁻¹ * z) (measurable_const.mul measurable_id) ?_).trans
      (le_iSup_of_le i (le_iSup_of_le (2*u) le_rfl))
    funext ω
    simp only [doubleBrownianPath, ContinuousMap.coe_mk, Function.comp_apply, mul_add]
    ring

private lemma toNNReal_two_mul (r : ℝ) : (2 * r).toNNReal = 2 * r.toNNReal := by
  rw [Real.toNNReal_mul (by norm_num), Real.toNNReal_ofNat]

/-- Change variables in the deterministic drift integral at doubled time. -/
lemma timeIntegral_double (f : Time → ℝ) (t : Time) :
    timeIntegral (fun r => 2 * f (2*r)) t = timeIntegral f (2*t) := by
  unfold timeIntegral
  simp only [← toNNReal_two_mul, NNReal.coe_mul, NNReal.coe_ofNat]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun r : ℝ => f r.toNNReal) (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
  ring

private lemma grid_double (t : Time) (n j : ℕ) : grid (2*t) n j = 2 * grid t n j := by
  unfold grid
  ring

private lemma itoSum_double {Ω : Type} (H B : Time → Ω → ℝ) (t : Time) (n : ℕ) (ω : Ω) :
    itoSum (fun r ω => Real.sqrt 2 * H (2*r) ω)
      (fun r ω => (Real.sqrt 2)⁻¹ * B (2*r) ω) t n ω = itoSum H B (2*t) n ω := by
  have hc : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp only [itoSum, grid_double]
  apply Finset.sum_congr rfl
  intro j _
  field_simp

/-- A direct deterministic time transport of the existing dyadic weak-SDE predicate. -/
private lemma solvesSDE_double {n : ℕ} {μ : PathLaw (Fin n → ℝ)} {b : (Fin n → ℝ) → Fin n → ℝ}
    (hμ : solvesSDE μ (fun y i => y i) (fun y i => y i) b) :
    solvesSDE (μ.map doublePath) (fun y i => y i)
      (fun y i => Real.sqrt 2 * y i) (fun y i => 2 * b y i) := by
  obtain ⟨Ω, mΩ, P, F, X, B, hX, hLaw, hXa, hXia, hB, hInt, hIto⟩ := hμ
  let Y := fun ω => doublePath (X ω)
  have hY : Measurable Y := measurable_doublePath.comp hX
  refine ⟨Ω, mΩ, P, doubleFiltration F, Y,
    (fun i ω => doubleBrownianPath (B i ω)), hY, ?_, ?_, ?_, doubleBrownianFamily hB, ?_, ?_⟩
  · change (P : Measure Ω).map (doublePath ∘ X) = (μ : Measure (Path (Fin n → ℝ))).map doublePath
    rw [← Measure.map_map measurable_doublePath hX, hLaw]
  · intro t
    exact hXa (2*t)
  · intro i t
    exact hXia i (2*t)
  · filter_upwards [hInt] with ω hω i t
    have hi := ((hω i (2*t)).comp_mul_left (c := (2 : ℝ))).const_mul 2
    simpa only [Y, doublePath, ContinuousMap.comp_apply, doubleClock, ContinuousMap.coe_mk,
      NNReal.coe_mul, NNReal.coe_ofNat, zero_div, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      toNNReal_two_mul] using hi
  · intro i t
    have h := hIto i (2*t)
    simp only [Y, doublePath, ContinuousMap.comp_apply, doubleClock, ContinuousMap.coe_mk,
      doubleBrownianPath, mul_zero]
    change TendstoInMeasure (P : Measure Ω)
      (fun N => itoSum (fun r ω => Real.sqrt 2 * X ω (2*r) i)
        (fun r ω => (Real.sqrt 2)⁻¹ * B i ω (2*r)) t N) atTop
      (fun ω => X ω (2*t) i - X ω 0 i -
        timeIntegral (fun r => 2 * b (X ω (2*r)) i) t)
    have hsum (N : ℕ) :
        itoSum (fun r ω => Real.sqrt 2 * X ω (2*r) i)
          (fun r ω => (Real.sqrt 2)⁻¹ * B i ω (2*r)) t N =
        itoSum (fun r ω => X ω r i) (fun r ω => B i ω r) (2*t) N := by
      funext ω
      exact itoSum_double (fun r ω => X ω r i) (fun r ω => B i ω r) t N ω
    have hterm (ω : Ω) := timeIntegral_double (fun r => b (X ω r) i) t
    simp_rw [hsum, hterm]
    exact h

private lemma measurable_paths_in_open {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] (U : Set S) (hU : IsOpen U) : MeasurableSet {p : Path S | ∀ t, p t ∈ U} := by
  have hm : MeasurableSet {p : Path S | ∀ k : ℕ, MapsTo p (Icc (0 : Time) (k : Time)) U} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter (fun k : ℕ =>
      (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_Icc (a := (0 : Time)) (b := (k : Time))) hU).measurableSet)
  have he : {p : Path S | ∀ t, p t ∈ U} =
      {p : Path S | ∀ k : ℕ, MapsTo p (Icc (0 : Time) (k : Time)) U} := by
    ext p
    constructor
    · exact fun hp k t _ => hp t
    · intro hp t
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact hp k ⟨bot_le, hk⟩
  rwa [he]

/-- Doubling the positive dual's time gives the exact signed coefficients on
its all-positive endpoint chamber, with `θ = -2a`. -/
lemma exists_signedDualLaw_zero (a : ℝ) {n : ℕ} (u : Fin n → ℝ)
    (hu : u ∈ signedDualChamber (0 : Fin (n+1))) :
    ∃ μ : PathLaw (Fin n → ℝ), SignedDualLawSpec a 0 u μ := by
  let s : StrictPositiveIncreasing n := ⟨u, signedDualChamber_zero_iff u |>.mp hu⟩
  let μ := (positiveDualLaw (-2*a) s).map doublePath
  refine ⟨μ, ?_, ?_, ?_⟩
  · change ∀ᵐ p ∂(positiveDualLaw (-2*a) s : Measure (Path (Fin n → ℝ))).map doublePath, p 0 = u
    rw [ae_map_iff measurable_doublePath.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
    filter_upwards [positiveDualLaw_start (-2*a) s] with p hp
    simpa only [doublePath, ContinuousMap.comp_apply, doubleClock, ContinuousMap.coe_mk, mul_zero] using hp
  · have h := solvesSDE_double (positiveDualLaw_solvesSDE (-2*a) s)
    change solvesSDE ((positiveDualLaw (-2*a) s).map doublePath) (fun y i => y i)
      (fun y i => Real.sqrt 2 * y i) (signedDualDrift a)
    have hb : signedDualDrift (n := n) a = (fun y i => 2 * glFiniteDrift (-2*a) y i) := by
      funext y i
      exact signedDualDrift_eq_glFiniteDrift a y i
    rw [hb]
    exact h
  · change ∀ᵐ p ∂(positiveDualLaw (-2*a) s : Measure (Path (Fin n → ℝ))).map doublePath,
      ∀ t, p t ∈ signedDualChamber (0 : Fin (n+1))
    rw [ae_map_iff measurable_doublePath.aemeasurable
      (measurable_paths_in_open _ (isOpen_signedDualChamber _))]
    filter_upwards [positiveDualLaw_strict (-2*a) s] with p hp t
    exact (signedDualChamber_zero_iff _).mpr (hp (2*t))

private def negRevRow {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : ℝ := -u i.rev

private lemma continuous_negRevRow {n : ℕ} : Continuous (negRevRow (n := n)) :=
  continuous_pi fun i => (continuous_apply i.rev).neg

private def negRevPath {n : ℕ} (p : Path (Fin n → ℝ)) : Path (Fin n → ℝ) :=
  (⟨negRevRow, continuous_negRevRow⟩ : C(Fin n → ℝ, Fin n → ℝ)).comp p

private lemma measurable_negRevPath {n : ℕ} : Measurable (negRevPath (n := n)) :=
  (ContinuousMap.continuous_postcomp _).measurable

private lemma glFiniteDrift_neg {n : ℕ} (θ : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    glFiniteDrift θ (fun j => -u j) i = -glFiniteDrift θ u i := by
  have hterm (j : Fin n) : ((-u i) * (-u j)) / ((-u i) - (-u j)) =
      -(u i * u j / (u i - u j)) := by
    rw [neg_mul_neg, show -u i - -u j = -(u i - u j) by ring, div_neg]
  simp only [glFiniteDrift, finiteInteraction, add_zero]
  simp_rw [hterm, Finset.sum_neg_distrib]
  ring

private lemma signedDualDrift_negRev {n : ℕ} (a : ℝ) (u : Fin n → ℝ) (i : Fin n) :
    signedDualDrift a (negRevRow u) i = -signedDualDrift a u i.rev := by
  rw [signedDualDrift_eq_glFiniteDrift, signedDualDrift_eq_glFiniteDrift]
  change 2 * glFiniteDrift (-2*a) (fun j => -u j.rev) i = _
  have he := glFiniteDrift_comp_equiv (-2*a) (fun j => -u j) Fin.revPerm i
  change glFiniteDrift (-2*a) (fun j => -u j.rev) i = glFiniteDrift (-2*a) (fun j => -u j) i.rev at he
  rw [he, glFiniteDrift_neg]
  ring

private lemma itoSum_neg {Ω : Type} (H B : Time → Ω → ℝ) (t : Time) (N : ℕ) (ω : Ω) :
    itoSum (fun r ω => -H r ω) B t N ω = -itoSum H B t N ω := by
  simp only [itoSum, neg_mul, Finset.sum_neg_distrib]

private lemma solvesSDE_signed_negRev {n : ℕ} (a : ℝ) {μ : PathLaw (Fin n → ℝ)}
    (hμ : solvesSDE μ (fun y i => y i) signedDualDiffusion (signedDualDrift a)) :
    solvesSDE (μ.map negRevPath) (fun y i => y i) signedDualDiffusion (signedDualDrift a) := by
  obtain ⟨Ω, mΩ, P, F, X, B, hX, hLaw, hXa, hXia, hB, hInt, hIto⟩ := hμ
  let Y := fun ω => negRevPath (X ω)
  have hY : Measurable Y := measurable_negRevPath.comp hX
  refine ⟨Ω, mΩ, P, F, Y, (fun i => B i.rev), hY, ?_, ?_, ?_, isBrownianFamily_reverse hB, ?_, ?_⟩
  · change (P : Measure Ω).map (negRevPath ∘ X) = (μ : Measure (Path (Fin n → ℝ))).map negRevPath
    rw [← Measure.map_map measurable_negRevPath hX, hLaw]
  · intro t
    rw [← BorelSpace.measurable_eq (α := Fin n → ℝ)]
    have hXa' : Measurable[F t] (fun ω => X ω t) := by
      rw [BorelSpace.measurable_eq (α := Fin n → ℝ)]
      exact hXa t
    exact continuous_negRevRow.measurable.comp hXa'
  · intro i t
    exact (hXia i.rev t).neg
  · filter_upwards [hInt] with ω hω i t
    simpa only [Y, negRevPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      signedDualDrift_negRev, Pi.neg_def] using (hω i.rev t).neg
  · intro i t
    have hneg : TendstoInMeasure (P : Measure Ω)
        (fun N ω => -itoSum (fun r ω => signedDualDiffusion (X ω r) i.rev)
          (fun r ω => B i.rev ω r) t N ω) atTop
        (fun ω => -(X ω t i.rev - X ω 0 i.rev -
          timeIntegral (fun r => signedDualDrift a (X ω r) i.rev) t)) := by
      intro ε hε
      simpa only [edist_neg_neg] using (hIto i.rev t) ε hε
    have hsum (N : ℕ) :
        itoSum (fun r ω => signedDualDiffusion (Y ω r) i) (fun r ω => B i.rev ω r) t N =
        (fun ω => -itoSum (fun r ω => signedDualDiffusion (X ω r) i.rev)
          (fun r ω => B i.rev ω r) t N ω) := by
      funext ω
      simpa only [Y, negRevPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        signedDualDiffusion, negRevRow, mul_neg] using
        itoSum_neg (fun r ω => Real.sqrt 2 * X ω r i.rev) (fun r ω => B i.rev ω r) t N ω
    have hterm : (fun ω => Y ω t i - Y ω 0 i - timeIntegral
        (fun r => signedDualDrift a (Y ω r) i) t) =
        (fun ω => -(X ω t i.rev - X ω 0 i.rev - timeIntegral
          (fun r => signedDualDrift a (X ω r) i.rev) t)) := by
      funext ω
      simp only [Y, negRevPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        signedDualDrift_negRev, negRevRow, timeIntegral, intervalIntegral.integral_neg]
      ring
    change TendstoInMeasure (P : Measure Ω)
      (fun N => itoSum (fun r ω => signedDualDiffusion (Y ω r) i)
        (fun r ω => B i.rev ω r) t N) atTop
      (fun ω => Y ω t i - Y ω 0 i - timeIntegral (fun r => signedDualDrift a (Y ω r) i) t)
    simp_rw [hsum]
    rw [hterm]
    exact hneg

/-- The all-negative endpoint is the order-reversed sign image of the all-positive
signed dual. The Brownian coordinates are relabelled, with no change of their variance. -/
lemma exists_signedDualLaw_last (a : ℝ) {n : ℕ} (u : Fin n → ℝ)
    (hu : u ∈ signedDualChamber (Fin.last n)) :
    ∃ μ : PathLaw (Fin n → ℝ), SignedDualLawSpec a (Fin.last n) u μ := by
  have hu' := (signedDualChamber_last_iff u).mp hu
  have hv : negRevRow u ∈ signedDualChamber (0 : Fin (n+1)) := by
    apply (signedDualChamber_zero_iff _).mpr
    exact ⟨fun i j hij => neg_lt_neg (hu'.1 (Fin.rev_strictAnti hij)),
      fun i => neg_pos.mpr (hu'.2 i.rev)⟩
  obtain ⟨μ, hμ⟩ := exists_signedDualLaw_zero a (negRevRow u) hv
  refine ⟨μ.map negRevPath, ?_, solvesSDE_signed_negRev a hμ.equation, ?_⟩
  · change ∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))).map negRevPath, p 0 = u
    rw [ae_map_iff measurable_negRevPath.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
    filter_upwards [hμ.start] with p hp
    ext i
    simp only [negRevPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk, negRevRow, hp,
      Fin.rev_rev, neg_neg]
  · change ∀ᵐ p ∂(μ : Measure (Path (Fin n → ℝ))).map negRevPath,
      ∀ t, p t ∈ signedDualChamber (Fin.last n)
    rw [ae_map_iff measurable_negRevPath.aemeasurable
      (measurable_paths_in_open _ (isOpen_signedDualChamber _))]
    filter_upwards [hμ.chamber] with p hp t
    have ht := (signedDualChamber_zero_iff _).mp (hp t)
    apply (signedDualChamber_last_iff _).mpr
    exact ⟨fun i j hij => neg_lt_neg (ht.1 (Fin.rev_strictAnti hij)),
      fun i => neg_neg_of_pos (ht.2 i.rev)⟩

/-- Only chambers with both sign blocks nonempty remain as external inputs.
The endpoint chambers are supplied by the two checked constructions above. -/
def signedDualMixedExternalInput : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (ℓ : Fin (n+1)), 0 < ℓ.val → ℓ.val < n →
    ∀ (a : ℝ) (u : Fin n → ℝ), u ∈ signedDualChamber ℓ →
      ∃ μ : PathLaw (Fin n → ℝ), SignedDualLawSpec a ℓ u μ

/-- The full named signed-dual input is equivalent to its genuinely mixed-sign part. -/
lemma signedDualExternalInput_iff_mixed : signedDualExternalInput ↔ signedDualMixedExternalInput := by
  constructor
  · intro h n hn ℓ _ _ a u hu
    exact h n hn ℓ a u hu
  · intro h n hn ℓ a u hu
    by_cases hzero : ℓ.val = 0
    · have he : ℓ = (0 : Fin (n+1)) := Fin.ext hzero
      subst ℓ
      exact exists_signedDualLaw_zero a u hu
    by_cases hlast : ℓ.val = n
    · have he : ℓ = Fin.last n := Fin.ext hlast
      subst ℓ
      exact exists_signedDualLaw_last a u hu
    exact h n hn ℓ (by omega) (by have := ℓ.is_lt; omega) a u hu

end LaguerrePolyaEvolutions
