module

public import LaguerrePolyaEvolutions.ProbeOperatorBounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Genuine real Fréchet first and Hessian jets of the positive product probes. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace LaguerrePolyaEvolutions

abbrev PositiveSpatialDomain (n : ℕ) : Set (Fin n → ℝ) := {v | ∀ i, 0 < v i}

/-- Coordinate projection in the genuine finite-dimensional normed space. -/
def positiveSpatialProj {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

/-- A first coordinate coefficient for a finite subproduct. -/
def positivePartialOn {n : ℕ} (g : EPlus) (s : Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  deriv (positiveProbe g) (v i) * ∏ j ∈ s.erase i, positiveProbe g (v j)

/-- The derivative of a finite subproduct, as a continuous linear map. -/
def positiveSubproductGradient {n : ℕ} (g : EPlus) (s : Finset (Fin n)) (v : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ s, positivePartialOn g s v i • positiveSpatialProj i

/-- The genuine Fréchet gradient of the complete product. -/
def positiveProbeGradient {n : ℕ} (g : EPlus) (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  positiveSubproductGradient g Finset.univ v

/-- The derivative of the `i`th first coordinate coefficient. -/
def positivePartialGradient {n : ℕ} (g : EPlus) (v : Fin n → ℝ) (i : Fin n) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  (deriv (positiveProbe g) (v i)) • positiveSubproductGradient g (Finset.univ.erase i) v +
    (∏ j ∈ Finset.univ.erase i, positiveProbe g (v j)) •
      ((deriv (deriv (positiveProbe g)) (v i)) • positiveSpatialProj i)

/-- The genuine Hessian, curried as a continuous bilinear map. -/
def positiveProbeHessian {n : ℕ} (g : EPlus) (v : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
  ∑ i, (positivePartialGradient g v i).smulRight (positiveSpatialProj i)

lemma hasFDerivAt_positiveProbe_coordinate {n : ℕ} (g : EPlus) (v : Fin n → ℝ)
    (hv : v ∈ PositiveSpatialDomain n) (i : Fin n) :
    HasFDerivAt (fun w : Fin n → ℝ => positiveProbe g (w i))
      ((deriv (positiveProbe g) (v i)) • positiveSpatialProj i) v := by
  have h : DifferentiableAt ℝ (positiveProbe g) (v i) := by
    simpa only [iteratedDeriv_zero] using differentiableAt_iteratedDeriv_positiveProbe g 0 (hv i)
  exact h.hasDerivAt.comp_hasFDerivAt (f := fun w : Fin n → ℝ => w i) v (positiveSpatialProj i).hasFDerivAt

lemma hasFDerivAt_positiveSubproduct {n : ℕ} (g : EPlus) (s : Finset (Fin n))
    (v : Fin n → ℝ) (hv : v ∈ PositiveSpatialDomain n) :
    HasFDerivAt (fun w => ∏ i ∈ s, positiveProbe g (w i)) (positiveSubproductGradient g s v) v := by
  have h := HasFDerivAt.finsetProd (u := s)
    (fun i _ => hasFDerivAt_positiveProbe_coordinate g v hv i)
  simpa only [positiveSubproductGradient, positivePartialOn, smul_smul, mul_comm] using h

/-- The first Fréchet derivative of the actual real product probe. -/
theorem hasFDerivAt_positiveProductProbe {n : ℕ} (g : EPlus)
    (v : Fin n → ℝ) (hv : v ∈ PositiveSpatialDomain n) :
    HasFDerivAt (positiveProductProbe g) (positiveProbeGradient g v) v :=
  hasFDerivAt_positiveSubproduct g Finset.univ v hv

lemma hasFDerivAt_positivePartial {n : ℕ} (g : EPlus) (v : Fin n → ℝ)
    (hv : v ∈ PositiveSpatialDomain n) (i : Fin n) :
    HasFDerivAt (fun w => positivePartialOn g Finset.univ w i) (positivePartialGradient g v i) v := by
  have h : DifferentiableAt ℝ (deriv (positiveProbe g)) (v i) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      differentiableAt_iteratedDeriv_positiveProbe g 1 (hv i)
  exact (h.hasDerivAt.comp_hasFDerivAt (f := fun w : Fin n → ℝ => w i) v (positiveSpatialProj i).hasFDerivAt).mul
    (hasFDerivAt_positiveSubproduct g (Finset.univ.erase i) v hv)

/-- The second jet differentiates the genuine first jet as a continuous-linear-map-valued map. -/
theorem hasFDerivAt_positiveProbeGradient {n : ℕ} (g : EPlus)
    (v : Fin n → ℝ) (hv : v ∈ PositiveSpatialDomain n) :
    HasFDerivAt (positiveProbeGradient g) (positiveProbeHessian g v) v := by
  have h := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n)))
    (fun i _ => (hasFDerivAt_positivePartial g v hv i).smul_const (positiveSpatialProj i))
  have heq : positiveProbeGradient g =
      ∑ i : Fin n, (fun w => positivePartialOn g Finset.univ w i • positiveSpatialProj i) := by
    funext w
    simp only [positiveProbeGradient, positiveSubproductGradient, Finset.sum_apply]
  rw [heq]
  exact h

lemma positiveProbeGradient_coordinate {n : ℕ} (g : EPlus) (v : Fin n → ℝ) (i : Fin n) :
    positiveProbeGradient g v (Pi.single i 1) =
      deriv (positiveProbe g) (v i) * ∏ j ∈ Finset.univ.erase i, positiveProbe g (v j) := by
  simp [positiveProbeGradient, positiveSubproductGradient, positivePartialOn,
    positiveSpatialProj, Pi.single_apply]

lemma positiveProbeHessian_diagonal {n : ℕ} (g : EPlus) (v : Fin n → ℝ) (i : Fin n) :
    positiveProbeHessian g v (Pi.single i 1) (Pi.single i 1) =
      deriv (deriv (positiveProbe g)) (v i) *
        ∏ j ∈ Finset.univ.erase i, positiveProbe g (v j) := by
  simp [positiveProbeHessian, positivePartialGradient, positiveSubproductGradient,
    positivePartialOn, positiveSpatialProj, Pi.single_apply, mul_comm]

lemma positiveProbeGradient_coordinate_eq_re {n : ℕ} (g : EPlus) (v : Fin n → ℝ)
    (hv : v ∈ PositiveSpatialDomain n) (i : Fin n) :
    positiveProbeGradient g v (Pi.single i 1) = (productFirst (positiveComplexProbe g) v i).re := by
  rw [positiveProbeGradient_coordinate, productFirst, deriv_positiveComplexProbe_eq g (hv i)]
  simp only [positiveComplexProbe, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma positiveProbeHessian_diagonal_eq_re {n : ℕ} (g : EPlus) (v : Fin n → ℝ)
    (hv : v ∈ PositiveSpatialDomain n) (i : Fin n) :
    positiveProbeHessian g v (Pi.single i 1) (Pi.single i 1) =
      (productSecond (positiveComplexProbe g) v i).re := by
  rw [positiveProbeHessian_diagonal, productSecond, deriv₂_positiveComplexProbe_eq g (hv i)]
  simp only [positiveComplexProbe, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma norm_positiveSpatialProj_le_one {n : ℕ} (i : Fin n) : ‖positiveSpatialProj i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [positiveSpatialProj, ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm v i

private lemma norm_positiveScalarFirst_le (g : EPlus) {s : ℝ} (hs : 0 < s) :
    ‖deriv (positiveProbe g) s‖ ≤ 1 / (Real.exp 1 * s) := by
  simpa only [Real.norm_eq_abs, iteratedDeriv_succ, iteratedDeriv_zero, Nat.cast_one, pow_one] using
    norm_iteratedDeriv_positiveProbe_le g 1 hs

private lemma norm_positiveScalarSecond_le (g : EPlus) {s : ℝ} (hs : 0 < s) :
    ‖deriv (deriv (positiveProbe g)) s‖ ≤ (2 / (Real.exp 1 * s)) ^ 2 := by
  simpa [Real.norm_eq_abs, iteratedDeriv_succ] using norm_iteratedDeriv_positiveProbe_le g 2 hs

private lemma norm_positiveSubproduct_le_one {n : ℕ} (g : EPlus) (s : Finset (Fin n))
    (v : Fin n → ℝ) (hv : v ∈ PositiveSpatialDomain n) :
    ‖∏ i ∈ s, positiveProbe g (v i)‖ ≤ 1 := by
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [Real.norm_of_nonneg (positiveProbe_pos g (v i) (hv i).le).le]
  exact positiveProbe_le_one g (v i) (hv i).le

lemma norm_positivePartialOn_le {n : ℕ} (g : EPlus) (s : Finset (Fin n))
    (v : Fin n → ℝ) (hv : v ∈ PositiveSpatialDomain n) (i : Fin n) :
    ‖positivePartialOn g s v i‖ ≤ 1 / (Real.exp 1 * v i) := by
  rw [positivePartialOn, norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_positiveSubproduct_le_one g (s.erase i) v hv)
    (norm_nonneg _)).trans (by simpa using norm_positiveScalarFirst_le g (hv i))

lemma norm_positiveSubproductGradient_le {n : ℕ} (g : EPlus) (s : Finset (Fin n))
    (v : Fin n → ℝ) (hv : v ∈ PositiveSpatialDomain n) :
    ‖positiveSubproductGradient g s v‖ ≤ ∑ i ∈ s, 1 / (Real.exp 1 * v i) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (norm_positiveSpatialProj_le_one i) (norm_nonneg _)).trans
    (by simpa using norm_positivePartialOn_le g s v hv i)

/-- Explicit first-jet envelope, independent of the entire-function state. -/
def positiveSpatialFirstEnvelope {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i, 1 / (Real.exp 1 * v i)

/-- Explicit Hessian envelope, including all off-diagonal mixed derivatives. -/
def positiveSpatialSecondEnvelope {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i, ((2 / (Real.exp 1 * v i)) ^ 2 +
    (1 / (Real.exp 1 * v i)) * ∑ j ∈ Finset.univ.erase i, 1 / (Real.exp 1 * v j))

lemma norm_positiveProbeGradient_le {n : ℕ} (g : EPlus) (v : Fin n → ℝ)
    (hv : v ∈ PositiveSpatialDomain n) : ‖positiveProbeGradient g v‖ ≤ positiveSpatialFirstEnvelope v :=
  norm_positiveSubproductGradient_le g Finset.univ v hv

lemma norm_positivePartialGradient_le {n : ℕ} (g : EPlus) (v : Fin n → ℝ)
    (hv : v ∈ PositiveSpatialDomain n) (i : Fin n) :
    ‖positivePartialGradient g v i‖ ≤ (2 / (Real.exp 1 * v i)) ^ 2 +
      (1 / (Real.exp 1 * v i)) * ∑ j ∈ Finset.univ.erase i, 1 / (Real.exp 1 * v j) := by
  have h1 : ‖(deriv (positiveProbe g) (v i)) •
      positiveSubproductGradient g (Finset.univ.erase i) v‖ ≤
      (1 / (Real.exp 1 * v i)) * ∑ j ∈ Finset.univ.erase i, 1 / (Real.exp 1 * v j) := by
    rw [norm_smul]
    exact mul_le_mul (norm_positiveScalarFirst_le g (hv i))
      (norm_positiveSubproductGradient_le g (Finset.univ.erase i) v hv)
      (norm_nonneg _) (div_nonneg zero_le_one (mul_nonneg (Real.exp_nonneg _) (hv i).le))
  have h2 : ‖(∏ j ∈ Finset.univ.erase i, positiveProbe g (v j)) •
      ((deriv (deriv (positiveProbe g)) (v i)) • positiveSpatialProj i)‖ ≤
      (2 / (Real.exp 1 * v i)) ^ 2 := by
    rw [norm_smul, norm_smul]
    have hp := norm_positiveSubproduct_le_one g (Finset.univ.erase i) v hv
    have hd := norm_positiveScalarSecond_le g (hv i)
    have hc := norm_positiveSpatialProj_le_one i
    calc
      _ ≤ 1 * ((2 / (Real.exp 1 * v i)) ^ 2 * 1) :=
        mul_le_mul hp (mul_le_mul hd hc (norm_nonneg _) (sq_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = _ := by ring
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (add_comm _ _))

lemma norm_positiveProbeHessian_le {n : ℕ} (g : EPlus) (v : Fin n → ℝ)
    (hv : v ∈ PositiveSpatialDomain n) : ‖positiveProbeHessian g v‖ ≤ positiveSpatialSecondEnvelope v := by
  unfold positiveProbeHessian positiveSpatialSecondEnvelope
  refine (norm_sum_le Finset.univ (fun i =>
    (positivePartialGradient g v i).smulRight (positiveSpatialProj i))).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact (mul_le_mul_of_nonneg_left (norm_positiveSpatialProj_le_one i) (norm_nonneg _)).trans
    (by simpa using norm_positivePartialGradient_le g v hv i)

private def positiveSpatialArgumentPair {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D ⊆ PositiveSpatialDomain n) (i : Fin n) (p : EPlus × D) : EPlus × Ioi (0 : ℝ) :=
  (p.1, ⟨p.2.1 i, hD p.2.2 i⟩)

private lemma continuous_positiveSpatialArgumentPair {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D ⊆ PositiveSpatialDomain n) (i : Fin n) : Continuous (positiveSpatialArgumentPair hD i) :=
  continuous_fst.prodMk (((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

private lemma continuous_positiveScalar_joint {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D ⊆ PositiveSpatialDomain n) (i : Fin n) :
    Continuous (fun p : EPlus × D => positiveProbe p.1 (p.2.1 i)) := by
  have hc := Complex.continuous_re.comp (continuous_positiveComplexProbe_joint.comp
    (continuous_positiveSpatialArgumentPair hD i))
  simpa only [positiveSpatialArgumentPair, Function.comp_def, positiveComplexProbe, Complex.ofReal_re] using hc

private lemma continuous_positiveScalarFirst_joint {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D ⊆ PositiveSpatialDomain n) (i : Fin n) :
    Continuous (fun p : EPlus × D => deriv (positiveProbe p.1) (p.2.1 i)) := by
  have hc := Complex.continuous_re.comp (continuous_positiveComplexProbe_first_joint.comp
    (continuous_positiveSpatialArgumentPair hD i))
  have heq (p : EPlus × D) : (deriv (positiveComplexProbe p.1) (p.2.1 i)).re =
      deriv (positiveProbe p.1) (p.2.1 i) := by
    rw [deriv_positiveComplexProbe_eq p.1 (hD p.2.2 i), Complex.ofReal_re]
  simpa only [positiveSpatialArgumentPair, Function.comp_def, heq] using hc

private lemma continuous_positiveScalarSecond_joint {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D ⊆ PositiveSpatialDomain n) (i : Fin n) :
    Continuous (fun p : EPlus × D => deriv (deriv (positiveProbe p.1)) (p.2.1 i)) := by
  have hc := Complex.continuous_re.comp (continuous_positiveComplexProbe_second_joint.comp
    (continuous_positiveSpatialArgumentPair hD i))
  have heq (p : EPlus × D) : (deriv (deriv (positiveComplexProbe p.1)) (p.2.1 i)).re =
      deriv (deriv (positiveProbe p.1)) (p.2.1 i) := by
    rw [deriv₂_positiveComplexProbe_eq p.1 (hD p.2.2 i), Complex.ofReal_re]
  simpa only [positiveSpatialArgumentPair, Function.comp_def, heq] using hc

lemma continuous_positivePartialOn_joint {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D ⊆ PositiveSpatialDomain n) (s : Finset (Fin n)) (i : Fin n) :
    Continuous (fun p : EPlus × D => positivePartialOn p.1 s p.2.1 i) := by
  exact (continuous_positiveScalarFirst_joint hD i).mul
    (continuous_finsetProd _ fun j _ => continuous_positiveScalar_joint hD j)

lemma continuous_positiveSubproductGradient_joint {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D ⊆ PositiveSpatialDomain n) (s : Finset (Fin n)) :
    Continuous (fun p : EPlus × D => positiveSubproductGradient p.1 s p.2.1) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_positivePartialOn_joint hD s i).smul continuous_const

/-- Joint continuity of the actual real first jet. -/
theorem continuous_positiveProbeGradient_joint {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D ⊆ PositiveSpatialDomain n) :
    Continuous (fun p : EPlus × D => positiveProbeGradient p.1 p.2.1) :=
  continuous_positiveSubproductGradient_joint hD Finset.univ

lemma continuous_positivePartialGradient_joint {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D ⊆ PositiveSpatialDomain n) (i : Fin n) :
    Continuous (fun p : EPlus × D => positivePartialGradient p.1 p.2.1 i) := by
  exact ((continuous_positiveScalarFirst_joint hD i).smul
    (continuous_positiveSubproductGradient_joint hD (Finset.univ.erase i))).add
    ((continuous_finsetProd _ fun j _ => continuous_positiveScalar_joint hD j).smul
      ((continuous_positiveScalarSecond_joint hD i).smul continuous_const))

set_option maxSynthPendingDepth 4 in
/-- Joint continuity of the actual continuous-linear-map-valued Hessian. -/
theorem continuous_positiveProbeHessian_joint {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D ⊆ PositiveSpatialDomain n) :
    Continuous (fun p : EPlus × D => positiveProbeHessian p.1 p.2.1) := by
  let : ContinuousAdd ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) :=
    (inferInstance : IsTopologicalAddGroup ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))).toContinuousAdd
  apply continuous_finsetSum
  intro i _
  have hc := (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ)
    ((Fin n → ℝ) →L[ℝ] ℝ)).continuous.comp (continuous_positivePartialGradient_joint hD i)
  have heval : Continuous (fun L : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ]
      ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) => L (positiveSpatialProj i)) :=
    continuous_eval_const _
  have ha := heval.comp hc
  simpa only [Function.comp_def, ContinuousLinearMap.smulRightL_apply_apply] using ha

lemma continuousOn_positiveSpatialFirstEnvelope {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D ⊆ PositiveSpatialDomain n) : ContinuousOn positiveSpatialFirstEnvelope D := by
  apply continuousOn_finsetSum
  intro i _
  exact continuousOn_const.div (continuousOn_const.mul (continuous_apply i).continuousOn)
    (fun v hv => mul_ne_zero (Real.exp_ne_zero _) (hD hv i).ne')

lemma continuousOn_positiveSpatialSecondEnvelope {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : D ⊆ PositiveSpatialDomain n) : ContinuousOn positiveSpatialSecondEnvelope D := by
  have hc (c : ℝ) (i : Fin n) : ContinuousOn (fun v => c / (Real.exp 1 * v i)) D :=
    continuousOn_const.div (continuousOn_const.mul (continuous_apply i).continuousOn)
      (fun v hv => mul_ne_zero (Real.exp_ne_zero _) (hD hv i).ne')
  apply continuousOn_finsetSum
  intro i _
  exact ((hc 2 i).pow 2).add ((hc 1 i).mul
    (continuousOn_finsetSum _ fun j _ => hc 1 j))

/-- A compact positive argument set supplies one state-independent bound for both operator norms. -/
theorem exists_bound_positiveProbeSpatialJets {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hpos : K ⊆ PositiveSpatialDomain n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : EPlus) (v : Fin n → ℝ), v ∈ K →
      ‖positiveProbeGradient g v‖ ≤ C ∧ ‖positiveProbeHessian g v‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hK.bddAbove_image (continuousOn_positiveSpatialFirstEnvelope hpos)
  obtain ⟨C₂, hC₂⟩ := hK.bddAbove_image (continuousOn_positiveSpatialSecondEnvelope hpos)
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun g v hv => ⟨?_, ?_⟩⟩
  · exact (norm_positiveProbeGradient_le g v (hpos hv)).trans
      ((hC₁ ⟨v, hv, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (norm_positiveProbeHessian_le g v (hpos hv)).trans
      ((hC₂ ⟨v, hv, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _)))

lemma isOpen_positiveSpatialDomain (n : ℕ) : IsOpen (PositiveSpatialDomain n) := by
  simpa only [PositiveSpatialDomain, Set.ofPred_forall] using
    isOpen_iInter_of_finite (fun i : Fin n => isOpen_lt continuous_const (continuous_apply i))

lemma positiveProbeGradient_coordinate_complex {n : ℕ} (g : EPlus) (v : Fin n → ℝ)
    (hv : v ∈ PositiveSpatialDomain n) (i : Fin n) :
    (positiveProbeGradient g v (Pi.single i 1) : ℂ) = productFirst (positiveComplexProbe g) v i := by
  rw [positiveProbeGradient_coordinate, productFirst, deriv_positiveComplexProbe_eq g (hv i)]
  simp only [positiveComplexProbe, Complex.ofReal_mul, Complex.ofReal_prod]

lemma positiveProbeHessian_diagonal_complex {n : ℕ} (g : EPlus) (v : Fin n → ℝ)
    (hv : v ∈ PositiveSpatialDomain n) (i : Fin n) :
    (positiveProbeHessian g v (Pi.single i 1) (Pi.single i 1) : ℂ) =
      productSecond (positiveComplexProbe g) v i := by
  rw [positiveProbeHessian_diagonal, productSecond, deriv₂_positiveComplexProbe_eq g (hv i)]
  simp only [positiveComplexProbe, Complex.ofReal_mul, Complex.ofReal_prod]

lemma positiveProbeHessian_mixed {n : ℕ} (g : EPlus) (v : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) : positiveProbeHessian g v (Pi.single i 1) (Pi.single j 1) =
      deriv (positiveProbe g) (v i) * deriv (positiveProbe g) (v j) *
        ∏ k ∈ (Finset.univ.erase j).erase i, positiveProbe g (v k) := by
  simp [positiveProbeHessian, positivePartialGradient, positiveSubproductGradient,
    positivePartialOn, positiveSpatialProj, Pi.single_apply, hij.symm, mul_comm, mul_left_comm, mul_assoc]

/-- One compact positive neighbourhood supplies the common local envelope needed for differentiating
both event-averaged spatial jets. -/
theorem exists_positiveProbeSpatialJets_local_bound {n : ℕ} (v : Fin n → ℝ)
    (hv : v ∈ PositiveSpatialDomain n) :
    ∃ (K : Set (Fin n → ℝ)) (C : ℝ), K ∈ 𝓝 v ∧ IsCompact K ∧
      K ⊆ PositiveSpatialDomain n ∧ 0 ≤ C ∧ ∀ (g : EPlus) (w : Fin n → ℝ), w ∈ K →
        ‖positiveProbeGradient g w‖ ≤ C ∧ ‖positiveProbeHessian g w‖ ≤ C := by
  obtain ⟨K, hK, hvK, hpos⟩ := exists_compact_subset (isOpen_positiveSpatialDomain n) hv
  obtain ⟨C, hC, hb⟩ := exists_bound_positiveProbeSpatialJets hK hpos
  exact ⟨K, C, mem_interior_iff_mem_nhds.mp hvK, hK, hpos, hC, hb⟩

end LaguerrePolyaEvolutions
