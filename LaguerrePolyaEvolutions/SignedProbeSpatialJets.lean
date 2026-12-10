module

public import LaguerrePolyaEvolutions.ProbeOperatorBounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Real Fréchet jets of the complex signed product probes. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped BigOperators Topology
set_option maxRecDepth 3000
namespace LaguerrePolyaEvolutions

/-- Complex-valued real-linear coordinate projection. -/
def signedSpatialProj {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

@[simp] lemma signedSpatialProj_single {n : ℕ} (i j : Fin n) :
    signedSpatialProj i (Pi.single j 1) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [signedSpatialProj, h]

def signedPartialOn {n : ℕ} (g : E) (s : Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n) : ℂ :=
  deriv (signedProbe g) (v i) * ∏ j ∈ s.erase i, signedProbe g (v j)

def signedSubproductGradient {n : ℕ} (g : E) (s : Finset (Fin n)) (v : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℂ :=
  ∑ i ∈ s, signedPartialOn g s v i • signedSpatialProj i

def signedProbeGradient {n : ℕ} (g : E) (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  signedSubproductGradient g Finset.univ v

def signedPartialGradient {n : ℕ} (g : E) (v : Fin n → ℝ) (i : Fin n) :
    (Fin n → ℝ) →L[ℝ] ℂ :=
  (deriv (signedProbe g) (v i)) • signedSubproductGradient g (Finset.univ.erase i) v +
    (∏ j ∈ Finset.univ.erase i, signedProbe g (v j)) •
      ((deriv (deriv (signedProbe g)) (v i)) • signedSpatialProj i)

def signedProbeHessian {n : ℕ} (g : E) (v : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℂ) :=
  ∑ i, (signedPartialGradient g v i).smulRight (signedSpatialProj i)

lemma hasFDerivAt_signedProbe_coordinate {n : ℕ} (g : E) (v : Fin n → ℝ) (i : Fin n) :
    HasFDerivAt (fun w : Fin n → ℝ => signedProbe g (w i))
      ((deriv (signedProbe g) (v i)) • signedSpatialProj i) v := by
  have h : DifferentiableAt ℝ (signedProbe g) (v i) :=
    (signedProbe_contDiff g).differentiable (by norm_num) |>.differentiableAt
  have heq : (deriv (signedProbe g) (v i)) • signedSpatialProj i =
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv (signedProbe g) (v i))).comp
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) := by
    ext w
    simp [signedSpatialProj, Complex.real_smul, mul_comm]
  rw [heq]
  exact h.hasDerivAt.hasFDerivAt.comp v
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt

lemma hasFDerivAt_signedSubproduct {n : ℕ} (g : E) (s : Finset (Fin n)) (v : Fin n → ℝ) :
    HasFDerivAt (fun w => ∏ i ∈ s, signedProbe g (w i)) (signedSubproductGradient g s v) v := by
  have h := HasFDerivAt.finsetProd (u := s)
    (fun i _ => hasFDerivAt_signedProbe_coordinate g v i)
  simpa only [signedSubproductGradient, signedPartialOn, smul_smul, mul_comm] using h

/-- Genuine real first derivative of the complex signed product. -/
theorem hasFDerivAt_signedProductProbe {n : ℕ} (g : E) (v : Fin n → ℝ) :
    HasFDerivAt (signedProductProbe g) (signedProbeGradient g v) v :=
  hasFDerivAt_signedSubproduct g Finset.univ v

lemma hasFDerivAt_signedPartial {n : ℕ} (g : E) (v : Fin n → ℝ) (i : Fin n) :
    HasFDerivAt (fun w => signedPartialOn g Finset.univ w i) (signedPartialGradient g v i) v := by
  have h : DifferentiableAt ℝ (deriv (signedProbe g)) (v i) :=
    (signedProbe_contDiff g).differentiable_deriv_two.differentiableAt
  have hc : HasFDerivAt (fun w : Fin n → ℝ => deriv (signedProbe g) (w i))
      (deriv (deriv (signedProbe g)) (v i) • signedSpatialProj i) v := by
    have heq : (deriv (deriv (signedProbe g)) (v i)) • signedSpatialProj i =
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv (signedProbe g)) (v i))).comp
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) := by
      ext w
      simp [signedSpatialProj, Complex.real_smul, mul_comm]
    rw [heq]
    exact h.hasDerivAt.hasFDerivAt.comp v
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt
  exact hc.mul (hasFDerivAt_signedSubproduct g (Finset.univ.erase i) v)

/-- The Hessian differentiates the actual continuous-linear-map-valued gradient. -/
theorem hasFDerivAt_signedProbeGradient {n : ℕ} (g : E) (v : Fin n → ℝ) :
    HasFDerivAt (signedProbeGradient g) (signedProbeHessian g v) v := by
  have h := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n)))
    (fun i _ => (hasFDerivAt_signedPartial g v i).smul_const (signedSpatialProj i))
  have heq : signedProbeGradient g =
      ∑ i : Fin n, (fun w => signedPartialOn g Finset.univ w i • signedSpatialProj i) := by
    funext w
    simp only [signedProbeGradient, signedSubproductGradient, Finset.sum_apply]
  rw [heq]
  exact h

lemma signedProbeGradient_coordinate {n : ℕ} (g : E) (v : Fin n → ℝ) (i : Fin n) :
    signedProbeGradient g v (Pi.single i 1) = productFirst (signedProbe g) v i := by
  simp [signedProbeGradient, signedSubproductGradient, signedPartialOn,
    signedSpatialProj, Pi.single_apply, apply_ite, productFirst]

lemma signedProbeHessian_diagonal {n : ℕ} (g : E) (v : Fin n → ℝ) (i : Fin n) :
    signedProbeHessian g v (Pi.single i 1) (Pi.single i 1) = productSecond (signedProbe g) v i := by
  simp [signedProbeHessian, signedPartialGradient, signedSubproductGradient,
    signedPartialOn, signedSpatialProj_single, productSecond, mul_comm]

lemma signedProbeHessian_mixed {n : ℕ} (g : E) (v : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) : signedProbeHessian g v (Pi.single i 1) (Pi.single j 1) =
      deriv (signedProbe g) (v i) * deriv (signedProbe g) (v j) *
        ∏ k ∈ (Finset.univ.erase j).erase i, signedProbe g (v k) := by
  simp [signedProbeHessian, signedPartialGradient, signedSubproductGradient,
    signedPartialOn, signedSpatialProj_single, hij.symm, mul_comm, mul_left_comm, mul_assoc]

lemma norm_signedSpatialProj_le_one {n : ℕ} (i : Fin n) : ‖signedSpatialProj i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [signedSpatialProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs, one_mul] using norm_le_pi_norm v i

private lemma norm_signedSubproduct_le_one {n : ℕ} (g : E) (s : Finset (Fin n)) (v : Fin n → ℝ) :
    ‖∏ i ∈ s, signedProbe g (v i)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_signedProbe_le_one g (v i))

lemma norm_signedPartialOn_le {n : ℕ} (g : E) (s : Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    ‖signedPartialOn g s v i‖ ≤ Real.sqrt (signedSize g) := by
  rw [signedPartialOn, norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_signedSubproduct_le_one g (s.erase i) v)
    (norm_nonneg _)).trans (by simpa using norm_deriv_signedProbe_le_sqrt g (v i))

lemma norm_signedSubproductGradient_le {n : ℕ} (g : E) (s : Finset (Fin n)) (v : Fin n → ℝ) :
    ‖signedSubproductGradient g s v‖ ≤ s.card * Real.sqrt (signedSize g) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i ∈ s, ‖signedPartialOn g s v i • signedSpatialProj i‖ ≤
        ∑ _i ∈ s, Real.sqrt (signedSize g) := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (norm_signedSpatialProj_le_one i) (norm_nonneg _)).trans
        (by simpa using norm_signedPartialOn_le g s v i)
    _ = _ := by simp

lemma norm_signedProbeGradient_le_sqrt {n : ℕ} (g : E) (v : Fin n → ℝ) :
    ‖signedProbeGradient g v‖ ≤ n * Real.sqrt (signedSize g) := by
  simpa [signedProbeGradient] using norm_signedSubproductGradient_le g Finset.univ v

lemma norm_signedPartialGradient_le {n : ℕ} (g : E) (v : Fin n → ℝ) (i : Fin n) :
    ‖signedPartialGradient g v i‖ ≤ ((Finset.univ.erase i).card + 1 : ℕ) * signedSize g := by
  have hR := signedSize_nonneg g
  have h1 : ‖(deriv (signedProbe g) (v i)) •
      signedSubproductGradient g (Finset.univ.erase i) v‖ ≤
      (Finset.univ.erase i).card * signedSize g := by
    rw [norm_smul]
    calc
      _ ≤ Real.sqrt (signedSize g) * ((Finset.univ.erase i).card * Real.sqrt (signedSize g)) :=
        mul_le_mul (norm_deriv_signedProbe_le_sqrt g (v i))
          (norm_signedSubproductGradient_le g (Finset.univ.erase i) v)
          (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_left_comm, Real.mul_self_sqrt hR]
  have h2 : ‖(∏ j ∈ Finset.univ.erase i, signedProbe g (v j)) •
      ((deriv (deriv (signedProbe g)) (v i)) • signedSpatialProj i)‖ ≤ signedSize g := by
    rw [norm_smul, norm_smul]
    calc
      _ ≤ 1 * (signedSize g * 1) :=
        mul_le_mul (norm_signedSubproduct_le_one g (Finset.univ.erase i) v)
          (mul_le_mul (norm_deriv₂_signedProbe_le g (v i)) (norm_signedSpatialProj_le_one i)
            (norm_nonneg _) hR) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = _ := by ring
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))

private lemma norm_signedHessianTerm_le {n : ℕ} (L f : (Fin n → ℝ) →L[ℝ] ℂ) :
    ‖L.smulRight f‖ ≤ ‖L‖ * ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  rw [ContinuousLinearMap.smulRight_apply, norm_smul]
  exact (mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg _)).trans_eq (by ring)

/-- A rank-only envelope for the Hessian; it applies globally in the spatial variables. -/
lemma norm_signedProbeHessian_le_size {n : ℕ} (g : E) (v : Fin n → ℝ) :
    ‖signedProbeHessian g v‖ ≤ (n : ℝ) * (n + 1 : ℕ) * signedSize g := by
  unfold signedProbeHessian
  refine (norm_sum_le Finset.univ (fun i =>
    (signedPartialGradient g v i).smulRight (signedSpatialProj i))).trans ?_
  calc
    ∑ i, ‖(signedPartialGradient g v i).smulRight (signedSpatialProj i)‖ ≤
        ∑ _i : Fin n, (n + 1 : ℕ) * signedSize g := Finset.sum_le_sum fun i _ => by
      refine (norm_signedHessianTerm_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (norm_signedSpatialProj_le_one i) (norm_nonneg _)).trans ?_
      simp only [mul_one]
      refine (norm_signedPartialGradient_le g v i).trans ?_
      have hcard : (Finset.univ.erase i).card ≤ n := by simp
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hcard 1)
        (signedSize_nonneg g)
    _ = _ := by simp [mul_assoc]

/-- Both operator norms obey the moment envelope required for the signed averaging argument. -/
theorem norm_signedProbeSpatialJets_le {n : ℕ} (g : E) (v : Fin n → ℝ) :
    ‖signedProbeGradient g v‖ ≤ ((n : ℝ) + n * (n + 1 : ℕ)) * (1 + signedSize g) ∧
    ‖signedProbeHessian g v‖ ≤ ((n : ℝ) + n * (n + 1 : ℕ)) * (1 + signedSize g) := by
  have hR := signedSize_nonneg g
  have hsqrt : Real.sqrt (signedSize g) ≤ 1 + signedSize g := by
    nlinarith [Real.sq_sqrt hR, Real.sqrt_nonneg (signedSize g),
      sq_nonneg (Real.sqrt (signedSize g) - 1)]
  constructor
  · refine (norm_signedProbeGradient_le_sqrt g v).trans ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn1 : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hsqrt hn, mul_nonneg hn hn1]
  · refine (norm_signedProbeHessian_le_size g v).trans ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn1 : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hn hn1]

lemma continuous_signedPartialOn_joint {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    Continuous (fun p : E × (Fin n → ℝ) => signedPartialOn p.1 s p.2 i) := by
  exact (continuous_signedProbe_first_joint.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))).mul
    (continuous_finsetProd _ fun j _ => continuous_signedProbe_joint.comp
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)))

lemma continuous_signedSubproductGradient_joint {n : ℕ} (s : Finset (Fin n)) :
    Continuous (fun p : E × (Fin n → ℝ) => signedSubproductGradient p.1 s p.2) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_signedPartialOn_joint s i).smul continuous_const

/-- The first jet is jointly continuous in the state and all real spatial arguments. -/
theorem continuous_signedProbeGradient_joint {n : ℕ} :
    Continuous (fun p : E × (Fin n → ℝ) => signedProbeGradient p.1 p.2) :=
  continuous_signedSubproductGradient_joint Finset.univ

lemma continuous_signedPartialGradient_joint {n : ℕ} (i : Fin n) :
    Continuous (fun p : E × (Fin n → ℝ) => signedPartialGradient p.1 p.2 i) := by
  have hf : Continuous (fun p : E × (Fin n → ℝ) => deriv (signedProbe p.1) (p.2 i)) := continuous_signedProbe_first_joint.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  have hs : Continuous (fun p : E × (Fin n → ℝ) => deriv (deriv (signedProbe p.1)) (p.2 i)) := continuous_signedProbe_second_joint.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  exact (hf.smul (continuous_signedSubproductGradient_joint (Finset.univ.erase i))).add
    ((continuous_finsetProd _ fun j _ => continuous_signedProbe_joint.comp
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))).smul
        (hs.smul continuous_const))

set_option maxSynthPendingDepth 4 in
/-- Joint continuity of the complex Hessian in the genuine operator norm. -/
theorem continuous_signedProbeHessian_joint {n : ℕ} :
    Continuous (fun p : E × (Fin n → ℝ) => signedProbeHessian p.1 p.2) := by
  let : ContinuousAdd ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℂ)) :=
    (inferInstance : IsTopologicalAddGroup ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℂ))).toContinuousAdd
  apply continuous_finsetSum
  intro i _
  let T : ℂ →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℂ) :=
    (ContinuousLinearMap.toSpanSingleton ℂ (signedSpatialProj i)).restrictScalars ℝ
  have hc := (ContinuousLinearMap.compL ℝ (Fin n → ℝ) ℂ ((Fin n → ℝ) →L[ℝ] ℂ) T).continuous.comp
    (continuous_signedPartialGradient_joint i)
  convert hc using 1
  funext p
  ext x y
  simp [T]

/-- One common growth envelope bounds both spatial jets on every compact chamber subset. -/
theorem exists_bound_signedProbeSpatialJets {n : ℕ} (K : Set (Fin n → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E) (v : Fin n → ℝ), v ∈ K →
      ‖signedProbeGradient g v‖ ≤ C * (1 + signedSize g) ∧
      ‖signedProbeHessian g v‖ ≤ C * (1 + signedSize g) := by
  refine ⟨(n : ℝ) + n * (n + 1 : ℕ), by positivity, fun g v _ => ?_⟩
  exact norm_signedProbeSpatialJets_le g v

/-- Every spatial point has a compact neighbourhood with the signed moment envelope. -/
theorem exists_signedProbeSpatialJets_local_bound {n : ℕ} (v : Fin n → ℝ) :
    ∃ (K : Set (Fin n → ℝ)) (C : ℝ), K ∈ 𝓝 v ∧ IsCompact K ∧ 0 ≤ C ∧
      ∀ (g : E) (w : Fin n → ℝ), w ∈ K →
        ‖signedProbeGradient g w‖ ≤ C * (1 + signedSize g) ∧
        ‖signedProbeHessian g w‖ ≤ C * (1 + signedSize g) := by
  obtain ⟨K, hK, hvK, _⟩ := exists_compact_subset isOpen_univ (mem_univ v)
  obtain ⟨C, hC, hb⟩ := exists_bound_signedProbeSpatialJets K
  exact ⟨K, C, mem_interior_iff_mem_nhds.mp hvK, hK, hC, hb⟩

/-- The exact signed dual generator uses the diagonal evaluations of these Fréchet jets. -/
theorem signedProbeOperator_eq_spatialJets {n : ℕ} (a b : ℝ) (g : E) (v : Fin n → ℝ) :
    signedProbeOperator a b g v =
      signedDualGenerator a v
        (fun i => signedProbeGradient g v (Pi.single i 1))
        (fun i => signedProbeHessian g v (Pi.single i 1) (Pi.single i 1)) +
      signedDualPotential b v * signedProductProbe g v := by
  simp only [signedProbeOperator, signedProbeGradient_coordinate, signedProbeHessian_diagonal]

end LaguerrePolyaEvolutions
