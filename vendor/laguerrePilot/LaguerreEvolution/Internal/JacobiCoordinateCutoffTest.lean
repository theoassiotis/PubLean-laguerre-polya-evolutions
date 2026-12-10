module

public import LaguerreEvolution.Internal.VectorItoDerivatives
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! Literal nonsymmetric coordinate tests, flat on an open neighborhood of every
collision and equal to the coordinate on a neighborhood of separated states. -/

@[expose] public section

open Set Filter
open scoped BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def jacobiCoordinateCutoffWeight (n : ℕ) (δ : ℝ) (z : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, Real.smoothTransition (4 * (z i - z j)^2 / δ^2 - 1)

noncomputable def jacobiCoordinateCutoffTest (n : ℕ) (δ : ℝ) (i : Fin n)
    (z : Fin n → ℝ) : ℝ := jacobiCoordinateCutoffWeight n δ z * z i

lemma jacobiCoordinateCutoffWeight_contDiff (n : ℕ) (δ : ℝ) :
    ContDiff ℝ 2 (jacobiCoordinateCutoffWeight n δ) := by
  unfold jacobiCoordinateCutoffWeight
  apply contDiff_prod
  intro i _
  apply contDiff_prod
  intro j _
  fun_prop

lemma jacobiCoordinateCutoffTest_contDiff (n : ℕ) (δ : ℝ) (i : Fin n) :
    ContDiff ℝ 2 (jacobiCoordinateCutoffTest n δ i) :=
  (jacobiCoordinateCutoffWeight_contDiff n δ).mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

lemma jacobiCoordinateCutoffWeight_eq_one (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hz : ∀ i j, i ≠ j → δ^2/2 ≤ (z i-z j)^2) :
    jacobiCoordinateCutoffWeight n δ z = 1 := by
  classical
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j hj
  apply Real.smoothTransition.one_of_one_le
  have hh := hz i j (Ne.symm (Finset.mem_erase.mp hj).1)
  have hp : 2 ≤ 4*(z i-z j)^2/δ^2 :=
    (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by nlinarith only [hh])
  linarith only [hp]

lemma jacobiCoordinateCutoffTest_eventuallyEq_coordinate (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (i : Fin n) (z : Fin n → ℝ)
    (hz : ∀ j k, j ≠ k → δ ≤ |z j-z k|) :
    jacobiCoordinateCutoffTest n δ i =ᶠ[𝓝 z] (fun w => w i) := by
  classical
  have ht (j k : Fin n) (hjk : j ≠ k) : δ^2/2 < (z j-z k)^2 := by
    have hh := (sq_le_sq₀ hδ.le (abs_nonneg (z j-z k))).mpr (hz j k hjk)
    rw [sq_abs] at hh
    nlinarith only [hh,sq_pos_of_pos hδ]
  have hn : ∀ᶠ w in 𝓝 z, ∀ j k, j ≠ k → δ^2/2 < (w j-w k)^2 := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    by_cases hjk : j = k
    · exact Eventually.of_forall (by simp only [hjk,ne_eq,not_true_eq_false,IsEmpty.forall_iff,implies_true])
    · have hc : Continuous (fun w : Fin n → ℝ => (w j-w k)^2) := by fun_prop
      have hh : ∀ᶠ w in 𝓝 z, δ^2/2 < (w j-w k)^2 :=
        (isOpen_lt continuous_const hc).mem_nhds (ht j k hjk)
      exact hh.mono fun w hw _ => hw
  filter_upwards [hn] with w hw
  rw [jacobiCoordinateCutoffTest,jacobiCoordinateCutoffWeight_eq_one n δ hδ w
    (fun j k hjk => (hw j k hjk).le),one_mul]

lemma jacobiCoordinateCutoffWeight_eq_zero_of_small (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (j k : Fin n) (hjk : j ≠ k) (hgap : |z j-z k| ≤ δ/2) :
    jacobiCoordinateCutoffWeight n δ z = 0 := by
  classical
  have hh : (z j-z k)^2 ≤ δ^2/4 := by
    have ht := (sq_le_sq₀ (abs_nonneg (z j-z k)) (by positivity : 0 ≤ δ/2)).mpr hgap
    rw [sq_abs] at ht
    nlinarith only [ht]
  have hf : 4*(z j-z k)^2/δ^2 ≤ 1 :=
    (div_le_iff₀ (sq_pos_of_pos hδ)).mpr (by nlinarith only [hh])
  have hw := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hf)
  unfold jacobiCoordinateCutoffWeight
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm,Finset.mem_univ k⟩) hw

lemma jacobiCoordinateCutoffTest_eventuallyEq_zero_of_small (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (i : Fin n) (z : Fin n → ℝ) (j k : Fin n) (hjk : j ≠ k)
    (hgap : |z j-z k| < δ/2) :
    jacobiCoordinateCutoffTest n δ i =ᶠ[𝓝 z] (fun _ => 0) := by
  have hc : Continuous (fun w : Fin n → ℝ => |w j-w k|) := by fun_prop
  have hh : ∀ᶠ w in 𝓝 z, |w j-w k| < δ/2 :=
    (isOpen_lt hc continuous_const).mem_nhds hgap
  filter_upwards [hh] with w hw
  rw [jacobiCoordinateCutoffTest,
    jacobiCoordinateCutoffWeight_eq_zero_of_small n δ hδ w j k hjk hw.le,zero_mul]

lemma jacobiCoordinateCutoffTest_coordinate_jets (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (i : Fin n) (z : Fin n → ℝ) (hz : ∀ j k, j ≠ k → δ ≤ |z j-z k|) :
    jacobiCoordinateCutoffTest n δ i z = z i ∧
      (∀ j, vectorPartial (jacobiCoordinateCutoffTest n δ i) j z = if i = j then 1 else 0) ∧
      (∀ j k, vectorSecondPartial (jacobiCoordinateCutoffTest n δ i) j k z = 0) := by
  classical
  have he := jacobiCoordinateCutoffTest_eventuallyEq_coordinate n δ hδ i z hz
  refine ⟨he.eq_of_nhds,?_,?_⟩
  · intro j
    unfold vectorPartial
    rw [he.fderiv_eq]
    have hp : fderiv ℝ (fun w : Fin n → ℝ => w i) z = ContinuousLinearMap.proj i :=
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.fderiv
    rw [hp]
    simp only [ContinuousLinearMap.proj_apply,Pi.single_apply]
  · intro j k
    unfold vectorSecondPartial
    rw [he.fderiv.fderiv_eq]
    have hp : fderiv ℝ (fun w : Fin n → ℝ => w i) =
        fun _ => (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) := by
      funext w
      exact (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.fderiv
    rw [hp,fderiv_const_apply]
    simp

lemma jacobiCoordinateCutoffTest_zero_jets_of_small (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (i : Fin n) (z : Fin n → ℝ) (j k : Fin n) (hjk : j ≠ k)
    (hgap : |z j-z k| < δ/2) :
    jacobiCoordinateCutoffTest n δ i z = 0 ∧
      (∀ l, vectorPartial (jacobiCoordinateCutoffTest n δ i) l z = 0) ∧
      (∀ l m, vectorSecondPartial (jacobiCoordinateCutoffTest n δ i) l m z = 0) := by
  have he := jacobiCoordinateCutoffTest_eventuallyEq_zero_of_small n δ hδ i z j k hjk hgap
  refine ⟨he.eq_of_nhds,?_,?_⟩
  · intro l
    unfold vectorPartial
    rw [he.fderiv_eq,fderiv_const_apply]
    simp
  · intro l m
    unfold vectorSecondPartial
    rw [he.fderiv.fderiv_eq]
    simp [fderiv_fun_const]

end LaguerreGeneral.Internal
