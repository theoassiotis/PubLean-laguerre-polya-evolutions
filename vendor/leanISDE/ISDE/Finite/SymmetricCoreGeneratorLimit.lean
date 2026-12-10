import ISDE.Finite.SymmetricCoreMollifier
import ISDE.Finite.SymmetricGenerator
import Mathlib.Topology.MetricSpace.Algebra

/-! The formal generator passes to the limit of the symmetric mollified
tests on every compact subset of the strict ordered chamber. -/

open Filter Finset Set Topology
open scoped ContDiff Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ}

private abbrev StrictRows (N : ℕ) : Set (Fin N → ℝ) := {x | StrictAnti x}

private theorem isOpen_strictRows (N : ℕ) : IsOpen (StrictRows N) := by
  unfold StrictRows StrictAnti
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply j) (continuous_apply i)

private theorem continuousOn_unscaledInteractingDrift_strictRows (η : ℝ) (i : Fin N) :
    ContinuousOn (fun x => unscaledInteractingDrift η x i) (StrictRows N) := by
  unfold unscaledInteractingDrift
  apply ContinuousOn.add
  · exact (((continuous_apply i : Continuous (fun x : Fin N → ℝ => x i)).const_mul (-(η/2))).add
      continuous_const).continuousOn
  · apply continuousOn_finsetSum
    intro j _
    by_cases hij : j = i
    · simp [interaction,hij,continuousOn_const]
    · simp only [interaction,ite_eq_right hij]
      apply ((continuous_apply i).mul (continuous_apply j)).continuousOn.div
        ((continuous_apply i).sub (continuous_apply j)).continuousOn
      exact fun x hx => sub_ne_zero.mpr ((show StrictAnti x from hx).injective.ne (Ne.symm hij))

private theorem locallyUniform_const {X : Type*} [TopologicalSpace X] (f : X → ℝ) (s : Set X) :
    TendstoLocallyUniformlyOn (fun _ : ℕ => f) f atTop s := by
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  exact fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε

private theorem locallyUniform_finsetSum {X I : Type*} [TopologicalSpace X] {s : Set X}
    (J : Finset I) (F : I → ℕ → X → ℝ) (f : I → X → ℝ)
    (h : ∀ i ∈ J, TendstoLocallyUniformlyOn (F i) (f i) atTop s) :
    TendstoLocallyUniformlyOn (fun n x => ∑ i ∈ J, F i n x) (fun x => ∑ i ∈ J, f i x) atTop s := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa only [sum_empty] using locallyUniform_const (fun _ : X => 0) s
  | insert i J hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i J)).fun_add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem tends_vectorPartial {G : ℕ → (Fin N → ℝ) → ℝ} {g : (Fin N → ℝ) → ℝ}
    (h : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (G n)) (fderiv ℝ g) atTop (StrictRows N)) (i : Fin N) :
    TendstoLocallyUniformlyOn (fun n => vectorPartial (G n) i) (vectorPartial g i) atTop (StrictRows N) :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).uniformContinuous.comp_tendstoLocallyUniformlyOn h

private theorem tends_vectorSecondPartial {G : ℕ → (Fin N → ℝ) → ℝ} {g : (Fin N → ℝ) → ℝ}
    (h : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (G n))) (fderiv ℝ (fderiv ℝ g)) atTop (StrictRows N))
    (i j : Fin N) :
    TendstoLocallyUniformlyOn (fun n => vectorSecondPartial (G n) i j) (vectorSecondPartial g i j) atTop (StrictRows N) := by
  let a : ((Fin N → ℝ) →L[ℝ] ((Fin N → ℝ) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp
      (ContinuousLinearMap.apply ℝ ((Fin N → ℝ) →L[ℝ] ℝ) (Pi.single i 1))
  exact a.uniformContinuous.comp_tendstoLocallyUniformlyOn h

set_option maxHeartbeats 1400000 in
/-- Proposition 3.7's mollified tests give convergence of the actual formal
operator on compact subsets of the strict chamber. -/
theorem exists_symmetricCoreMollification_generator (η : ℝ) (g : (Fin N → ℝ) → ℝ)
    (hg : ContDiff ℝ ∞ g) (hK : HasCompactSupport g) :
    ∃ G : ℕ → (Fin N → ℝ) → ℝ,
      (∀ n, ContDiff ℝ ∞ (G n) ∧ HasCompactSupport (G n) ∧
        ∀ (σ : Equiv.Perm (Fin N)) x, G n (x ∘ σ) = G n x) ∧
      TendstoUniformly G (extensionBySorting g) atTop ∧
      TendstoLocallyUniformlyOn (fun n => unscaledInteractingGenerator η (G n))
        (unscaledInteractingGenerator η g) atTop {x | StrictAnti x} := by
  obtain ⟨G,hG,hValue,hJets⟩ := exists_symmetricCoreMollification g hg hK
  have hD : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (G n)) (fderiv ℝ g) atTop (StrictRows N) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_strictRows N)).mpr fun K hKS hK => (hJets K hK hKS).1
  have hD₂ : TendstoLocallyUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (G n)))
      (fderiv ℝ (fderiv ℝ g)) atTop (StrictRows N) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_strictRows N)).mpr fun K hKS hK => (hJets K hK hKS).2
  let c (i : Fin N) (x : Fin N → ℝ) := (x i)^2/2
  let d (i : Fin N) (x : Fin N → ℝ) := unscaledInteractingDrift η x i
  let F (i : Fin N) (n : ℕ) (x : Fin N → ℝ) := c i x * vectorSecondPartial (G n) i i x + d i x * vectorPartial (G n) i x
  let f (i : Fin N) (x : Fin N → ℝ) := c i x * vectorSecondPartial g i i x + d i x * vectorPartial g i x
  have hc₀ (i : Fin N) : Continuous (c i) := ((continuous_apply i).pow 2).div_const _
  have hg₂ : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hTF (i : Fin N) : TendstoLocallyUniformlyOn (F i) (f i) atTop (StrictRows N) :=
    ((locallyUniform_const (c i) _).fun_mul₀ (tends_vectorSecondPartial hD₂ i i)
      (hc₀ i).continuousOn (vectorSecondPartial_continuous g hg₂ i i).continuousOn).fun_add
    ((locallyUniform_const (d i) _).fun_mul₀ (tends_vectorPartial hD i)
      (continuousOn_unscaledInteractingDrift_strictRows η i) (vectorPartial_continuous g hg₂ i).continuousOn)
  refine ⟨G,hG,hValue,?_⟩
  have he (u : (Fin N → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) :
      unscaledInteractingGenerator η u = fun x => ∑ i, (c i x * vectorSecondPartial u i i x + d i x * vectorPartial u i x) := by
    funext x
    unfold unscaledInteractingGenerator
    simp_rw [endpoint_vectorPartial_line N u x _ ((hu.differentiable (by norm_num)).differentiableAt),
      endpoint_vectorSecondPartial_line N u hu x]
    rfl
  have hT := locallyUniform_finsetSum Finset.univ F f (fun i _ => hTF i)
  have hG₂ (n : ℕ) : ContDiff ℝ 2 (G n) := (hG n).1.of_le (by simp)
  simpa only [he g hg₂, funext (fun n => he (G n) (hG₂ n)), F, f] using hT

end ISDE.Finite
