module

public import InterlacingDiffusions.Analysis.CompactDirichletResolventFlux
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-! Actual linear-flux uniqueness and compact Dirichlet boundary inversion.
Positive discount is used only in the genuine energy uniqueness step. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped NNReal Topology
namespace InterlacingDiffusions

/-- Homogeneous flux solutions combine by their actual linear equations. -/
theorem poissonFlux_homogeneous_combination {a b : ℝ → ℝ} {c k rate A C : ℝ}
    {Y Z : ℝ → ℝ × ℝ}
    (hY : IsScalarPoissonFluxSolution a b c k rate (fun _ => 0) A C Y)
    (hZ : IsScalarPoissonFluxSolution a b c k rate (fun _ => 0) A C Z) (α β : ℝ) :
    IsScalarPoissonFluxSolution a b c k rate (fun _ => 0) A C (fun t => α • Y t+β • Z t) := by
  intro t ht
  have hd := ((hY t ht).const_smul α).add ((hZ t ht).const_smul β)
  convert hd using 1
  ext <;> simp only [scalarPoissonFluxField,compactLinearFluxField,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,sub_zero] <;> ring

/-- Subtracting homogeneous solutions retains the original genuine forcing. -/
theorem poissonFlux_subtract_homogeneous {a b : ℝ → ℝ} {c k rate A C : ℝ} {f : ℝ → ℝ}
    {P Y Z : ℝ → ℝ × ℝ}
    (hP : IsScalarPoissonFluxSolution a b c k rate f A C P)
    (hY : IsScalarPoissonFluxSolution a b c k rate (fun _ => 0) A C Y)
    (hZ : IsScalarPoissonFluxSolution a b c k rate (fun _ => 0) A C Z) (α β : ℝ) :
    IsScalarPoissonFluxSolution a b c k rate f A C (fun t => P t-α • Y t-β • Z t) := by
  intro t ht
  have hd := ((hP t ht).sub ((hY t ht).const_smul α)).sub ((hZ t ht).const_smul β)
  convert hd using 1
  ext <;> simp only [scalarPoissonFluxField,compactLinearFluxField,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,sub_zero] <;> ring

/-- Evaluation at both genuine Dirichlet boundaries is a linear map on the
two actual homogeneous IVP coefficients. -/
def scalarFluxBoundaryMap (Y Z : ℝ → ℝ × ℝ) (l u : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun α := (α.1*(Y l).1+α.2*(Z l).1,α.1*(Y u).1+α.2*(Z u).1)
  map_add' α β := by ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' c α := by ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring

namespace ScalarDiffusionRegularOn
variable {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)

include R in
/-- Genuine flux solutions of the same source equation agree everywhere on a
compact segment once they meet at one actual interior point. -/
theorem poissonFlux_unique {c k A C rate : ℝ} {f : ℝ → ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hseg : Icc A C ⊆ I)
    {Y Z : ℝ → ℝ × ℝ}
    (hY : IsScalarPoissonFluxSolution a b c k rate f A C Y)
    (hZ : IsScalarPoissonFluxSolution a b c k rate f A C Z)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo A C) (h0 : Y t₀ = Z t₀) : EqOn Y Z (Icc A C) := by
  obtain ⟨K,hK⟩ := compactLinearFluxField_lipschitz_on_compact
    (scalarScaleDensity a b c k) (fun t => rate*scalarSpeedDensity a b c k t)
    (fun t => scalarSpeedDensity a b c k t*f t) A C
    ((R.scaleDensity_continuousOn hc k).mono hseg)
    ((continuousOn_const.mul (R.speedDensity_continuousOn hc hk)).mono hseg)
  exact ODE_solution_unique_of_mem_Icc
    (fun t ht => (hK t (Ioo_subset_Icc_self ht)).lipschitzOnWith) ht₀
    (HasDerivWithinAt.continuousOn hY)
    (fun t ht => (hY t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun _ _ => mem_univ _)
    (HasDerivWithinAt.continuousOn hZ)
    (fun t ht => (hZ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun _ _ => mem_univ _) h0

include R in
/-- Positive-discount energy uniqueness makes the actual two-boundary
homogeneous evaluation map invertible. No determinant invertibility is assumed. -/
theorem poissonFlux_boundary_surjective {c k A l u C rate : ℝ}
    (hc : c ∈ I) (hk : 0 < k) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) (hRate : 0 < rate)
    {Y Z : ℝ → ℝ × ℝ} (hY0 : Y A = (1,0)) (hZ0 : Z A = (0,1))
    (hY : IsScalarPoissonFluxSolution a b c k rate (fun _ => 0) A C Y)
    (hZ : IsScalarPoissonFluxSolution a b c k rate (fun _ => 0) A C Z) :
    Function.Surjective (scalarFluxBoundaryMap Y Z l u) := by
  have hAC : A < C := hAl.trans (hlu.trans huC)
  let m : ℝ := (l+u)/2
  have hm : m ∈ Ioo l u := by dsimp [m]; constructor <;> linarith
  have hmJ : m ∈ Ioo A C := ⟨hAl.trans hm.1,hm.2.trans huC⟩
  have hJI : Ioo A C ⊆ I := Ioo_subset_Icc_self.trans hseg
  let RJ : ScalarDiffusionRegularOn a b (Ioo A C) := {
    isOpen := isOpen_Ioo
    ordConnected := ordConnected_Ioo
    diffusion := R.diffusion.mono hJI
    positive := fun t ht => R.positive t (hJI ht)
    drift := R.drift.mono hJI }
  have hkernel (α : ℝ × ℝ) (hα : scalarFluxBoundaryMap Y Z l u α = 0) : α = 0 := by
    let H : ℝ → ℝ × ℝ := fun t => α.1 • Y t+α.2 • Z t
    have hH : IsScalarPoissonFluxSolution a b c k rate (fun _ => 0) A C H :=
      poissonFlux_homogeneous_combination hY hZ α.1 α.2
    obtain ⟨hHC,hHL⟩ := R.poisson_of_flux hc hk hseg continuousOn_const H hH
    have hleft : (H l).1 = 0 := by
      change α.1*(Y l).1+α.2*(Z l).1 = 0
      exact congrArg Prod.fst hα
    have hright : (H u).1 = 0 := by
      change α.1*(Y u).1+α.2*(Z u).1 = 0
      exact congrArg Prod.snd hα
    have hzero := RJ.eqOn_zero_of_homogeneousPoisson hHC (c := m) (k := 1) hmJ (by norm_num)
      ⟨hAl,hlu.trans huC⟩ ⟨hAl.trans hlu,huC⟩ hlu hRate
      (fun t ht => by simpa only [sub_zero] using hHL t ⟨hAl.trans_le ht.1,ht.2.trans_lt huC⟩)
      (by rw [hleft,zero_mul]) (by rw [hright,zero_mul])
    have hu0 : (H m).1 = 0 := hzero (Ioo_subset_Icc_self hm)
    have he : (fun t => (H t).1) =ᶠ[𝓝 m] fun _ => 0 :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hm) fun t ht => hzero (Ioo_subset_Icc_self ht)
    have hd0 : deriv (fun t => (H t).1) m = 0 := by simpa only [deriv_const] using he.deriv_eq
    have hDm : HasDerivAt H (scalarPoissonFluxField a b c k rate (fun _ => 0) m (H m)) m :=
      (hH m (Ioo_subset_Icc_self hmJ)).hasDerivAt (Icc_mem_nhds hmJ.1 hmJ.2)
    have hDm1 : HasDerivAt (fun t => (H t).1) (scalarScaleDensity a b c k m*(H m).2) m := hDm.fst
    have hd1 : deriv (fun t => (H t).1) m = scalarScaleDensity a b c k m*(H m).2 := hDm1.deriv
    have hv0 : (H m).2 = 0 := by
      have hh : scalarScaleDensity a b c k m*(H m).2 = 0 := hd1.symm.trans hd0
      exact (mul_eq_zero.mp hh).resolve_left (scalarScaleDensity_pos a b c hk m).ne'
    have hHm : H m = (0 : ℝ × ℝ) := Prod.ext hu0 hv0
    have hZero : IsScalarPoissonFluxSolution a b c k rate (fun _ => 0) A C (fun _ => 0) := by
      simpa only [zero_smul,add_zero] using poissonFlux_homogeneous_combination hY hZ 0 0
    have hAll := R.poissonFlux_unique hc hk hseg hH hZero hmJ hHm
    have hA := hAll ⟨le_rfl,hAC.le⟩
    have hHA : H A = α := by
      dsimp only [H]
      rw [hY0,hZ0]
      ext <;> simp
    exact hHA.symm.trans hA
  apply LinearMap.injective_iff_surjective.mp
  intro α β he
  have hh : scalarFluxBoundaryMap Y Z l u (α-β) = 0 := by rw [map_sub,he,sub_self]
  exact sub_eq_zero.mp (hkernel _ hh)

end ScalarDiffusionRegularOn
end InterlacingDiffusions
