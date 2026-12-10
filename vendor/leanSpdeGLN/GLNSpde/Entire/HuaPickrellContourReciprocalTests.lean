import GLNSpde.Entire.ContourReciprocalLocalTests
import GLNSpde.Entire.HuaPickrellZeroResidual
import GLNSpde.Entire.HuaPickrellFixedContourReciprocal
import GLNSpde.Entire.HuaPickrellReciprocalPreExcessTests

/-! From the globally glued zero martingale tests of (69), recover the
reciprocal local tests of (70) and feed them into the checked signed
Brownian driver reconstruction. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped NNReal Topology
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The reciprocal martingale tests on any finite family of distinct
selected labels. Each stage uses one common zero chart and one clock for
its individual and mixed tests. -/
private theorem hpReciprocalTests_of_continuousZeroModels
    (s : ℂ) (μ : PathLaw (LP (1/2)))
    (X : Process HPJetPath (ι → ℝ)) (d : ι → Process HPJetPath ℝ)
    (label : ι → ZeroIndex) (hLabel : Injective label)
    (roots : HPJetPath → Time → ZeroIndex → ℝ)
    (hRoots : ∀ᵐ p ∂μ.toMeasure, ∀ t, labelsSignedZeros (p t).val (roots p t))
    (hModel : ∀ᵐ p ∂μ.toMeasure, ∀ t i, X t p i = huaPickrellZeroCoordinate (label i) t p ∧
      d i t p = huaPickrellZeroDrift s (label i) t p)
    (Y : ZeroIndex → HPJetPath → Path ℝ)
    (hYa : ∀ i, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => Y i p t))
    (hY : ∀ᵐ p ∂μ.toMeasure, ∀ i t, Y i p t =
      huaPickrellReciprocalParticlePath i p t - huaPickrellReciprocalParticlePath i p 0 -
        timeIntegral (fun r => hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p r) i) t)
    (hXa : StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) X)
    (hXc : ∀ p, Continuous (fun t => X t p))
    (hda : ∀ i, StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (d i))
    (hdc : ∀ i p, Continuous (fun t => d i t p))
    (hM : ∀ i, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (hpZeroContinuousNoise X d i))
    (hC : ∀ i j, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => hpZeroContinuousNoise X d i t p * hpZeroContinuousNoise X d j t p -
        hpZeroContinuousBracket X i j t p)) :
    (∀ i, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
        (fun t p => Y (label i) p t)) ∧
    ∀ i j, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => Y (label i) p t * Y (label j) p t -
        huaPickrellReciprocalBracket (label i) (label j) t p) := by
  let e (i : ι) (t : Time) (p : HPJetPath) :=
    hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p t) (label i)
  let B (i j : ι) := huaPickrellReciprocalBracket (label i) (label j)
  have hLabelX : ∀ᵐ p ∂μ.toMeasure, ∀ t i, X t p i = roots p t (label i) := by
    filter_upwards [hRoots, hModel] with p hp hMp t i
    exact (hMp t i).1.trans (huaPickrellZeroCoordinate_eq_of_labels (hp t) (label i))
  have hN : ∀ᵐ p ∂μ.toMeasure, ∀ t i, X t p i ≠ 0 := by
    filter_upwards [hRoots, hLabelX] with p hp hXp t i
    rw [hXp t i]
    have h := hp t
    cases hI : label i with
    | inl k => exact (h.2.1 k).ne
    | inr k => exact (h.2.2.2.1 k).ne'
  have hD : ∀ᵐ p ∂μ.toMeasure, ∀ t i,
      -((X t p i)^2)⁻¹ * d i t p + ((2 : ℝ≥0) : ℝ) * (X t p i)⁻¹ = e i t p := by
    filter_upwards [hRoots, hModel, hLabelX] with p hp hMp hXp t i
    rw [hXp t i, (hMp t i).2, huaPickrellZeroDrift_eq_of_labels s (hp t) (label i)]
    simpa only [NNReal.coe_ofNat] using
      hpFixedContourRootDrift_reciprocal_eq_preExcess s (label i) p (roots p) t (hp t)
  have hInv : ∀ᵐ p ∂μ.toMeasure, ∀ t i,
      (X t p i)⁻¹ = huaPickrellReciprocalParticlePath (label i) p t := by
    filter_upwards [hModel] with p hp t i
    rw [(hp t i).1, huaPickrellZeroCoordinate_eq_inv_particle, inv_inv]
  have hY' : ∀ᵐ p ∂μ.toMeasure, ∀ i t, Y (label i) p t =
      (X t p i)⁻¹ - (X 0 p i)⁻¹ - timeIntegral (fun r => e i r p) t := by
    filter_upwards [hY, hInv] with p hy hi i t
    rw [hi t i, hi 0 i]
    exact hy (label i) t
  have hB : ∀ᵐ p ∂μ.toMeasure, ∀ i j t, B i j t p = timeIntegral
      (fun r => if i = j then ((2 : ℝ≥0) : ℝ) * ((X r p i)⁻¹)^2 else 0) t := by
    filter_upwards [hInv] with p hp i j t
    by_cases h : i = j
    · simp only [h, B, huaPickrellReciprocalBracket, ite_true, NNReal.coe_ofNat,
        hp, timeIntegral, intervalIntegral.integral_const_mul]
    · have h' : label i ≠ label j := fun he => h (hLabel he)
      simp [h, h', B, huaPickrellReciprocalBracket, timeIntegral]
  exact local_reciprocalTests_of_continuousZeroModels 2 X d e hXa hXc hda hdc hN hD hM hC
    (fun i => Y (label i)) B (fun i => hYa (label i))
    (fun i j => stronglyAdapted_mono μ.toMeasure pathFiltration _
      (stronglyAdapted_huaPickrellReciprocalBracket (label i) (label j)))
    (fun i j => continuous_huaPickrellReciprocalBracket (label i) (label j)) hY' hB


/-- The globally glued zero martingales and compensated products yield
the weak pre-excess equation (70) by the paper's reciprocal map. For a
mixed test the finite label set is `{i,j}`, so it has one coordinate
for (i=j) and two different coordinates otherwise. -/
theorem huaPickrellReciprocalPreExcessWeakEquation_of_zeroLocalTests
    (s : ℂ) (μ : PathLaw (LP (1/2))) (hAss : assumption17 μ)
    (J : ZeroIndex → HPJetPath → Path ℝ)
    (A : ZeroIndex → ZeroIndex → HPJetPath → Path ℝ)
    (hVersion : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      (∀ i, J i p t = huaPickrellZeroResidual s i t p) ∧
      ∀ i j, A i j p t = huaPickrellZeroBracket i j t p)
    (hLocal : ∀ i, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => J i p t))
    (hComp : ∀ i j, isLocalMartingale μ.toMeasure (relativeFiltration μ.toMeasure pathFiltration)
      (fun t p => J i p t * J j p t - A i j p t)) :
    huaPickrellReciprocalPreExcessWeakEquation s μ := by
  classical
  obtain ⟨X₀, _, _, hXa, _, _, hX⟩ := exists_huaPickrellZeroProcessVersions s μ hAss
  obtain ⟨d₀, hda, hd⟩ := exists_huaPickrellZeroDriftVersions s μ hAss
  obtain ⟨Y, hYa, hY⟩ := exists_huaPickrellPreExcessResidualVersion s μ hAss
  obtain ⟨roots, hRoots⟩ := hAss
  have hAss : assumption17 μ := ⟨roots, hRoots⟩
  let F := relativeFiltration μ.toMeasure pathFiltration
  have hPair (i j : ZeroIndex) :
      isLocalMartingale μ.toMeasure F (fun t p => Y i p t) ∧
      isLocalMartingale μ.toMeasure F (fun t p => Y i p t * Y j p t -
        huaPickrellReciprocalBracket i j t p) := by
    let I := ↥({i, j} : Finset ZeroIndex)
    let i' : I := ⟨i, by simp⟩
    let j' : I := ⟨j, by simp⟩
    letI : Nonempty I := ⟨i'⟩
    let label : I → ZeroIndex := Subtype.val
    let X (t : Time) (p : HPJetPath) (k : I) := X₀ (label k) p t
    let d (k : I) (t : Time) (p : HPJetPath) := d₀ (label k) p t
    have hXac : StronglyAdapted F X := by
      intro t
      let : MeasurableSpace HPJetPath := F t
      exact (Measurable.of_eval (fun k : I => (hXa (label k) t).measurable)).stronglyMeasurable
    have hXc (p : HPJetPath) : Continuous (fun t => X t p) :=
      continuous_pi fun k => (X₀ (label k) p).continuous
    have hdc (k : I) (p : HPJetPath) : Continuous (fun t => d k t p) :=
      (d₀ (label k) p).continuous
    have hModel : ∀ᵐ p ∂μ.toMeasure, ∀ t k,
        X t p k = huaPickrellZeroCoordinate (label k) t p ∧
        d k t p = huaPickrellZeroDrift s (label k) t p := by
      filter_upwards [hX, hd] with p hx hD t k
      exact ⟨(hx t).1 (label k) |>.1, hD (label k) t⟩
    have hN : ∀ᵐ p ∂μ.toMeasure, ∀ t k,
        J (label k) p t = hpZeroContinuousNoise X d k t p := by
      filter_upwards [hVersion, hModel] with p hv hm t k
      rw [(hv t).1 (label k), huaPickrellZeroResidual, hpZeroContinuousNoise, (hm t k).1, (hm 0 k).1]
      simp_rw [(hm _ k).2]
    have hB : ∀ᵐ p ∂μ.toMeasure, ∀ t k l,
        A (label k) (label l) p t = hpZeroContinuousBracket X k l t p := by
      filter_upwards [hVersion, hModel] with p hv hm t k l
      rw [(hv t).2 (label k) (label l), huaPickrellZeroBracket, hpZeroContinuousBracket,
        diagonalSquareBracket]
      have hEqual : label k = label l ↔ k = l := Subtype.val_inj
      have hFunc (a : Time) : huaPickrellZeroBracketDensity (label k) (label l) a p =
          hpZeroContinuousRate X k l a p := by
        rw [huaPickrellZeroBracketDensity_eq, hpZeroContinuousRate, diagonalSquareRate,
          NNReal.coe_ofNat, (hm a k).1]
        by_cases h : k = l
        · simp only [ite_eq_left h, ite_eq_left (hEqual.mpr h)]
        · simp only [ite_eq_right h, ite_eq_right (fun ht => h (hEqual.mp ht))]
      simp_rw [hFunc]
    have hM (k : I) : isLocalMartingale μ.toMeasure F (hpZeroContinuousNoise X d k) :=
      hp_isLocalMartingale_congr (hLocal (label k))
        (stronglyAdapted_hpZeroContinuousNoise hXac (fun l => hda (label l)) hdc k)
        (continuous_hpZeroContinuousNoise hXc hdc k)
        (hN.mono fun _ h t => h t k)
    have hC (k l : I) :
        isLocalMartingale μ.toMeasure F (fun t p => hpZeroContinuousNoise X d k t p *
          hpZeroContinuousNoise X d l t p - hpZeroContinuousBracket X k l t p) := by
      have hNa := stronglyAdapted_hpZeroContinuousNoise hXac (fun l => hda (label l)) hdc
      have hNc := continuous_hpZeroContinuousNoise hXc hdc
      apply hp_isLocalMartingale_congr (hComp (label k) (label l))
        (((hNa k).mul (hNa l)).sub (stronglyAdapted_hpZeroContinuousBracket hXac hXc k l))
        (fun p => ((hNc k p).mul (hNc l p)).sub (continuous_hpZeroContinuousBracket hXc k l p))
      filter_upwards [hN, hB] with p hn hb t
      rw [hn t k, hn t l, hb t k l]
      rfl
    have H := hpReciprocalTests_of_continuousZeroModels s μ X d label Subtype.val_injective
      roots (hRoots.mono fun _ hp => hp.1) hModel Y hYa
      (hY.mono fun _ hp i t => (hp i t).2) hXac hXc (fun k => hda (label k)) hdc hM hC
    exact ⟨H.1 i', H.2 i' j'⟩
  exact huaPickrellReciprocalPreExcessWeakEquation_of_localTests s μ hAss Y hYa
    (huaPickrellPreExcessDrift_ae_intervalIntegrable s μ hAss)
    (hY.mono fun _ hp i t => (hp i t).2) (fun i => (hPair i i).1)
    (fun i j => (hPair i j).2)

end GLNSpde
