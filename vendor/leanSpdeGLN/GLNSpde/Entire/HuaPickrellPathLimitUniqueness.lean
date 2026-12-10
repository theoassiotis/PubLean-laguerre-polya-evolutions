import GLNSpde.Draft.Conditional
import GLNSpde.Entire.HuaPickrellISDEPathLimit
import GLNSpde.Entire.HuaPickrellISDEFiniteUniqueness
import GLNSpde.Entire.HuaPickrellISDEApproximation
import GLNSpde.Entire.HuaPickrellProposition18Reduction

/-! The finite laws and the compact-open path-limit property select the
same canonical Cauchy law in Theorem 1.6 and Proposition 1.8. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace GLNSpde
open Draft

set_option backward.isDefEq.respectTransparency false in
/-- Every initial entire function has finite polynomial approximants at
the actual rank scaling, with its prescribed signed enhancement. -/
theorem exists_huaPickrellInitialPolynomialApproximation (f : LP (1/2)) :
    ∃ a : ∀ n, W (n+1), polynomialConverges (fun x => x.val) a f.val := by
  let v : Upsilon := signedCanonicalHomeomorph.symm f
  obtain ⟨b, hState⟩ := exists_huaPickrellFiniteSignedApproximation v
  refine ⟨b, (huaPickrell_initialPolynomial_tendsto_iff f b).mpr ?_⟩
  have hFn (n : ℕ) : finiteSignedPolynomial (n+1) (b n) = signedCanonicalHomeomorph (finiteSignedState (b n)) := by
    apply Subtype.ext
    apply Subtype.ext
    ext z
    change reversePolynomial (scaledRow (b n).val) z = _
    rw [signedCanonicalHomeomorph_apply, signedProduct_finiteSignedState]
  have hf : Tendsto (fun n => signedCanonicalHomeomorph (finiteSignedState (b n))) atTop
      (𝓝 (signedCanonicalHomeomorph v)) :=
    signedCanonicalHomeomorph.continuous.continuousAt.tendsto.comp hState
  simpa only [v, Homeomorph.apply_symm_apply] using hf.congr' (Eventually.of_forall fun n => (hFn n).symm)

private theorem finiteSignedPolynomialLaw_eq_of_graph {n : ℕ} {μ : PathLaw (W n)}
    {ν : PathLaw (LP (1/2))}
    (h : graphLaw (fun p q => ∀ t z, (q t).val.val z = reversePolynomial (scaledRow (p t).val) z) μ ν) :
    ν = finiteSignedPolynomialLaw μ := by
  obtain ⟨F, hF, he, hν⟩ := h
  apply Subtype.ext
  change ν.toMeasure = μ.toMeasure.map (fun p => (finiteSignedPolynomial n).comp p)
  rw [← hν]
  apply Measure.map_congr
  filter_upwards [he] with p hp
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  apply Subtype.ext
  ext z
  exact hp t z

/-- The receiving finite weak laws and entire path-limit clause determine
the actual canonical Cauchy path family, at every complex parameter. -/
theorem huaPickrellISDEEntireFamily_unique (s : ℂ) (finite : FiniteFamily W)
    (H : PathFamily (LP (1/2)))
    (hFinite : specifiesFiniteLaws (fun x => x.val) (fun x => hpFiniteDrift s x.val)
      (fun x => hpFiniteDiffusion x.val) finite)
    (hH : entirePathLimit Subtype.val (fun x => x.val) finite H) :
    H = huaPickrellISDEEntireFamily s := by
  have he : finite = huaPickrellISDEFinitePointLaw s := by
    funext n x
    exact ((hFinite n x _).mp ((huaPickrellISDEFinitePointLaw_specifiesFiniteLaws s n x _).mpr rfl)).symm
  rw [he] at hH
  funext f
  obtain ⟨a, ha⟩ := exists_huaPickrellInitialPolynomialApproximation f
  obtain ⟨μ, hμ, ht⟩ := hH f a ha
  have hCanon := tendsto_huaPickrellISDEPolynomialPaths s f a ha
  have hEq (n : ℕ) : μ n = finiteSignedPolynomialLaw (huaPickrellISDEFinitePointLaw s n (a n)) :=
    finiteSignedPolynomialLaw_eq_of_graph (hμ n)
  exact tendsto_nhds_unique ht (hCanon.congr fun n => (hEq n).symm)

/-- The canonical family suffices for the paper-facing universal
Proposition 1.8 statement. Its remaining reciprocal dynamics are explicit. -/
theorem proposition18OnCauchyLimit_of_canonical (s : ℂ)
    (h : ∀ f, proposition18 s (1/2) (huaPickrellISDEEntireFamily s f)) :
    proposition18OnCauchyLimit s := by
  intro finite H hFinite hH f
  rw [huaPickrellISDEEntireFamily_unique s finite H hFinite hH]
  exact h f

/-- The pre-excess equation (70) need only be established on the actual
canonical Cauchy law. Assumption 1.7 is still the exact premise for it. -/
theorem proposition18OnCauchyLimit_of_preExcessCanonical (s : ℂ)
    (h : ∀ f, assumption17 (huaPickrellISDEEntireFamily s f) →
      huaPickrellReciprocalPreExcessWeakEquation s (huaPickrellISDEEntireFamily s f)) :
    proposition18OnCauchyLimit s :=
  proposition18OnCauchyLimit_of_canonical s
    (fun f => proposition18_of_huaPickrellReciprocalPreExcessWeakEquation s
      (huaPickrellISDEEntireFamily s f) (h f))

end GLNSpde
