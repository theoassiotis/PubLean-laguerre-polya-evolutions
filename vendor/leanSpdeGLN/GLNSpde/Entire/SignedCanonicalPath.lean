module

public import GLNSpde.Entire.SignedCanonicalFinite
public import GLNSpde.Draft.Statements
import Mathlib.Topology.CompactOpen




@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace GLNSpde

open Draft

noncomputable def signedCanonicalPathHomeomorph : Path Upsilon ≃ₜ Path (LP (1 / 2)) where
  toEquiv := (Homeomorph.refl Time).continuousMapCongr signedCanonicalHomeomorph
  continuous_toFun := by
    change Continuous (fun p : Path Upsilon =>
      (⟨signedCanonicalHomeomorph, signedCanonicalHomeomorph.continuous⟩ : C(Upsilon, LP (1 / 2))).comp
        (p.comp (ContinuousMap.id Time)))
    simp only [ContinuousMap.comp_id]
    exact ContinuousMap.continuous_postcomp _
  continuous_invFun := by
    change Continuous (fun p : Path (LP (1 / 2)) =>
      (⟨signedCanonicalHomeomorph.symm, signedCanonicalHomeomorph.symm.continuous⟩ :
        C(LP (1 / 2), Upsilon)).comp (p.comp (ContinuousMap.id Time)))
    simp only [ContinuousMap.comp_id]
    exact ContinuousMap.continuous_postcomp _

theorem signedCanonicalPathHomeomorph_eval (p : Path Upsilon) (t : Time) (z : ℂ) :
    (signedCanonicalPathHomeomorph p t).1.1 z = signedProduct (1 / 2) (p t) z :=
  signedCanonicalHomeomorph_apply (p t) z

noncomputable def signedCanonicalPathLaw (μ : PathLaw Upsilon) : PathLaw (LP (1 / 2)) :=
  μ.map signedCanonicalPathHomeomorph

noncomputable def signedCanonicalParticlePathLaw (μ : PathLaw (LP (1 / 2))) : PathLaw Upsilon :=
  μ.map signedCanonicalPathHomeomorph.symm

theorem signedCanonicalParticlePathLaw_inverse (μ : PathLaw Upsilon) :
    signedCanonicalParticlePathLaw (signedCanonicalPathLaw μ) = μ := by
  apply Subtype.ext
  change Measure.map signedCanonicalPathHomeomorph.symm
    (Measure.map signedCanonicalPathHomeomorph (μ : Measure (Path Upsilon))) = _
  rw [Measure.map_map signedCanonicalPathHomeomorph.symm.measurable signedCanonicalPathHomeomorph.measurable]
  simp

theorem signedCanonicalPathLaw_inverse (μ : PathLaw (LP (1 / 2))) :
    signedCanonicalPathLaw (signedCanonicalParticlePathLaw μ) = μ := by
  apply Subtype.ext
  change Measure.map signedCanonicalPathHomeomorph
    (Measure.map signedCanonicalPathHomeomorph.symm (μ : Measure (Path (LP (1 / 2))))) = _
  rw [Measure.map_map signedCanonicalPathHomeomorph.measurable signedCanonicalPathHomeomorph.symm.measurable]
  simp

/-- Both path-law pushforwards are continuous in their weak topologies. -/
noncomputable def signedCanonicalPathLawHomeomorph : PathLaw Upsilon ≃ₜ PathLaw (LP (1 / 2)) where
  toEquiv := {
    toFun := signedCanonicalPathLaw
    invFun := signedCanonicalParticlePathLaw
    left_inv := signedCanonicalParticlePathLaw_inverse
    right_inv := signedCanonicalPathLaw_inverse }
  continuous_toFun := ProbabilityMeasure.continuous_map signedCanonicalPathHomeomorph.continuous
  continuous_invFun := ProbabilityMeasure.continuous_map signedCanonicalPathHomeomorph.symm.continuous

theorem signedCanonicalPathLaw_graph (μ : PathLaw Upsilon) :
    graphLaw (fun p q => ∀ t z, (q t).1.1 z = signedProduct (1 / 2) (p t) z)
      μ (signedCanonicalPathLaw μ) :=
  ⟨signedCanonicalPathHomeomorph, signedCanonicalPathHomeomorph.measurable,
    Eventually.of_forall signedCanonicalPathHomeomorph_eval, rfl⟩

theorem signedCanonicalPathLaw_tendsto_iff {μ : PathLaw Upsilon} {μN : ℕ → PathLaw Upsilon} :
    Tendsto (fun n => signedCanonicalPathLaw (μN n)) atTop (𝓝 (signedCanonicalPathLaw μ)) ↔
      Tendsto μN atTop (𝓝 μ) :=
  signedCanonicalPathLawHomeomorph.isEmbedding.tendsto_nhds_iff.symm

/-- The literal finite Cauchy polynomial law at the source rank scaling. -/
noncomputable def finiteSignedPolynomialLaw {n : ℕ} (μ : PathLaw (W n)) : PathLaw (LP (1 / 2)) :=
  μ.map (fun p => (finiteSignedPolynomial n).comp p)

theorem finiteSignedPolynomialLaw_graph {n : ℕ} (μ : PathLaw (W n)) :
    graphLaw (fun p q => ∀ t z, (q t).1.1 z = reversePolynomial (scaledRow (p t).1) z)
      μ (finiteSignedPolynomialLaw μ) := by
  let f := fun p : Path (W n) => (finiteSignedPolynomial n).comp p
  have hf : Measurable f := (finiteSignedPolynomial n).continuous_postcomp.measurable
  exact ⟨f, hf, Eventually.of_forall fun _ _ _ => rfl, (ProbabilityMeasure.toMeasure_map μ).symm⟩

/-- A finite enhanced graph law becomes exactly the literal polynomial law. -/
theorem signedCanonicalPathLaw_of_finite_graph {n : ℕ}
    {μ : PathLaw (W n)} {ν : PathLaw Upsilon}
    (h : graphLaw (fun p q => ∀ t, (q t).1 = signedEmbedding (p t).1) μ ν) :
    signedCanonicalPathLaw ν = finiteSignedPolynomialLaw μ := by
  obtain ⟨F, hF, hGraph, hν⟩ := h
  apply Subtype.ext
  change (ν : Measure (Path Upsilon)).map signedCanonicalPathHomeomorph =
    (μ : Measure (Path (W n))).map (fun p => (finiteSignedPolynomial n).comp p)
  rw [← hν, Measure.map_map signedCanonicalPathHomeomorph.measurable hF]
  apply Measure.map_congr
  filter_upwards [hGraph] with p hp
  ext t z
  have he : F p t = finiteSignedState (p t) := Subtype.ext ((hp t).trans (finiteSignedState_data (p t)).symm)
  change (signedCanonicalPathHomeomorph (F p) t).1.1 z = reversePolynomial (scaledRow (p t).1) z
  rw [signedCanonicalPathHomeomorph_eval, he, signedProduct_finiteSignedState]

/-- Enhanced compact-open path convergence and polynomial path convergence
are equivalent for the corresponding finite graph laws. -/
theorem finiteSignedPolynomialLaw_tendsto_iff_enhanced {rank : ℕ → ℕ}
    (μN : (n : ℕ) → PathLaw (W (rank n))) (νN : ℕ → PathLaw Upsilon) (ν : PathLaw Upsilon)
    (hGraph : ∀ n, graphLaw (fun p q => ∀ t, (q t).1 = signedEmbedding (p t).1) (μN n) (νN n)) :
    Tendsto (fun n => finiteSignedPolynomialLaw (μN n)) atTop (𝓝 (signedCanonicalPathLaw ν)) ↔
      Tendsto νN atTop (𝓝 ν) := by
  simp_rw [← signedCanonicalPathLaw_of_finite_graph (hGraph _)]
  exact signedCanonicalPathLaw_tendsto_iff

end GLNSpde
