import GLNSpde.Entire.HuaPickrellISDEState
import GLNSpde.Finite.HuaPickrellAdapterNativeTransition
import ISDE.Intertwiners.HuaPickrellFinitePath

/-! The actual ISDE finite signed path family solves the exact receiving
Cauchy equation. The native strong trajectory and the whole raw path law
are used; no weak uniqueness theorem is assumed. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open InterlacingDiffusions.Stochastic
open scoped Topology NNReal

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft

private instance huaPickrellPolishW (n : ℕ) : PolishSpace (W n) :=
  inferInstanceAs (PolishSpace (OrbitalBeta.Draft.Row n))

def huaPickrellISDEFinitePointLaw (s : ℂ) (n : ℕ) (x : W (n+1)) : PathLaw (W (n+1)) :=
  ISDE.pointLaw (ISDE.huaPickrellFinitePathFamily s n) (signedISDERowHomeomorph (n+1) x)

private theorem huaPickrell_pathMeasure_eq_of_raw {n : ℕ}
    (μ ν : Measure (Path (W n)))
    (h : μ.map (fun p : Path (W n) => fun t => p t) =
      ν.map (fun p : Path (W n) => fun t => p t)) : μ = ν := by
  let E := fun p : Path (W n) => fun t => p t
  have hE : Measurable E := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  let D := fun p : Path (W n) => fun k : ℕ => p (TopologicalSpace.denseSeq Time k)
  have hD : MeasurableEmbedding D := by
    let := ISDE.polishSpace_path (W n)
    apply Measurable.measurableEmbedding
    · exact Measurable.of_eval fun k => ContinuousMap.measurable_eval _
    · intro p q hpq
      apply ContinuousMap.coe_injective
      exact (TopologicalSpace.denseRange_denseSeq Time).equalizer p.continuous q.continuous hpq
  apply hD.map_injective
  let R := fun f : Time → W n => fun k : ℕ => f (TopologicalSpace.denseSeq Time k)
  have hR : Measurable R := Measurable.of_eval fun k => measurable_pi_apply _
  have hh := congrArg (fun ρ : Measure (Time → W n) => ρ.map R) h
  change (μ.map E).map R = (ν.map E).map R at hh
  rw [Measure.map_map hR hE, Measure.map_map hR hE] at hh
  exact hh

/-- The receiving weak law from the native transition witness is precisely
the imported canonical finite point-path law, at tied or strict starts. -/
theorem huaPickrellISDEFinitePointLaw_solvesSDE (s : ℂ) (n : ℕ) (x : W (n+1)) :
    startsAt (huaPickrellISDEFinitePointLaw s n x) x ∧
      solvesSDE (huaPickrellISDEFinitePointLaw s n x)
        (fun y i => y.1 i) (fun y i => hpFiniteDiffusion y.1 i)
        (fun y i => hpFiniteDrift s y.1 i) := by
  classical
  obtain ⟨K,_,X,hX,_,μ,hμ0,hμSDE,hRaw⟩ :=
    exists_finiteHP_law_with_native_transition (n+1) (Nat.succ_pos n) s x
  let P := constructedLogBrownianMeasure (n+1)
  let D := huaPickrellConstructedBasis (n+1)
  have hTraj := hX.1.1
  obtain ⟨G,hG,hfull,hprops⟩ := exists_measurable_full_set hTraj.continuous
  let V : ConstructedLogBrownianSpace (n+1) → Path (W (n+1)) := fun ω =>
    if h : ω ∈ G then
      ⟨fun t => huaPickrellChamberToW (X t ω),
        (huaPickrellChamberHomeomorph (n+1)).continuous.comp (hprops ω h)⟩
    else ContinuousMap.const Time x
  have hV : Measurable V := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have he : (fun ω => V ω t) = G.piecewise
        (fun ω => huaPickrellChamberToW (X t ω)) (fun _ => x) := by
      funext ω
      by_cases h : ω ∈ G <;> simp [V,h]
    rw [he]
    exact ((huaPickrellChamberHomeomorph (n+1)).continuous.measurable.comp
      ((hTraj.adapted t).mono (D.filtration.le t)).measurable).piecewise hG measurable_const
  have hAgree : ∀ᵐ ω ∂P, ∀ t, V ω t = huaPickrellChamberToW (X t ω) :=
    hfull.mono fun ω h t => by simp [V,h]
  have hKer : ISDE.huaPickrellFinitePathKernel s n (signedISDERowHomeomorph (n+1) x) = P.map V := by
    apply ISDE.huaPickrellFinitePathKernel_eq_map_solution D
      (signedISDERowHomeomorph (n+1) x) hX
    exact hAgree
  have hE : Measurable (fun p : Path (W (n+1)) => fun t => p t) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have heq : huaPickrellISDEFinitePointLaw s n x = μ := by
    apply Subtype.ext
    apply huaPickrell_pathMeasure_eq_of_raw
    change (ISDE.huaPickrellFinitePathKernel s n _).map _ = _
    trans P.map (fun ω t => huaPickrellChamberToW (X t ω))
    · rw [hKer, Measure.map_map hE hV]
      apply Measure.map_congr
      exact hAgree.mono fun _ h => funext h
    · exact hRaw.symm
  simpa only [heq] using And.intro hμ0 hμSDE

end GLNSpde
