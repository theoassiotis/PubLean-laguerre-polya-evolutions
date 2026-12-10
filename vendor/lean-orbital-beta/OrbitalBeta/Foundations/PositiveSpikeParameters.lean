module

public import OrbitalBeta.Foundations.PositiveSpikeOV
public import OrbitalBeta.Foundations.OmegaChart



@[expose] public section
noncomputable section
open MeasureTheory
open scoped Topology NNReal
namespace OrbitalBeta.Foundations
open Draft

def positiveSpikeParameterOmega (p : ℝ≥0 × ℝ) : Omega := positiveSpikeOmega p.1 p.2

theorem positiveSpikeParameterOmega_injective : Function.Injective positiveSpikeParameterOmega := by
  intro p q h
  have ha := congrArg (fun ω : Omega => ω.alphaPlus 0) h
  have hg := congrArg (fun ω : Omega => ω.gamma1) h
  simp only [positiveSpikeParameterOmega,positiveSpikeOmega_alphaPlus,ite_true,
    positiveSpikeOmega_gamma1] at ha hg
  apply Prod.ext
  · exact NNReal.coe_injective ha
  · linarith

theorem continuous_positiveSpikeParameterOmega : Continuous positiveSpikeParameterOmega := by
  apply continuous_induced_rng.mpr
  have ha : Continuous (fun p : ℝ≥0 × ℝ => (p.1:ℝ)) := NNReal.continuous_coe.comp continuous_fst
  have hp : Continuous (fun p : ℝ≥0 × ℝ => fun k : ℕ => if k = 0 then (p.1:ℝ) else 0) := by
    apply continuous_pi
    intro k
    by_cases hk : k = 0
    · simpa only [hk,ite_true] using ha
    · simp only [hk,ite_false]
      exact continuous_const
  have hm : Continuous (fun _ : ℝ≥0 × ℝ => fun _ : ℕ => (0 : ℝ)) := continuous_const
  have h := hp.prodMk (hm.prodMk ((continuous_snd.add ha).prodMk (ha.pow 2)))
  convert h using 1
  funext p
  dsimp only [Function.comp_apply,positiveSpikeParameterOmega,Omega.deltaCoordinates]
  rw [positiveSpikeOmega_delta]
  rfl

theorem measurableEmbedding_positiveSpikeParameterOmega : MeasurableEmbedding positiveSpikeParameterOmega :=
  continuous_positiveSpikeParameterOmega.measurableEmbedding positiveSpikeParameterOmega_injective

def positiveSpikeTheta (t : PositiveTheta) : ℝ≥0 := ⟨t.val,t.property.le⟩

theorem positiveSpikeTheta_ne_zero (t : PositiveTheta) : positiveSpikeTheta t ≠ 0 := by
  intro h
  have := congrArg (fun x : ℝ≥0 => (x:ℝ)) h
  exact (ne_of_gt t.property) this

def positiveSpikeRecover (ω : Omega) : ℝ≥0 × ℝ :=
  (⟨ω.alphaPlus 0,ω.plus_nonneg 0⟩,ω.gamma1-ω.alphaPlus 0)

theorem measurable_positiveSpikeRecover : Measurable positiveSpikeRecover :=
  ((measurable_alphaPlus_eval 0).subtype_mk).prodMk
    (measurable_gamma1.sub (measurable_alphaPlus_eval 0))

theorem positiveSpikeRecover_parameter (p : ℝ≥0 × ℝ) :
    positiveSpikeRecover (positiveSpikeParameterOmega p) = p := by
  apply Prod.ext
  · apply NNReal.coe_injective
    rfl
  · change p.2+(p.1:ℝ)-(p.1:ℝ) = p.2
    ring

end OrbitalBeta.Foundations
