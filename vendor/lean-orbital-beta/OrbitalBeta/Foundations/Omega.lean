module

public import OrbitalBeta.Draft.Definitions
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

 
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace OrbitalBeta.Foundations
open Draft

@[ext] theorem omega_ext {ω η : Omega}
    (hp : ω.alphaPlus = η.alphaPlus) (hm : ω.alphaMinus = η.alphaMinus)
    (h1 : ω.gamma1 = η.gamma1) (h2 : ω.gamma2 = η.gamma2) : ω = η := by
  cases ω
  cases η
  cases hp
  cases hm
  cases h1
  cases h2
  rfl

theorem deltaCoordinates_injective : Function.Injective Omega.deltaCoordinates := by
  intro ω η h
  have hp : ω.alphaPlus = η.alphaPlus := congrArg Prod.fst h
  have hm : ω.alphaMinus = η.alphaMinus := congrArg (fun x => x.2.1) h
  have h1 : ω.gamma1 = η.gamma1 := congrArg (fun x => x.2.2.1) h
  have hd : ω.delta = η.delta := congrArg (fun x => x.2.2.2) h
  apply omega_ext hp hm h1
  simp only [Omega.delta, hp, hm] at hd
  linarith

def omegaZero : Omega where
  alphaPlus := fun _ => 0
  alphaMinus := fun _ => 0
  gamma1 := 0
  gamma2 := 0
  plus_nonneg := fun _ => le_rfl
  minus_nonneg := fun _ => le_rfl
  plus_antitone := fun _ _ _ => le_rfl
  minus_antitone := fun _ _ _ => le_rfl
  plus_sq_summable := by simp
  minus_sq_summable := by simp
  gamma2_nonneg := le_rfl

instance : Inhabited Omega := ⟨omegaZero⟩
instance : BorelSpace Omega := ⟨rfl⟩

theorem continuous_deltaCoordinates : Continuous Omega.deltaCoordinates :=
  continuous_induced_dom

theorem continuous_alphaPlus : Continuous (fun ω : Omega => ω.alphaPlus) :=
  continuous_deltaCoordinates.fst

theorem continuous_alphaMinus : Continuous (fun ω : Omega => ω.alphaMinus) :=
  continuous_deltaCoordinates.snd.fst

theorem continuous_alphaPlus_eval (k : ℕ) : Continuous (fun ω : Omega => ω.alphaPlus k) :=
  (continuous_apply k).comp continuous_alphaPlus

theorem continuous_alphaMinus_eval (k : ℕ) : Continuous (fun ω : Omega => ω.alphaMinus k) :=
  (continuous_apply k).comp continuous_alphaMinus

theorem continuous_gamma1 : Continuous Omega.gamma1 :=
  continuous_deltaCoordinates.snd.snd.fst

theorem continuous_delta : Continuous Omega.delta :=
  continuous_deltaCoordinates.snd.snd.snd

theorem measurable_deltaCoordinates : Measurable Omega.deltaCoordinates :=
  continuous_deltaCoordinates.measurable

theorem measurable_alphaPlus : Measurable (fun ω : Omega => ω.alphaPlus) :=
  continuous_alphaPlus.measurable

theorem measurable_alphaMinus : Measurable (fun ω : Omega => ω.alphaMinus) :=
  continuous_alphaMinus.measurable

theorem measurable_alphaPlus_eval (k : ℕ) : Measurable (fun ω : Omega => ω.alphaPlus k) :=
  (continuous_alphaPlus_eval k).measurable

theorem measurable_alphaMinus_eval (k : ℕ) : Measurable (fun ω : Omega => ω.alphaMinus k) :=
  (continuous_alphaMinus_eval k).measurable

theorem measurable_gamma1 : Measurable Omega.gamma1 := continuous_gamma1.measurable

theorem measurable_delta : Measurable Omega.delta := continuous_delta.measurable

theorem measurable_plus_square_sum :
    Measurable (fun ω : Omega => ∑' k, (ω.alphaPlus k)^2) :=
  Measurable.tsum fun k => (measurable_alphaPlus_eval k).pow_const 2

theorem measurable_minus_square_sum :
    Measurable (fun ω : Omega => ∑' k, (ω.alphaMinus k)^2) :=
  Measurable.tsum fun k => (measurable_alphaMinus_eval k).pow_const 2

theorem measurable_gamma2 : Measurable Omega.gamma2 := by
  have h := (measurable_delta.sub measurable_plus_square_sum).sub measurable_minus_square_sum
  convert h using 1
  funext ω
  change ω.gamma2 = (ω.gamma2 + (∑' k, (ω.alphaPlus k)^2) +
    ∑' k, (ω.alphaMinus k)^2) - (∑' k, (ω.alphaPlus k)^2) -
    ∑' k, (ω.alphaMinus k)^2
  ring

theorem omega_borel_deltaCoordinates :
    borel Omega = MeasurableSpace.comap Omega.deltaCoordinates inferInstance := by
  change @borel Omega (TopologicalSpace.induced Omega.deltaCoordinates _) = _
  rw [borel_comap, ← BorelSpace.measurable_eq]

theorem omega_borelCompatibility : OmegaBorelCompatibility := by
  apply le_antisymm
  · let m := MeasurableSpace.comap
      (fun ω : Omega => (ω.alphaPlus, ω.alphaMinus, ω.gamma1, ω.gamma2)) inferInstance
    change borel Omega ≤ m
    rw [omega_borel_deltaCoordinates]
    apply Measurable.comap_le
    let : MeasurableSpace Omega := m
    have hraw : Measurable
        (fun ω : Omega => (ω.alphaPlus, ω.alphaMinus, ω.gamma1, ω.gamma2)) :=
      comap_measurable _
    have hp : Measurable (fun ω : Omega => ω.alphaPlus) := hraw.fst
    have hm : Measurable (fun ω : Omega => ω.alphaMinus) := hraw.snd.fst
    have h1 : Measurable (fun ω : Omega => ω.gamma1) := hraw.snd.snd.fst
    have h2 : Measurable (fun ω : Omega => ω.gamma2) := hraw.snd.snd.snd
    have hps : Measurable (fun ω : Omega => ∑' k, (ω.alphaPlus k)^2) :=
      Measurable.tsum fun k => ((measurable_pi_apply k).comp hp).pow_const 2
    have hms : Measurable (fun ω : Omega => ∑' k, (ω.alphaMinus k)^2) :=
      Measurable.tsum fun k => ((measurable_pi_apply k).comp hm).pow_const 2
    exact hp.prodMk (hm.prodMk (h1.prodMk ((h2.add hps).add hms)))
  · exact (measurable_alphaPlus.prodMk (measurable_alphaMinus.prodMk
      (measurable_gamma1.prodMk measurable_gamma2))).comap_le

theorem isEmbedding_deltaCoordinates : Topology.IsEmbedding Omega.deltaCoordinates :=
  ⟨⟨rfl⟩, deltaCoordinates_injective⟩

instance : T2Space Omega := isEmbedding_deltaCoordinates.t2Space
instance : SecondCountableTopology Omega :=
  isEmbedding_deltaCoordinates.secondCountableTopology

theorem measurable_omega_iff_deltaCoordinates {X : Type*} [MeasurableSpace X]
    {f : X → Omega} : Measurable f ↔ Measurable (Omega.deltaCoordinates ∘ f) := by
  change @Measurable X Omega _ (borel Omega) f ↔ _
  rw [omega_borel_deltaCoordinates, measurable_comap_iff]

end OrbitalBeta.Foundations
