module

public import MatrixBougerol.ReverseBrownianFiltration
public import MatrixBougerol.CanonicalItoDriverNeg
public import MatrixBougerol.PicardLawTransportBrownian
public import MatrixBougerol.MultiplicativeDriverIndependence

/-! The actual signed reversed source model: true tags are R_W and false
tags are Btilde = -R_B. Full Brownian model data and joint path laws are
proved from the original independent coordinate family. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open MatrixBougerol.ReverseBrownianFiltration MatrixBougerol.CanonicalItoDriverNeg
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.RelativeNullAugmentation
open MatrixBougerol.PicardLawTransportBrownian MatrixBougerol.MultiplicativeDriverIndependence
open MatrixBougerol.AdaptedProcessIndependence
open MatrixBougerol.NaturalFiltrationItoTransfer

namespace MatrixBougerol.SignedReverseBrownianModel

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ}

noncomputable def signedReverseDriver
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (p : Bool × (n × n × Bool)) : ℝ≥0 → Ω → ℝ :=
  if p.1 then reverseDriver B T p else negDriver (reverseDriver B T p)

theorem signedReverse_true (T : ℝ≥0) (a : n × n × Bool) :
    signedReverseDriver B T (true,a) = reverseDriver B T (true,a) := rfl

theorem signedReverse_false (T : ℝ≥0) (a : n × n × Bool) :
    signedReverseDriver B T (false,a) = negDriver (reverseDriver B T (false,a)) := rfl

theorem signedReverse_true_family (T : ℝ≥0) :
    (fun a => signedReverseDriver B T (true,a)) =
      reverseDriver (fun a => B (true,a)) T := rfl

theorem signedReverse_isBrownian (hB : ∀ p, IsBrownianReal (B p) P) (T : ℝ≥0) :
    ∀ p, IsBrownianReal (signedReverseDriver B T p) P := by
  rintro ⟨b,a⟩
  cases b
  · exact negDriver_isBrownian (reverseDriver_isBrownian hB T (false,a))
  · exact reverseDriver_isBrownian hB T (true,a)

theorem signedReverse_measurable (mB : ∀ p t, Measurable[mΩ] (B p t)) (T : ℝ≥0) :
    ∀ p t, Measurable[mΩ] (signedReverseDriver B T p t) := by
  rintro ⟨b,a⟩ t
  cases b
  · exact (reverseDriver_measurable mB T (false,a) t).fun_neg
  · exact reverseDriver_measurable mB T (true,a) t

theorem signedReverse_path_indep (hpath : iIndepFun (fun p ω t => B p t ω) P) (T : ℝ≥0) :
    iIndepFun (fun p ω t => signedReverseDriver B T p t ω) P := by
  have hm (p : Bool × (n × n × Bool)) : Measurable
      (fun x : ℝ≥0 → ℝ => fun t => if p.1 then x t else -x t) := by
    apply Measurable.of_eval
    intro t
    cases p.1
    · exact (measurable_pi_apply t).fun_neg
    · exact measurable_pi_apply t
  have h := (reverseDriver_path_indep hpath T).comp
    (fun p (x : ℝ≥0 → ℝ) t => if p.1 then x t else -x t) hm
  convert! h using 1
  funext p ω t
  rcases p with ⟨b,a⟩
  cases b <;> rfl

variable [Fintype n] [DecidableEq n] [IsProbabilityMeasure P]

noncomputable def signedNaturalFiltration (mB : ∀ p t, Measurable[mΩ] (B p t))
    (T : ℝ≥0) : Filtration ℝ≥0 mΩ := naturalFiltration (signedReverse_measurable mB T)

noncomputable def signedAugmentedFiltration (mB : ∀ p t, Measurable[mΩ] (B p t))
    (T : ℝ≥0) : Filtration ℝ≥0 mΩ := relativeFiltration P (signedNaturalFiltration mB T)

omit [DecidableEq n] in
theorem signedReverse_adapted (mB : ∀ p t, Measurable[mΩ] (B p t)) (T : ℝ≥0)
    (p : Bool × (n × n × Bool)) :
    StronglyAdapted (signedNaturalFiltration mB T) (signedReverseDriver B T p) :=
  stronglyAdapted_coordinate (signedReverse_measurable mB T) p

omit [DecidableEq n] in
theorem W_natural_adapted_signed (mB : ∀ p t, Measurable[mΩ] (B p t)) (T : ℝ≥0)
    (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted
      (naturalFiltration (fun a t => reverseDriver_measurable mB T (true,a) t)) M) :
    StronglyAdapted (signedNaturalFiltration mB T) M :=
  stronglyAdapted_transfer (fun a t => signedReverse_measurable mB T (true,a) t)
    (signedNaturalFiltration mB T) (fun a => signedReverse_adapted mB T (true,a)) M hMa

theorem signedReverse_increment_indep
    (hB : ∀ p, IsBrownianReal (B p) P) (mB : ∀ p t, Measurable[mΩ] (B p t))
    (hpath : iIndepFun (fun p ω t => B p t ω) P) (T : ℝ≥0)
    (p : Bool × (n × n × Bool)) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω =>
      signedReverseDriver B T p t ω-signedReverseDriver B T p s ω) inferInstance)
      (signedNaturalFiltration mB T s) P :=
  coordinate_increment_indep_past (fun p => (signedReverse_isBrownian hB T p).toIsPreBrownianReal)
    (signedReverse_measurable mB T) (signedReverse_path_indep hpath T) p hst

theorem signedReverse_vector_increment_indep_augmented
    (hB : ∀ p, IsBrownianReal (B p) P) (mB : ∀ p t, Measurable[mΩ] (B p t))
    (hpath : iIndepFun (fun p ω t => B p t ω) P) (T : ℝ≥0)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω p =>
      signedReverseDriver B T p t ω-signedReverseDriver B T p s ω) inferInstance)
      (signedAugmentedFiltration (P := P) mB T s) P :=
  indep_relativeFiltration P (signedNaturalFiltration mB T) _ s
    (vector_increment_indep_past (fun p => (signedReverse_isBrownian hB T p).toIsPreBrownianReal)
      (signedReverse_measurable mB T) (signedReverse_path_indep hpath T) hst)

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
theorem signedReverse_blocks_indep (mB : ∀ p t, Measurable[mΩ] (B p t))
    (hpath : iIndepFun (fun p ω t => B p t ω) P) (T : ℝ≥0) :
    IndepFun (fun ω (p : (n × n × Bool) × ℝ≥0) => signedReverseDriver B T (true,p.1) p.2 ω)
      (fun ω (p : (n × n × Bool) × ℝ≥0) => signedReverseDriver B T (false,p.1) p.2 ω) P :=
  tagged_whole_paths_indep (signedReverseDriver B T) (signedReverse_measurable mB T)
    (signedReverse_path_indep hpath T)

omit [IsProbabilityMeasure P] in
theorem W_natural_process_indep_signed_B (mB : ∀ p t, Measurable[mΩ] (B p t))
    (hpath : iIndepFun (fun p ω t => B p t ω) P) (T : ℝ≥0)
    (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted
      (naturalFiltration (fun a t => signedReverse_measurable mB T (true,a) t)) M) :
    IndepFun (fun ω t => M t ω)
      (fun ω (p : (n × n × Bool) × ℝ≥0) => signedReverseDriver B T (false,p.1) p.2 ω) P :=
  indepFun_wholeProcess (fun a t => signedReverse_measurable mB T (true,a) t) M hMa _
    (signedReverse_blocks_indep mB hpath T)

omit [DecidableEq n] in
theorem signedReverse_field_identDistrib
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {C : (Bool × (n × n × Bool)) → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ p, IsBrownianReal (B p) P) (hC : ∀ p, IsBrownianReal (C p) Q)
    (mB : ∀ p t, Measurable[mΩ] (B p t)) (mC : ∀ p t, Measurable[mΩ'] (C p t))
    (hpath : iIndepFun (fun p ω t => B p t ω) P)
    (hpathC : iIndepFun (fun p ω t => C p t ω) Q) (T : ℝ≥0) :
    IdentDistrib (fun ω (p : (Bool × (n × n × Bool)) × ℝ≥0) =>
      signedReverseDriver B T p.1 p.2 ω) (fun ω p => C p.1 p.2 ω) P Q :=
  brownian_field_identDistrib (fun p => (signedReverse_isBrownian hB T p).toIsPreBrownianReal)
    (fun p => (hC p).toIsPreBrownianReal) (signedReverse_measurable mB T) mC
    (signedReverse_path_indep hpath T) hpathC

end MatrixBougerol.SignedReverseBrownianModel
