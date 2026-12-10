module

public import MatrixBougerol.PicardLawTransportInduction

/-! All finite joint histories determine the complete actual iterate law,
which in turn determines the actual global Picard limsup law. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory
open LaguerreGeneral.Internal MatrixBougerol.PicardLawTransportMaps
open MatrixBougerol.PicardLawTransportStep MatrixBougerol.JointInMeasureConvergence

namespace MatrixBougerol.PicardLawTransportLimit

def fullHistory {Ω : Type*} {n m : ℕ} (B : Fin m → ℝ≥0 → Ω → ℝ)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (ω : Ω) : HistoryIndex n m → ℝ
  | .inl (a, t) => B a t ω
  | .inr (j, t, i) => X j t ω i

theorem fullHistory_measurable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (B : Fin m → ℝ≥0 → Ω → ℝ) (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ)
    (mB : ∀ a t, Measurable (B a t)) (mX : ∀ k t, Measurable (X k t)) :
    Measurable (fullHistory B X) := by
  apply Measurable.of_eval
  intro z
  rcases z with ⟨a, t⟩ | ⟨k, t, i⟩
  · exact mB a t
  · exact (measurable_pi_apply i).comp (mX k t)

/-- Every finite restriction of the full field lies in a sufficiently long
history. No countability assumption is made on time or observation fields. -/
theorem fullHistory_identDistrib
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q] {n m : ℕ}
    (B : Fin m → ℝ≥0 → Ω → ℝ) (C : Fin m → ℝ≥0 → Ω' → ℝ)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℕ → ℝ≥0 → Ω' → Fin n → ℝ)
    (mB : ∀ a t, Measurable (B a t)) (mC : ∀ a t, Measurable (C a t))
    (mX : ∀ k t, Measurable (X k t)) (mY : ∀ k t, Measurable (Y k t))
    (h : ∀ k, IdentDistrib (picardHistory B X k) (picardHistory C Y k) P Q) :
    IdentDistrib (fullHistory B X) (fullHistory C Y) P Q := by
  classical
  apply identDistrib_of_finite_restrictions
    (fun z ω => fullHistory B X ω z) (fun z ω => fullHistory C Y ω z)
    (fullHistory_measurable B X mB mX).aemeasurable
    (fullHistory_measurable C Y mC mY).aemeasurable
  intro s
  let level : HistoryIndex n m → ℕ := fun z =>
    match z with | .inl _ => 0 | .inr (k, _, _) => k
  let k := s.sup level
  have hb : ∀ z ∈ s, level z ≤ k := fun z hz => Finset.le_sup hz
  have heX : (fun ω => s.restrict (fullHistory B X ω)) =
      fun ω => s.restrict (picardHistory B X k ω) := by
    funext ω z
    obtain ⟨z, hz⟩ := z
    rcases z with ⟨a, t⟩ | ⟨j, t, i⟩
    · rfl
    · have hj : j ≤ k := hb (.inr (j, t, i)) hz
      simp only [Finset.restrict_def, fullHistory, picardHistory, min_eq_left hj]
  have heY : (fun ω => s.restrict (fullHistory C Y ω)) =
      fun ω => s.restrict (picardHistory C Y k ω) := by
    funext ω z
    obtain ⟨z, hz⟩ := z
    rcases z with ⟨a, t⟩ | ⟨j, t, i⟩
    · rfl
    · have hj : j ≤ k := hb (.inr (j, t, i)) hz
      simp only [Finset.restrict_def, fullHistory, picardHistory, min_eq_left hj]
  rw [heX, heY]
  exact (h k).comp (Finset.measurable_restrict s)

/-- A measurable decoding retains all actual iterates and the entire
Brownian driver field from the flattened real observation field. -/
theorem measurable_decode_fullHistory (n m : ℕ) :
    Measurable (fun f : HistoryIndex n m → ℝ =>
      ((fun k t i => f (.inr (k, t, i))), (fun p : Fin m × ℝ≥0 => f (.inl p)))) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun k => Measurable.of_eval fun t =>
      Measurable.of_eval fun i => measurable_pi_apply _
  · exact Measurable.of_eval fun p => measurable_pi_apply _

/-- The actual global limsup limit and its full driver have the same law
whenever all actual finite Picard histories do. -/
theorem picard_globalLimit_joint_identDistrib
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q] {n m : ℕ}
    (B : Fin m → ℝ≥0 → Ω → ℝ) (C : Fin m → ℝ≥0 → Ω' → ℝ)
    (X : ℕ → ℝ≥0 → Ω → Fin n → ℝ) (Y : ℕ → ℝ≥0 → Ω' → Fin n → ℝ)
    (mB : ∀ a t, Measurable (B a t)) (mC : ∀ a t, Measurable (C a t))
    (mX : ∀ k t, Measurable (X k t)) (mY : ∀ k t, Measurable (Y k t))
    (h : ∀ k, IdentDistrib (picardHistory B X k) (picardHistory C Y k) P Q) :
    IdentDistrib
      (fun ω => ((fun t => vectorPicardGlobalLimit X t ω), (fun p : Fin m × ℝ≥0 => B p.1 p.2 ω)))
      (fun ω => ((fun t => vectorPicardGlobalLimit Y t ω), (fun p : Fin m × ℝ≥0 => C p.1 p.2 ω))) P Q := by
  have hd := (fullHistory_identDistrib B C X Y mB mC mX mY h).comp
    (measurable_decode_fullHistory n m)
  exact globalLimit_joint_identDistrib n X Y _ _ hd

end MatrixBougerol.PicardLawTransportLimit
