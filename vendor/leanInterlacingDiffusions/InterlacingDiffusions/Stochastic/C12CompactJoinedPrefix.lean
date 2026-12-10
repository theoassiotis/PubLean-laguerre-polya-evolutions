module

public import InterlacingDiffusions.Stochastic.CompactInterlacingPrefixOrientations
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWall
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixRestriction
public import InterlacingDiffusions.Stochastic.C12ReflectedPrefix

/-! Common-cutoff assembly of actual constructed reflected X prefixes and
actual unreflected Y prefixes on one supplied Brownian basis. Y auxiliary
barriers are strictly outside its actual path and carry literal zero pushes;
no physical Y wall, scalar construction, or joint independence is invented. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

section Unreflected
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {cutoff : Ω → ℝ≥0}

/-- Automatic auxiliary lower barrier, strictly below the actual Y path AE. -/
def UnreflectedPrefixEquation.selfLower
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff) : Ω → C(ℝ≥0, ℝ) :=
  fun ω => (ywDummyWalls S.path S.path ω).1

/-- Automatic auxiliary upper barrier, strictly above the actual Y path AE. -/
def UnreflectedPrefixEquation.selfUpper
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff) : Ω → C(ℝ≥0, ℝ) :=
  fun ω => (ywDummyWalls S.path S.path ω).2

/-- Retain the actual Y equation, with literal zero regulators and automatic
strict auxiliary barriers. No new bounds or endpoint hypothesis is needed. -/
def UnreflectedPrefixEquation.toReflectedSelf
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff) :
    ReflectedPrefixEquation P B hB ℱ hBa hind σ b S.selfLower S.selfUpper cutoff :=
  S.toTwoWall S.selfLower S.selfUpper
    ((ywDummyWalls_bounds S.path S.path S.continuous_path S.continuous_path).mono
      (fun _ h t _ => (h t).1))
    ((ywDummyWalls_bounds S.path S.path S.continuous_path S.continuous_path).mono
      (fun _ h t _ => (h t).2.2.1))

lemma UnreflectedPrefixEquation.self_no_contact
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff) :
    ∀ᵐ ω ∂P, ∀ t, S.path t ω ≠ S.selfLower ω t ∧ S.path t ω ≠ S.selfUpper ω t := by
  filter_upwards [S.continuous_path] with ω hc t
  simp only [UnreflectedPrefixEquation.selfLower,UnreflectedPrefixEquation.selfUpper,
    ywDummyWalls,dite_eq_left (show Continuous (fun s => S.path s ω) ∧
      Continuous (fun s => S.path s ω) from ⟨hc,hc⟩),ContinuousMap.coe_mk,min_self,max_self]
  constructor <;> linarith

lemma UnreflectedPrefixEquation.toReflectedSelf_lowerPush
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff) :
    S.toReflectedSelf.lowerPush = fun _ => 0 := rfl

lemma UnreflectedPrefixEquation.toReflectedSelf_upperPush
    (S : UnreflectedPrefixEquation P B hB ℱ hBa hind σ b cutoff) :
    S.toReflectedSelf.upperPush = fun _ => 0 := rfl

end Unreflected

section Joined
variable {I J Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (B : I ⊕ J → ℝ≥0 → Ω → ℝ) (hB : ∀ k, IsBrownianReal (B k) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ k, StronglyAdapted ℱ (B k))
  (hind : ∀ k s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B k t ω - B k s ω) inferInstance) (ℱ s) P)
  (σ b : I ⊕ J → ℝ → ℝ)
  (lower upper : I → Ω → C(ℝ≥0, ℝ))
  (cutX : I → Ω → ℝ≥0) (cutY : J → Ω → ℝ≥0)
  (X : ∀ i, ReflectedPrefixEquation P (B (.inl i)) (hB (.inl i)) ℱ (hBa (.inl i)) (hind (.inl i))
    (σ (.inl i)) (b (.inl i)) (lower i) (upper i) (cutX i))
  (Y : ∀ j, UnreflectedPrefixEquation P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
    (σ (.inr j)) (b (.inr j)) (cutY j))
  (κ : Ω → ℝ≥0) (hκX : ∀ i, ∀ᵐ ω ∂P, κ ω ≤ cutX i ω)
  (hκY : ∀ j, ∀ᵐ ω ∂P, κ ω ≤ cutY j ω)

/-- Join the exact X and Y equations on one common cutoff, retaining the
original coordinate drivers, coefficients, paths and X moving-wall pushes. -/
def joinedPrefix : ∀ k : I ⊕ J,
    ReflectedPrefixEquation P (B k) (hB k) ℱ (hBa k) (hind k) (σ k) (b k)
      (Sum.elim lower (fun j => (Y j).selfLower) k)
      (Sum.elim upper (fun j => (Y j).selfUpper) k) κ :=
  fun k => match k with
  | .inl i => (X i).restrictPrefix κ (hκX i) (lower i) (upper i)
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)
  | .inr j => (Y j).toReflectedSelf.restrictPrefix κ (hκY j) (Y j).selfLower (Y j).selfUpper
      (Eventually.of_forall fun _ _ _ => rfl) (Eventually.of_forall fun _ _ _ => rfl)

lemma joinedPrefix_path_inl (i : I) :
    (joinedPrefix B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY (.inl i)).path = (X i).path := rfl

lemma joinedPrefix_path_inr (j : J) :
    (joinedPrefix B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY (.inr j)).path = (Y j).path := rfl

lemma joinedPrefix_lowerPush_inr (j : J) :
    (joinedPrefix B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY (.inr j)).lowerPush = fun _ => 0 := rfl

lemma joinedPrefix_upperPush_inr (j : J) :
    (joinedPrefix B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY (.inr j)).upperPush = fun _ => 0 := rfl

lemma joinedPrefix_lowerPush_inl (i : I) :
    (joinedPrefix B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY (.inl i)).lowerPush = (X i).lowerPush := rfl

lemma joinedPrefix_upperPush_inl (i : I) :
    (joinedPrefix B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY (.inl i)).upperPush = (X i).upperPush := rfl

lemma joinedPrefix_state (t : ℝ≥0) (ω : Ω) :
    (fun k => (joinedPrefix B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY k).path t ω) =
      Sum.elim (fun i => (X i).path t ω) (fun j => (Y j).path t ω) := by
  funext k
  cases k <;> rfl

section Finite
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {U : Set (ℝ × ((I ⊕ J) → ℝ))} {F : ℝ → ((I ⊕ J) → ℝ) → ℝ}
variable (K : Analysis.C12JetsOn U F)

/-- Only actual X-wall Neumann conditions are needed; Y's auxiliary walls are
never reached by its actual path. Physical X endpoint walls remain intact. -/
lemma joinedPrefix_neumann
    (hnL : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, ∀ i, (X i).path t ω = lower i ω t →
      K.partial (.inl i) t (Sum.elim (fun a => (X a).path t ω) (fun j => (Y j).path t ω)) = 0)
    (hnU : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, ∀ i, (X i).path t ω = upper i ω t →
      K.partial (.inl i) t (Sum.elim (fun a => (X a).path t ω) (fun j => (Y j).path t ω)) = 0) :
    (∀ᵐ ω ∂P, ∀ t ≤ κ ω, ∀ k,
      (joinedPrefix B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY k).path t ω =
        Sum.elim lower (fun j => (Y j).selfLower) k ω t →
      K.partial k t (fun a => (joinedPrefix B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY a).path t ω) = 0) ∧
    (∀ᵐ ω ∂P, ∀ t ≤ κ ω, ∀ k,
      (joinedPrefix B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY k).path t ω =
        Sum.elim upper (fun j => (Y j).selfUpper) k ω t →
      K.partial k t (fun a => (joinedPrefix B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY a).path t ω) = 0) := by
  have hY : ∀ᵐ ω ∂P, ∀ j, ∀ t,
      (Y j).path t ω ≠ (Y j).selfLower ω t ∧ (Y j).path t ω ≠ (Y j).selfUpper ω t :=
    ae_all_iff.mpr fun j => (Y j).self_no_contact
  constructor
  · filter_upwards [hnL,hY] with ω hn hy t ht k hc
    rw [joinedPrefix_state B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY]
    cases k with
    | inl i => exact hn t ht i hc
    | inr j => exact ((hy j t).1 hc).elim
  · filter_upwards [hnU,hY] with ω hn hy t ht k hc
    rw [joinedPrefix_state B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY]
    cases k with
    | inl i => exact hn t ht i hc
    | inr j => exact ((hy j t).2 hc).elim

include hκX hκY in
/-- A genuine compact stopped-test mean for the joined constructed X and
actual unreflected Y prefixes. This applies to both equal and unequal finite
coordinate sets, on the same supplied basis with the original coefficients. -/
theorem joinedPrefix_local_closed_exit_mean
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => (B i t ω - B i s ω,B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (hU : IsOpen U) (C : Set (ℝ × ((I ⊕ J) → ℝ))) (hC : IsCompact C) (hCU : C ⊆ U)
    (htrace : ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ((s : ℝ),Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω)) ∈ C)
    (hnL : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, ∀ i, (X i).path t ω = lower i ω t →
      K.partial (.inl i) t (Sum.elim (fun a => (X a).path t ω) (fun j => (Y j).path t ω)) = 0)
    (hnU : ∀ᵐ ω ∂P, ∀ t ≤ κ ω, ∀ i, (X i).path t ω = upper i ω t →
      K.partial (.inl i) t (Sum.elim (fun a => (X a).path t ω) (fun j => (Y j).path t ω)) = 0)
    (hgen : ∀ᵐ ω ∂P, ∀ t ≤ κ ω,
      c12OnPrefixGenerator K
        (fun k => b k (Sum.elim (fun i => (X i).path t ω) (fun j => (Y j).path t ω) k))
        (fun k => σ k (Sum.elim (fun i => (X i).path t ω) (fun j => (Y j).path t ω) k)) t
        (Sum.elim (fun i => (X i).path t ω) (fun j => (Y j).path t ω)) = 0)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω)) (T t : ℝ≥0) (ht : t ≤ T)
    (hcut : ∀ᵐ ω ∂P, min t (boundedClosedExitTime q T ω) ≤ κ ω)
    (N : (I ⊕ J) → ℝ≥0)
    (hnoise : ∀ k, ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      ‖σ k (Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω) k)‖ ≤ (N k : ℝ)) :
    Integrable (fun ω => F (min t (boundedClosedExitTime q T ω))
      (Sum.elim (fun i => (X i).path (min t (boundedClosedExitTime q T ω)) ω)
        (fun j => (Y j).path (min t (boundedClosedExitTime q T ω)) ω)) -
      F 0 (Sum.elim (fun i => (X i).path 0 ω) (fun j => (Y j).path 0 ω))) P ∧
    (∫ ω, F (min t (boundedClosedExitTime q T ω))
      (Sum.elim (fun i => (X i).path (min t (boundedClosedExitTime q T ω)) ω)
        (fun j => (Y j).path (min t (boundedClosedExitTime q T ω)) ω)) -
      F 0 (Sum.elim (fun i => (X i).path 0 ω) (fun j => (Y j).path 0 ω)) ∂P) = 0 := by
  let S := joinedPrefix B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY
  have he (s : ℝ≥0) (ω : Ω) : (fun k => (S k).path s ω) =
      Sum.elim (fun i => (X i).path s ω) (fun j => (Y j).path s ω) :=
    joinedPrefix_state B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY s ω
  obtain ⟨hnL',hnU'⟩ := joinedPrefix_neumann B hB ℱ hBa hind σ b lower upper cutX cutY X Y κ hκX hκY K hnL hnU
  have htrace' : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ((s : ℝ),fun i => (S i).path s ω) ∈ C := by
    simpa only [he] using htrace
  have hgen' : ∀ᵐ ω ∂P, ∀ s ≤ κ ω,
      c12OnPrefixGenerator K (fun i => b i ((S i).path s ω))
        (fun i => σ i ((S i).path s ω)) s (fun i => (S i).path s ω) = 0 := by
    filter_upwards [hgen] with ω h s hs
    simpa only [← he] using h s hs
  have hnoise' : ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ‖σ i ((S i).path s ω)‖ ≤ (N i : ℝ) := by
    intro i
    filter_upwards [hnoise i] with ω h s hs
    simpa only [← he] using h s hs
  have hm := reflectedPrefix_c12_local_closed_exit_mean B hB ℱ hBa hind hcross hjoint
    S K hU C hC hCU htrace' hnL' hnU' hgen' q hqa hqc T t ht hcut N hnoise'
  simpa only [he] using hm

end Finite
end Joined

section ConstructedCompact
variable {I J Ω : Type*} [Fintype I] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  (B : I ⊕ J → ℝ≥0 → Ω → ℝ) (hB : ∀ k, IsBrownianReal (B k) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ k, StronglyAdapted ℱ (B k))
  (hind : ∀ k s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B k t ω - B k s ω) inferInstance) (ℱ s) P)
  (σX bX σY bY : ℝ → ℝ) {a c : ℝ} {T : ℝ≥0}
  {lower upper : I → Ω → C(ℝ≥0, ℝ)} {ξ : I → Ω → ℝ}

/-- Direct assembly from the actual compact coordinate constructor. This
includes the equal orientation without changing any constructed X equation. -/
def CompactCoordinatePrefixFamily.joinUnreflected
    (S : CompactCoordinatePrefixFamily P (fun i => B (.inl i)) (fun i => hB (.inl i))
      ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) σX bX a c T lower upper ξ)
    (cutY : J → Ω → ℝ≥0)
    (Y : ∀ j, UnreflectedPrefixEquation P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
      σY bY (cutY j))
    (κ : Ω → ℝ≥0) (hκT : ∀ᵐ ω ∂P, κ ω ≤ T) (hκY : ∀ j, ∀ᵐ ω ∂P, κ ω ≤ cutY j ω) :
    ∀ k : I ⊕ J, ReflectedPrefixEquation P (B k) (hB k) ℱ (hBa k) (hind k)
      (Sum.elim (fun _ : I => σX) (fun _ : J => σY) k)
      (Sum.elim (fun _ : I => bX) (fun _ : J => bY) k)
      (Sum.elim lower (fun j => (Y j).selfLower) k)
      (Sum.elim upper (fun j => (Y j).selfUpper) k) κ :=
  joinedPrefix B hB ℱ hBa hind (Sum.elim (fun _ : I => σX) (fun _ : J => σY))
    (Sum.elim (fun _ : I => bX) (fun _ : J => bY)) lower upper (fun _ _ => T) cutY
    S.equation Y κ (fun _ => hκT) hκY

end ConstructedCompact

section ConstructedUnequal
variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (d : CompactUnequalInput n Ω)
  (B : (Fin (n+1) ⊕ Fin n) → ℝ≥0 → Ω → ℝ) (hB : ∀ k, IsBrownianReal (B k) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ k, StronglyAdapted ℱ (B k))
  (hind : ∀ k s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B k t ω - B k s ω) inferInstance) (ℱ s) P)
  (σX bX σY bY : ℝ → ℝ)

/-- Direct assembly from the actual unequal-level compact X constructor and
actual scalar Y equations on the same combined Brownian basis. -/
def CompactUnequalPrefixResult.joinUnreflected
    (S : CompactUnequalPrefixResult P d (fun i => B (.inl i)) (fun i => hB (.inl i))
      ℱ (fun i => hBa (.inl i)) (fun i => hind (.inl i)) σX bX)
    (cutY : Fin n → Ω → ℝ≥0)
    (Y : ∀ j, UnreflectedPrefixEquation P (B (.inr j)) (hB (.inr j)) ℱ (hBa (.inr j)) (hind (.inr j))
      σY bY (cutY j))
    (κ : Ω → ℝ≥0) (hκT : ∀ᵐ ω ∂P, κ ω ≤ d.horizon) (hκY : ∀ j, ∀ᵐ ω ∂P, κ ω ≤ cutY j ω) :
    ∀ k : Fin (n+1) ⊕ Fin n, ReflectedPrefixEquation P (B k) (hB k) ℱ (hBa k) (hind k)
      (Sum.elim (fun _ : Fin (n+1) => σX) (fun _ : Fin n => σY) k)
      (Sum.elim (fun _ : Fin (n+1) => bX) (fun _ : Fin n => bY) k)
      (Sum.elim d.lower (fun j => (Y j).selfLower) k)
      (Sum.elim d.upper (fun j => (Y j).selfUpper) k) κ :=
  joinedPrefix B hB ℱ hBa hind (Sum.elim (fun _ : Fin (n+1) => σX) (fun _ : Fin n => σY))
    (Sum.elim (fun _ : Fin (n+1) => bX) (fun _ : Fin n => bY)) d.lower d.upper
    (fun _ _ => d.horizon) cutY S.equation Y κ (fun _ => hκT) hκY

end ConstructedUnequal
section ActualWallMatch
variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Supplied continuous wall representatives need agree with the actual scalar
Y paths only on the common prefix. This transports the actual unequal walls,
including the two physical endpoints. -/
lemma CompactUnequalInput.walls_eq_actual_prefix (d : CompactUnequalInput n Ω)
    (Y : Fin n → ℝ≥0 → Ω → ℝ) (κ : Ω → ℝ≥0)
    (hmatch : ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ κ ω, d.Y j ω t = Y j t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ ω, ∀ i : Fin (n+1),
      d.lower i ω t = (Fin.cons d.a (fun j => Y j t ω) : Fin (n+1) → ℝ) i ∧
      d.upper i ω t = (Fin.snoc (fun j => Y j t ω) d.c : Fin (n+1) → ℝ) i := by
  have h := ae_all_iff.mpr hmatch
  filter_upwards [h] with ω h t ht i
  constructor
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [CompactUnequalInput.lower]
    · simpa only [CompactUnequalInput.lower,Fin.cons_succ] using h j t ht
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [CompactUnequalInput.upper]
    · simpa only [CompactUnequalInput.upper,Fin.snoc_castSucc] using h j t ht

/-- Equal-size walls retain their actual Y contacts and right physical wall
under a genuine prefix identification with the supplied Y representatives. -/
lemma CompactEqualInput.walls_eq_actual_prefix (d : CompactEqualInput n Ω)
    (Y : Fin (n+1) → ℝ≥0 → Ω → ℝ) (κ : Ω → ℝ≥0)
    (hmatch : ∀ j, ∀ᵐ ω ∂P, ∀ t ≤ κ ω, d.Y j ω t = Y j t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ κ ω, ∀ i : Fin (n+1),
      d.Y i ω t = Y i t ω ∧
      d.upper i ω t = (Fin.snoc (fun j : Fin n => Y j.succ t ω) d.c : Fin (n+1) → ℝ) i := by
  have h := ae_all_iff.mpr hmatch
  filter_upwards [h] with ω h t ht i
  refine ⟨h i t ht,?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [CompactEqualInput.upper]
  · simpa only [CompactEqualInput.upper,Fin.snoc_castSucc] using h j.succ t ht

end ActualWallMatch

end InterlacingDiffusions.Stochastic
