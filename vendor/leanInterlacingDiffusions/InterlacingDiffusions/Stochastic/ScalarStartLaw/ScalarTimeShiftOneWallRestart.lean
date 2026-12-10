module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftFixedWallRestart
public import InterlacingDiffusions.Analysis.DiffusionDriftExtension

/-! Restart of the actual compact one-wall process at the source clock,
with killing at the first hit of the opposite artificial endpoint. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Analysis

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : ℝ} {isLower : Bool}

private theorem scalarOneWallPathMeasurable
    {T : ℝ≥0} {hσc : Continuous σ}
    {ξ : Ω → ℝ} (W : FixedWallPicardPrefix P B hB ℱ hBa hind σ b hσc l u T ξ)
    (t : ℝ≥0) : Measurable (W.solution.path t) :=
  ((W.solution.adapted t).mono (ℱ.le t)).measurable

/-- The actual one-wall killed transition is jointly measurable in the
starting point and elapsed time. -/
theorem measurable_compactScalarOneWallKernel
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hlu : l < u) (Lσ Lb : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u (fun _ => x.1))
    : Measurable (fun p : Icc l u × ℝ≥0 => compactScalarOneWallKernel F p.1 p.2) := by
  let σe := retractCoefficient σ l u hlu.le
  let be := retractCoefficient b l u hlu.le
  obtain ⟨Cσ,hσe,hσeq,hσb⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Lσ hσ
  obtain ⟨Cb,hbe,hbeq,hbb⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le Lb hb
  let Z (T : ℝ≥0) (y : Icc l u) : FixedWallPicardPrefix P B hB ℱ hBa hind σe be hσe.continuous l u T
      (fun _ => y.1) :=
    (exists_fixedWallPicardPrefix (hB := hB) (hBa := hBa) (hind := hind)
      (fun N _ hN => hNull N hN) σe be Lσ Lb Cσ Cb hσe hbe hσb hbb l u hlu T
      (fun _ => y.1) stronglyMeasurable_const (fun _ => y.property)).some
  let Zc (T : ℝ≥0) (y : Icc l u) (v : ℝ≥0) := (Z T y).solution.path (min v T)
  have hZc (T : ℝ≥0) (y : Icc l u) (v : ℝ≥0) : Measurable (Zc T y v) :=
    scalarOneWallPathMeasurable (Z T y) (min v T)
  have hcZ (T : ℝ≥0) (y : Icc l u) (ω : Ω) : Continuous (fun v => Zc T y v ω) :=
    ((Z T y).continuous_path ω).comp (continuous_id.min continuous_const)
  let gl := oneWallGuardLower isLower l
  let gu := oneWallGuardUpper isLower u
  let K (T : ℝ≥0) (p : Icc l u × ℝ≥0) :=
    Measure.map (Zc T p.1 p.2)
      (P.restrict {ω | p.2 < scalarInteriorExit (Zc T p.1) gl gu T ω})
  have hK (T : ℝ≥0) : Measurable (K T) := measurable_compact_killed_law_of_pathLaw
    (Zc T) (hZc T) (fun y => ae_of_all _ (hcZ T y))
    (measurable_fixedWallPicardPrefix_pathLaw hlu.le hσe.lipschitzOnWith hbe.lipschitzOnWith
      (fun z _ => hσb z) (Z T)) gl gu T
  have hRep (p : Icc l u × ℝ≥0) (T : ℝ≥0) (hp : p.2 < T) :
      compactScalarOneWallKernel F p.1 p.2 = K T p :=
    compactScalarOneWallKernel_eq_guarded_capped F (Z T) hlu.le Lσ Lb hσ hb hσeq hbeq p.1 p.2 hp
  intro D hD
  have hPre :
      (fun p : Icc l u × ℝ≥0 => compactScalarOneWallKernel F p.1 p.2) ⁻¹' D =
        ⋃ n : ℕ, {p | p.2 < (n : ℝ≥0)} ∩ (K (n : ℝ≥0) ⁻¹' D) := by
    ext p
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    constructor
    · intro hp
      obtain ⟨n,hn⟩ := exists_nat_gt p.2
      exact ⟨n,hn,hRep p n hn ▸ hp⟩
    · rintro ⟨n,hn,hp⟩
      exact (hRep p n hn).symm ▸ hp
  rw [hPre]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_lt measurable_snd measurable_const).inter (hK n hD)

/-- The actual killed transition at any fixed elapsed time is a measurable
function of the compact initial location. -/
theorem measurable_compactScalarOneWallKernel_at_time
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hlu : l < u) (Lσ Lb : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u (fun _ => x.1))
    (t : ℝ≥0) :
    Measurable (fun x => compactScalarOneWallKernel F x t) :=
  (measurable_compactScalarOneWallKernel hNull hlu Lσ Lb hσ hb F).comp
    (measurable_id.prodMk measurable_const)

/-- Strong Markov identity up to the original artificial lifetime, measured
on every event of the stopped filtration, for a bounded stopping clock. -/
theorem compactScalarOneWall_stoppedFuture_eq_bind_of_le
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hlu : l < u) (Lσ Lb : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u (fun _ => x.1))
    (x : Icc l u) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (M : ℝ≥0) (hM : ∀ᵐ ω ∂P, r ω ≤ M) (t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    Measure.map (fun ω => (F x).path ω (r ω+t))
        (P.restrict (A ∩ {ω | ((r ω+t : ℝ≥0) : WithTop ℝ≥0) <
          compactScalarOneWallLifetime isLower l u (fun s ω => (F x).path ω s) ω})) =
      (Measure.map (fun ω => projIcc l u hlu.le ((F x).path ω (r ω)))
        (P.restrict (A ∩ {ω | (r ω : WithTop ℝ≥0) <
          compactScalarOneWallLifetime isLower l u (fun s ω => (F x).path ω s) ω}))).bind
        (fun y => compactScalarOneWallKernel F y t) := by
  let T := t+1
  let U := M+T
  have ht : t < T := lt_add_of_pos_right t zero_lt_one
  let σe := retractCoefficient σ l u hlu.le
  let be := retractCoefficient b l u hlu.le
  obtain ⟨Cσ,hσe,hσeq,hσb⟩ := bounded_lipschitz_drift_extension_Icc σ l u hlu.le Lσ hσ
  obtain ⟨Cb,hbe,hbeq,hbb⟩ := bounded_lipschitz_drift_extension_Icc b l u hlu.le Lb hb
  let Z (y : Icc l u) : FixedWallPicardPrefix P B hB ℱ hBa hind σe be hσe.continuous l u T
      (fun _ => y.1) :=
    (exists_fixedWallPicardPrefix (hB := hB) (hBa := hBa) (hind := hind)
      (fun N _ hN => hNull N hN) σe be Lσ Lb Cσ Cb hσe hbe hσb hbb l u hlu T
      (fun _ => y.1) stronglyMeasurable_const (fun _ => y.property)).some
  let W : FixedWallPicardPrefix P B hB ℱ hBa hind σe be hσe.continuous l u U (fun _ => x.1) :=
    (exists_fixedWallPicardPrefix (hB := hB) (hBa := hBa) (hind := hind)
      (fun N _ hN => hNull N hN) σe be Lσ Lb Cσ Cb hσe hbe hσb hbb l u hlu U
      (fun _ => x.1) stronglyMeasurable_const (fun _ => x.property)).some
  let X := W.solution.path
  let V := fun s ω => (F x).path ω s
  let τ := compactScalarOneWallLifetime isLower l u V
  have hτ : IsStoppingTime ℱ τ := compactScalarOneWallLifetime_isStoppingTime (F x).adapted
    (fun ω => ((F x).path ω).continuous) isLower l u
  let D := A ∩ {ω | (r ω : WithTop ℝ≥0) < τ ω}
  let E := A ∩ {ω | ((r ω+t : ℝ≥0) : WithTop ℝ≥0) < τ ω}
  have hD : MeasurableSet[hr.measurableSpace] D := hA.inter (by
    simpa only [compl_ofPred,not_le] using (hτ.measurableSet_stopping_time_le hr).compl)
  have hDm : MeasurableSet D := hr.measurableSpace_le D hD
  have hrm := stopping_time_nnreal_measurable hr
  have hEm : MeasurableSet E := (hr.measurableSpace_le A hA).inter
    (measurableSet_lt (WithTop.measurable_coe.comp (hrm.add measurable_const))
      (hτ.measurable.mono hτ.measurableSpace_le le_rfl))
  have hH : ∀ᵐ ω ∂P, r ω+T ≤ U := hM.mono fun _ h => add_le_add_left h T
  have hLaw := fixedWallPrefix_stoppedFuture_pathLaw_eq_bind hNull Lσ Lb Cσ Cb hσe hbe hσb hbb hlu
    W.solution Z hr hH hD
  let Y (s : ℝ≥0) (ω : Ω) := X (r ω + min s T) ω
  let Zc (y : Icc l u) (s : ℝ≥0) := (Z y).solution.path (min s T)
  let η (ω : Ω) := projIcc l u hlu.le (X (r ω) ω)
  have hYm (s : ℝ≥0) : Measurable (Y s) := measurable_scalar_observation X
    (scalarOneWallPathMeasurable W) W.continuous_path _ (hrm.add measurable_const)
  have hYc (ω : Ω) : Continuous (fun s => Y s ω) :=
    (W.continuous_path ω).comp (continuous_const.add (continuous_id.min continuous_const))
  have hZc (y : Icc l u) (ω : Ω) : Continuous (fun s => Zc y s ω) :=
    ((Z y).continuous_path ω).comp (continuous_id.min continuous_const)
  have hK := measurable_fixedWallPicardPrefix_pathLaw hlu.le hσe.lipschitzOnWith
    hbe.lipschitzOnWith (fun z _ => hσb z) Z
  let gl := oneWallGuardLower isLower l
  let gu := oneWallGuardUpper isLower u
  have hKilled := map_compact_survivors_eq_bind_of_pathLaw Zc
    (fun y s => scalarOneWallPathMeasurable (Z y) (min s T)) hZc hK
    Y hYm hYc η hLaw id continuous_id gl gu T t
  simp only [Function.id_comp] at hKilled
  have hAnchor (y : Icc l u) := compactScalarOneWallKernel_eq_guarded_capped F Z hlu.le
    Lσ Lb hσ hb hσeq hbeq y t ht
  let G := D ∩ {ω | t < scalarInteriorExit Y gl gu T ω}
  have hKilled' : Measure.map (Y t) (P.restrict G) =
      (Measure.map η (P.restrict D)).bind (fun y => compactScalarOneWallKernel F y t) := by
    simp_rw [hAnchor]
    exact hKilled
  have hCompare := compactScalarOneWall_agrees_fixedWallPicardPrefix (F x) W
    (fun _ => x.property) hlu.le Lσ Lb hσ hb hσeq hbeq
  have hEvent : E =ᵐ[P] G := by
    filter_upwards [hH,hCompare] with ω hU hcmp
    have htU : r ω+t < U := (add_lt_add_right ht _).trans_le hU
    have hrU : r ω < U := le_self_add.trans_lt htU
    have hCheck := halfLineExitClock_survival_stoppingShift_iff (!isLower)
      (if isLower then u else l) X U T t r ω (W.continuous_path ω) hU ht
    change r ω+t < compactScalarOneWallExit isLower l u X U ω ↔
      r ω < compactScalarOneWallExit isLower l u X U ω ∧
      t < compactScalarOneWallExit isLower l u Y T ω at hCheck
    rw [← (show compactScalarOneWallExit isLower l u V U ω =
      compactScalarOneWallExit isLower l u X U ω from hcmp.1),
      compactScalarOneWallExit_lt_iff_lifetime isLower l u V U _ ω htU,
      compactScalarOneWallExit_lt_iff_lifetime isLower l u V U _ ω hrU,
      compactScalarOneWallExit_eq_guarded isLower l u Y T ω (hYc ω)
        (fun s _ => W.path_mem ω (r ω+min s T))] at hCheck
    change (ω ∈ A ∧ ((r ω+t : ℝ≥0) : WithTop ℝ≥0) < τ ω) =
      ((ω ∈ A ∧ (r ω : WithTop ℝ≥0) < τ ω) ∧ t < scalarInteriorExit Y gl gu T ω)
    exact propext ((and_congr_right fun _ => hCheck).trans and_assoc.symm)
  have hObs : (fun ω => V (r ω+t) ω) =ᵐ[P.restrict E] Y t := (ae_restrict_iff' hEm).mpr (by
    filter_upwards [hH,hCompare] with ω hU hcmp hω
    have htU : r ω+t < U := (add_lt_add_right ht _).trans_le hU
    have hs := (compactScalarOneWallExit_lt_iff_lifetime isLower l u V U _ ω htU).mpr hω.2
    simpa only [Y,X,min_eq_left ht.le] using hcmp.2 _ hs.le)
  have hInitial : (fun ω => projIcc l u hlu.le (V (r ω) ω)) =ᵐ[P.restrict D] η :=
    (ae_restrict_iff' hDm).mpr (by
      filter_upwards [hH,hCompare] with ω hU hcmp hω
      have hrU : r ω < U := (lt_add_of_pos_right _ ((zero_le : 0 ≤ t).trans_lt ht)).trans_le hU
      have hs := (compactScalarOneWallExit_lt_iff_lifetime isLower l u V U _ ω hrU).mpr hω.2
      exact congrArg (projIcc l u hlu.le) (hcmp.2 _ hs.le))
  change Measure.map (fun ω => V (r ω+t) ω) (P.restrict E) =
    (Measure.map (fun ω => projIcc l u hlu.le (V (r ω) ω)) (P.restrict D)).bind
      (fun y => compactScalarOneWallKernel F y t)
  rw [Measure.map_congr hObs,Measure.restrict_congr_set hEvent,Measure.map_congr hInitial]
  exact hKilled'

/-- Strong Markov identity of the actual killed one-wall solution at any
finite stopping time, on every event of the stopped filtration. The source
lifetime may be infinite, and the restart clock needs no deterministic bound. -/
theorem compactScalarOneWall_stoppedFuture_eq_bind
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (hlu : l < u) (Lσ Lb : ℝ≥0)
    (hσ : LipschitzOnWith Lσ σ (Icc l u)) (hb : LipschitzOnWith Lb b (Icc l u))
    (F : ∀ x : Icc l u, CompactScalarOneWallSolution P B hB ℱ hBa hind σ b isLower l u (fun _ => x.1))
    (x : Icc l u) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    Measure.map (fun ω => (F x).path ω (r ω+t))
        (P.restrict (A ∩ {ω | ((r ω+t : ℝ≥0) : WithTop ℝ≥0) <
          compactScalarOneWallLifetime isLower l u (fun s ω => (F x).path ω s) ω})) =
      (Measure.map (fun ω => projIcc l u hlu.le ((F x).path ω (r ω)))
        (P.restrict (A ∩ {ω | (r ω : WithTop ℝ≥0) <
          compactScalarOneWallLifetime isLower l u (fun s ω => (F x).path ω s) ω}))).bind
        (fun y => compactScalarOneWallKernel F y t) := by
  let X := fun s ω => (F x).path ω s
  let τ := compactScalarOneWallLifetime isLower l u X
  let K (y : Icc l u) := compactScalarOneWallKernel F y t
  let ξ (ω : Ω) := projIcc l u hlu.le (X (r ω) ω)
  let Y (ω : Ω) := X (r ω+t) ω
  let G : Set Ω := {ω | (r ω : WithTop ℝ≥0) < τ ω}
  let H : Set Ω := {ω | ((r ω+t : ℝ≥0) : WithTop ℝ≥0) < τ ω}
  let E (n : ℕ) := A ∩ {ω | r ω ≤ (n : ℝ≥0)}
  let rN (n : ℕ) (ω : Ω) := min (r ω) (n : ℝ≥0)
  have hrN (n : ℕ) : IsStoppingTime ℱ (fun ω => (rN n ω : WithTop ℝ≥0)) := by
    simpa only [rN,WithTop.coe_min] using hr.min_const (n : ℝ≥0)
  have hE (n : ℕ) : MeasurableSet[(hrN n).measurableSpace] (E n) := by
    simpa only [E,rN,WithTop.coe_min,WithTop.coe_le_coe] using
      (hr.measurableSet_inter_le_const_iff A (n : ℝ≥0)).mp
        (hA.inter (hr.measurableSet_le' (n : ℝ≥0)))
  have hrm := stopping_time_nnreal_measurable hr
  have hτ := compactScalarOneWallLifetime_isStoppingTime (F x).adapted
    (fun ω => ((F x).path ω).continuous) isLower l u
  have hτm : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hGm : MeasurableSet G := measurableSet_lt (WithTop.measurable_coe.comp hrm) hτm
  have hHm : MeasurableSet H := measurableSet_lt
    (WithTop.measurable_coe.comp (hrm.add measurable_const)) hτm
  have hX (s : ℝ≥0) : Measurable (X s) :=
    (((F x).adapted s).mono (ℱ.le s)).measurable
  have hXc (ω : Ω) : Continuous (fun s => X s ω) := ((F x).path ω).continuous
  have hYm : Measurable Y := measurable_scalar_observation X hX hXc _ (hrm.add measurable_const)
  have hξm : Measurable ξ := continuous_projIcc.measurable.comp
    (measurable_scalar_observation X hX hXc r hrm)
  have hKm : Measurable K := measurable_compactScalarOneWallKernel_at_time hNull hlu Lσ Lb hσ hb F t
  have hPiece (n : ℕ) : Measure.map Y (P.restrict (E n ∩ H)) =
      (Measure.map ξ (P.restrict (E n ∩ G))).bind K := by
    have hLaw := compactScalarOneWall_stoppedFuture_eq_bind_of_le hNull hlu Lσ Lb hσ hb F
      x (hrN n) (n : ℝ≥0) (Eventually.of_forall fun ω => min_le_right (r ω) (n : ℝ≥0)) t (hE n)
    have hrEq {ω : Ω} (hω : ω ∈ E n) : rN n ω = r ω := min_eq_left hω.2
    let GN : Set Ω := {ω | (rN n ω : WithTop ℝ≥0) < τ ω}
    let HN : Set Ω := {ω | ((rN n ω+t : ℝ≥0) : WithTop ℝ≥0) < τ ω}
    have hEg : E n ∩ GN = E n ∩ G := by
      ext ω
      change (ω ∈ E n ∧ (rN n ω : WithTop ℝ≥0) < τ ω) ↔
        (ω ∈ E n ∧ (r ω : WithTop ℝ≥0) < τ ω)
      exact and_congr_right fun hω => by rw [hrEq hω]
    have hEh : E n ∩ HN = E n ∩ H := by
      ext ω
      change (ω ∈ E n ∧ ((rN n ω+t : ℝ≥0) : WithTop ℝ≥0) < τ ω) ↔
        (ω ∈ E n ∧ ((r ω+t : ℝ≥0) : WithTop ℝ≥0) < τ ω)
      exact and_congr_right fun hω => by rw [hrEq hω]
    change Measure.map (fun ω => X (rN n ω+t) ω) (P.restrict (E n ∩ HN)) =
      (Measure.map (fun ω => projIcc l u hlu.le (X (rN n ω) ω)) (P.restrict (E n ∩ GN))).bind K at hLaw
    rw [hEg,hEh] at hLaw
    have hStart : (fun ω => projIcc l u hlu.le (X (rN n ω) ω)) =ᵐ[P.restrict (E n ∩ G)] ξ :=
      (ae_restrict_mem (((hrN n).measurableSpace_le (E n) (hE n)).inter hGm)).mono
        fun ω hω => by dsimp only [ξ]; rw [hrEq hω.1]
    have hPath : (fun ω => X (rN n ω+t) ω) =ᵐ[P.restrict (E n ∩ H)] Y :=
      (ae_restrict_mem (((hrN n).measurableSpace_le (E n) (hE n)).inter hHm)).mono
        fun ω hω => by dsimp only [Y]; rw [hrEq hω.1]
    simpa only [Measure.map_congr hStart,Measure.map_congr hPath] using hLaw
  have hUnion (J : Set Ω) : (⋃ n, E n ∩ J) = A ∩ J := by
    ext ω
    simp only [mem_iUnion,mem_inter_iff,E,mem_ofPred_eq]
    constructor
    · rintro ⟨_,⟨hA,_⟩,hJ⟩
      exact ⟨hA,hJ⟩
    · rintro ⟨hA,hJ⟩
      obtain ⟨n,hn⟩ := exists_nat_ge (r ω)
      exact ⟨n,⟨hA,hn⟩,hJ⟩
  have hDirected (J : Set Ω) : Directed (· ⊆ ·) (fun n => E n ∩ J) := by
    apply Monotone.directed_le
    intro m n hmn ω hω
    exact ⟨⟨hω.1.1,hω.1.2.trans (by exact_mod_cast hmn)⟩,hω.2⟩
  change Measure.map Y (P.restrict (A ∩ H)) = (Measure.map ξ (P.restrict (A ∩ G))).bind K
  ext V hV
  have hKVm : Measurable (fun y => K y V) := (Measure.measurable_coe hV).comp hKm
  have hEval (D : Set Ω) : ((Measure.map ξ (P.restrict D)).bind K) V =
      ∫⁻ ω in D, K (ξ ω) V ∂P := by
    rw [Measure.bind_apply hV hKm.aemeasurable,lintegral_map hKVm hξm]
  have hPieceEval (n : ℕ) : P.restrict (E n ∩ H) (Y ⁻¹' V) =
      ∫⁻ ω in E n ∩ G, K (ξ ω) V ∂P := by
    rw [← hEval,← hPiece n,Measure.map_apply hYm hV]
  rw [Measure.map_apply hYm hV,hEval,← hUnion H,← hUnion G,
    Measure.restrict_iUnion_apply_eq_iSup (hDirected H) (hYm hV),
    setLIntegral_iUnion_of_directed _ (hDirected G)]
  exact congrArg (fun f : ℕ → ℝ≥0∞ => ⨆ n, f n) (funext hPieceEval)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
