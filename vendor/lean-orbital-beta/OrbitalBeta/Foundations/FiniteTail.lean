module

public import OrbitalBeta.Foundations.CoherentExtension



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace OrbitalBeta.Foundations
open Draft

/-- Equality of all rows at or above the indicated array index. -/
def PrefixAgreeFrom (cut N : ℕ) (p q : OrbitalPrefix N) : Prop :=
  ∀ i : Fin N, cut ≤ i.val → prefixRows N p i = prefixRows N q i

/-- An event depends only on rows at or above `cut`; ordinary measurability
is a separate hypothesis, so no nonmeasurable event is silently integrated. -/
def PrefixTailEvent (cut N : ℕ) (E : Set (OrbitalPrefix N)) : Prop :=
  ∀ p q, PrefixAgreeFrom cut N p q → (p ∈ E ↔ q ∈ E)

theorem prefixAgreeFrom_append (cut N : ℕ) (p q : OrbitalPrefix N)
    (h : PrefixAgreeFrom cut N p q) (b : Row (N+1)) :
    PrefixAgreeFrom cut (N+1) (p,b) (q,b) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro _; simp only [prefixRows, Fin.lastCases_last]
  · intro hj
    simpa only [prefixRows, Fin.lastCases_castSucc] using h j hj

theorem prefixTailEvent_section (cut N : ℕ) (E : Set (OrbitalPrefix (N+1)))
    (hE : PrefixTailEvent cut (N+1) E) (b : Row (N+1)) :
    PrefixTailEvent cut N ((fun p => (p,b)) ⁻¹' E) := by
  intro p q hpq
  exact hE (p,b) (q,b) (prefixAgreeFrom_append cut N p q hpq b)

theorem prefixAgreeFrom_last (N : ℕ) (p q : OrbitalPrefix (N+1))
    (htop : p.2 = q.2) : PrefixAgreeFrom N (N+1) p q := by
  intro i hi
  have heq : i = Fin.last N := Fin.ext (by simp only [Fin.val_last]; omega)
  subst i
  simpa only [prefixRows, Fin.lastCases_last] using htop

def zeroPrefix (N : ℕ) : OrbitalPrefix N :=
  rowsPrefix N (fun i => constantRow (i.val+1) 0)

theorem prefixTailEvent_last (N : ℕ) (E : Set (OrbitalPrefix (N+1)))
    (hm : MeasurableSet E) (hE : PrefixTailEvent N (N+1) E) :
    ∃ A : Set (Row (N+1)), MeasurableSet A ∧ E = Prod.snd ⁻¹' A := by
  refine ⟨(fun b => (zeroPrefix N,b)) ⁻¹' E,
    hm.preimage (measurable_const.prodMk measurable_id), ?_⟩
  ext p
  exact hE p (zeroPrefix N,p.2) (prefixAgreeFrom_last N p _ rfl)

/-- Evaluation of an indexed row in a finite prefix is measurable. -/
theorem measurable_prefixRow (N : ℕ) (i : Fin N) :
    Measurable (fun p : OrbitalPrefix N => prefixRows N p i) :=
  (measurable_pi_apply i).comp (measurable_prefixRows N)

theorem prefixRows_castSucc (N : ℕ) (p : OrbitalPrefix (N+1)) (i : Fin N) :
    prefixRows (N+1) p i.castSucc = prefixRows N p.1 i := by
  simp only [prefixRows, Fin.lastCases_castSucc]

theorem orbitalBetaPrefixMeasure_dirac (θ : Theta) (n : ℕ) (b : Row (n+1)) :
    orbitalBetaPrefixMeasure θ n (Measure.dirac b) = orbitalBetaPrefix θ n b := by
  unfold orbitalBetaPrefixMeasure finiteOrbitalMeasure
  exact Measure.dirac_bind (Kernel.measurable _) b

/-- The full finite upper-tail backward identity, at every row below the top.
The event can depend jointly on all rows above the chosen row. -/
theorem orbitalBetaPrefix_backward (θ : Theta) :
    ∀ (n : ℕ) (j : Fin n) (b : Row (n+1)) (E : Set (OrbitalPrefix (n+1))),
      MeasurableSet E → PrefixTailEvent (j.val+1) (n+1) E →
      ∀ (B : Set (Row (j.val+1))), MeasurableSet B →
      orbitalBetaPrefix θ n b (E ∩ {p | prefixRows (n+1) p j.castSucc ∈ B}) =
        ∫⁻ p in E, dixonAnderson θ j.val (prefixRows (n+1) p j.succ) B
          ∂orbitalBetaPrefix θ n b := by
  classical
  intro n
  induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ n ih =>
      intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro b E hE htail B hB
        obtain ⟨A, hA, rfl⟩ := prefixTailEvent_last (n+1) E hE htail
        have h := orbitalBetaPrefixMeasure_backward θ n (Measure.dirac b) A B hA hB
        rw [orbitalBetaPrefixMeasure_dirac] at h
        simp only [prefixRows, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.succ_last,
          Fin.val_last]
        change orbitalBetaPrefix θ (n+1) b {p | p.2 ∈ A ∧ p.1.2 ∈ B} =
          ∫⁻ p in {p | p.2 ∈ A}, dixonAnderson θ n p.2 B ∂orbitalBetaPrefix θ (n+1) b
        exact h
      · intro b E hE htail B hB
        have hEB : MeasurableSet (E ∩
            {p : OrbitalPrefix (n+2) | prefixRows (n+2) p j.castSucc.castSucc ∈ B}) :=
          hE.inter ((measurable_prefixRow _ _) hB)
        have hf : Measurable (fun p : OrbitalPrefix (n+2) =>
            dixonAnderson θ j.val (prefixRows (n+2) p j.castSucc.succ) B) :=
          (Kernel.measurable_coe _ hB).comp (measurable_prefixRow _ _)
        rw [← lintegral_indicator_one hEB, ← lintegral_indicator hE]
        change (∫⁻ p, (E ∩ {p | prefixRows (n+2) p j.castSucc.castSucc ∈ B}).indicator 1 p
            ∂orbitalBetaPrefix θ (n+1) b) =
          ∫⁻ p, E.indicator (fun p => dixonAnderson θ j.val
            (prefixRows (n+2) p j.castSucc.succ) B) p ∂orbitalBetaPrefix θ (n+1) b
        rw [lintegral_orbitalBetaPrefix_succ θ n b _ (measurable_one.indicator hEB),
          lintegral_orbitalBetaPrefix_succ θ n b _ (hf.indicator hE)]
        apply lintegral_congr
        intro a
        let F : Set (OrbitalPrefix (n+1)) := (fun p => (p,b)) ⁻¹' E
        have hF : MeasurableSet F := hE.preimage (measurable_id.prodMk measurable_const)
        have hFB : MeasurableSet (F ∩ {p | prefixRows (n+1) p j.castSucc ∈ B}) :=
          hF.inter ((measurable_prefixRow _ _) hB)
        have h := ih j a F hF (prefixTailEvent_section _ _ E htail b) B hB
        rw [← lintegral_indicator_one hFB, ← lintegral_indicator hF] at h
        convert h using 1 <;> apply lintegral_congr <;> intro p
        · rw [Set.indicator_apply, Set.indicator_apply]
          change (if (p,b) ∈ E ∧ prefixRows (n+2) (p,b) j.castSucc.castSucc ∈ B
              then (1 : ℝ≥0∞) else 0) =
            if (p,b) ∈ E ∧ prefixRows (n+1) p j.castSucc ∈ B then 1 else 0
          rw [prefixRows_castSucc]
        · rw [Set.indicator_apply, Set.indicator_apply]
          change (if (p,b) ∈ E then dixonAnderson θ j.val
              (prefixRows (n+2) (p,b) j.succ.castSucc) B else 0) =
            if (p,b) ∈ E then dixonAnderson θ j.val
              (prefixRows (n+1) p j.succ) B else 0
          rw [prefixRows_castSucc]

theorem orbitalBetaPrefixMeasure_backward_full (θ : Theta) (n : ℕ) (j : Fin n)
    (μ : Measure (Row (n+1))) (E : Set (OrbitalPrefix (n+1)))
    (hE : MeasurableSet E) (htail : PrefixTailEvent (j.val+1) (n+1) E)
    (B : Set (Row (j.val+1))) (hB : MeasurableSet B) :
    orbitalBetaPrefixMeasure θ n μ (E ∩ {p | prefixRows (n+1) p j.castSucc ∈ B}) =
      ∫⁻ p in E, dixonAnderson θ j.val (prefixRows (n+1) p j.succ) B
        ∂orbitalBetaPrefixMeasure θ n μ := by
  have hEB : MeasurableSet (E ∩ {p | prefixRows (n+1) p j.castSucc ∈ B}) :=
    hE.inter ((measurable_prefixRow _ _) hB)
  have hf : Measurable (fun p : OrbitalPrefix (n+1) =>
      dixonAnderson θ j.val (prefixRows (n+1) p j.succ) B) :=
    (Kernel.measurable_coe _ hB).comp (measurable_prefixRow _ _)
  change (μ.bind (orbitalBetaPrefix θ n)) (E ∩ {p | prefixRows (n+1) p j.castSucc ∈ B}) =
    ∫⁻ p in E, dixonAnderson θ j.val (prefixRows (n+1) p j.succ) B
      ∂μ.bind (orbitalBetaPrefix θ n)
  rw [Measure.bind_apply hEB (Kernel.aemeasurable _), ← lintegral_indicator hE,
    Measure.lintegral_bind (Kernel.aemeasurable _) (hf.indicator hE).aemeasurable]
  apply lintegral_congr
  intro b
  rw [lintegral_indicator hE]
  exact orbitalBetaPrefix_backward θ n j b E hE htail B hB

theorem arrayPrefix_row (n : ℕ) (a : Draft.Array) (i : Fin (n+1)) :
    prefixRows (n+1) (arrayPrefix n a) i = a i.val := by
  have h := congrFun ((prefixIicEquiv n).apply_symm_apply (Preorder.frestrictLe n a))
    (⟨i.val, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩ : Finset.Iic n)
  exact h

/-- The infinite extension satisfies the backward identity on every event
which depends measurably on finitely many upper rows. -/
theorem orbitalBetaExtension_backward_prefix (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) (m : ℕ) (j : Fin m)
    (E : Set (OrbitalPrefix (m+1))) (hE : MeasurableSet E)
    (htail : PrefixTailEvent (j.val+1) (m+1) E)
    (B : Set (Row (j.val+1))) (hB : MeasurableSet B) :
    (orbitalBetaExtension θ μ : Measure Draft.Array)
        ((arrayPrefix m ⁻¹' E) ∩ {a | a j.val ∈ B}) =
      ∫⁻ a in arrayPrefix m ⁻¹' E, dixonAnderson θ j.val (a (j.val+1)) B
        ∂(orbitalBetaExtension θ μ : Measure Draft.Array) := by
  have hEB : MeasurableSet (E ∩ {p | prefixRows (m+1) p j.castSucc ∈ B}) :=
    hE.inter ((measurable_prefixRow _ _) hB)
  have hf : Measurable (fun p : OrbitalPrefix (m+1) =>
      dixonAnderson θ j.val (prefixRows (m+1) p j.succ) B) :=
    (Kernel.measurable_coe _ hB).comp (measurable_prefixRow _ _)
  have h := orbitalBetaPrefixMeasure_backward_full θ m j
    (μ m : Measure (Row (m+1))) E hE htail B hB
  change prefixMarginal (dixonAnderson θ) μ m _ =
    ∫⁻ p in E, dixonAnderson θ j.val (prefixRows (m+1) p j.succ) B
      ∂prefixMarginal (dixonAnderson θ) μ m at h
  rw [← orbitalBetaExtension_prefix θ μ hμ m,
    Measure.map_apply (measurable_arrayPrefix m) hEB,
    setLIntegral_map hE hf (measurable_arrayPrefix m)] at h
  simp only [Set.preimage_inter, Set.preimage_ofPred_eq, arrayPrefix_row] at h
  change (orbitalBetaExtension θ μ : Measure Draft.Array)
      ((arrayPrefix m ⁻¹' E) ∩ {a | a j.val ∈ B}) =
    ∫⁻ a in arrayPrefix m ⁻¹' E, dixonAnderson θ j.val (a (j.val+1)) B
      ∂(orbitalBetaExtension θ μ : Measure Draft.Array) at h
  exact h

abbrev UpperTailRows (cut : ℕ) := ∀ k : {k : ℕ // cut ≤ k}, Row (k.val+1)

def upperTail (cut : ℕ) (a : Draft.Array) : UpperTailRows cut := fun k => a k.val

theorem measurable_upperTail (cut : ℕ) : Measurable (upperTail cut) :=
  Measurable.of_eval fun k => measurable_pi_apply k.val

theorem tailSigma_eq_comap_upperTail (cut : ℕ) :
    Draft.tailSigma cut =
      (inferInstance : MeasurableSpace (UpperTailRows cut)).comap (upperTail cut) := by
  change (⨆ k : {k : ℕ // cut ≤ k},
    (inferInstance : MeasurableSpace (Row (k.val+1))).comap (fun a : Draft.Array => a k.val)) =
    (⨆ k : {k : ℕ // cut ≤ k},
      (inferInstance : MeasurableSpace (Row (k.val+1))).comap
        (fun a : UpperTailRows cut => a k)).comap (upperTail cut)
  rw [MeasurableSpace.comap_iSup]
  congr 1
  funext k
  rw [MeasurableSpace.comap_comp]
  rfl

theorem orbitalBetaExtension_backward_tailCylinder (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) (n : ℕ)
    (I : Finset {k : ℕ // n+1 ≤ k})
    (S : Set ((i : I) → Row (i.val.val+1))) (hS : MeasurableSet S)
    (B : Set (Row (n+1))) (hB : MeasurableSet B) :
    (orbitalBetaExtension θ μ : Measure Draft.Array)
        ((upperTail (n+1) ⁻¹' cylinder I S) ∩ {a | a n ∈ B}) =
      ∫⁻ a in upperTail (n+1) ⁻¹' cylinder I S, dixonAnderson θ n (a (n+1)) B
        ∂(orbitalBetaExtension θ μ : Measure Draft.Array) := by
  classical
  let m : ℕ := max (n+1) (I.sup fun i => i.val)
  have hnm : n < m := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
  have hIm (i : I) : i.val.val < m+1 :=
    Nat.lt_succ_of_le ((Finset.le_sup (f := fun i : {k : ℕ // n+1 ≤ k} => i.val)
      i.property).trans (le_max_right _ _))
  let proj : OrbitalPrefix (m+1) → ((i : I) → Row (i.val.val+1)) :=
    fun p i => prefixRows (m+1) p ⟨i.val.val, hIm i⟩
  let E : Set (OrbitalPrefix (m+1)) := proj ⁻¹' S
  have hp : Measurable proj := Measurable.of_eval fun i => measurable_prefixRow _ _
  have hE : MeasurableSet E := hp hS
  have htail : PrefixTailEvent (n+1) (m+1) E := by
    intro p q hpq
    have heq : proj p = proj q := by
      funext i
      exact hpq ⟨i.val.val,hIm i⟩ i.val.property
    change proj p ∈ S ↔ proj q ∈ S
    rw [heq]
  have hevent : upperTail (n+1) ⁻¹' cylinder I S = arrayPrefix m ⁻¹' E := by
    ext a
    change (fun i : I => a i.val.val) ∈ S ↔ proj (arrayPrefix m a) ∈ S
    have heq : proj (arrayPrefix m a) = (fun i : I => a i.val.val) :=
      funext fun i => arrayPrefix_row m a ⟨i.val.val,hIm i⟩
    rw [heq]
  rw [hevent]
  exact orbitalBetaExtension_backward_prefix θ μ hμ m ⟨n,hnm⟩ E hE htail B hB

def backwardUpperTailLeft (θ : Theta) (μ : RowMarginals) (n : ℕ)
    (B : Set (Row (n+1))) : Measure (UpperTailRows (n+1)) :=
  Measure.map (upperTail (n+1))
    ((orbitalBetaExtension θ μ : Measure Draft.Array).restrict {a | a n ∈ B})

def backwardUpperTailRight (θ : Theta) (μ : RowMarginals) (n : ℕ)
    (B : Set (Row (n+1))) : Measure (UpperTailRows (n+1)) :=
  Measure.map (upperTail (n+1))
    ((orbitalBetaExtension θ μ : Measure Draft.Array).withDensity
      (fun a => dixonAnderson θ n (a (n+1)) B))

instance backwardUpperTailLeft_isFinite (θ : Theta) (μ : RowMarginals) (n : ℕ)
    (B : Set (Row (n+1))) : IsFiniteMeasure (backwardUpperTailLeft θ μ n B) := by
  unfold backwardUpperTailLeft
  infer_instance

/-- The two finite measures on the entire upper-tail product agree, first
on all finite cylinders and then on the generated product sigma algebra. -/
theorem backwardUpperTail_eq (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) (n : ℕ)
    (B : Set (Row (n+1))) (hB : MeasurableSet B) :
    backwardUpperTailLeft θ μ n B = backwardUpperTailRight θ μ n B := by
  have h : ∀ E ∈ measurableCylinders (fun k : {k : ℕ // n+1 ≤ k} => Row (k.val+1)),
      backwardUpperTailLeft θ μ n B E = backwardUpperTailRight θ μ n B E := by
    intro E hE
    obtain ⟨I,S,hS,rfl⟩ := (mem_measurableCylinders E).mp hE
    have hC : MeasurableSet (cylinder
        (α := fun k : {k : ℕ // n+1 ≤ k} => Row (k.val+1)) I S) :=
      hS.cylinder I
    have hpre := hC.preimage (measurable_upperTail (n+1))
    rw [backwardUpperTailLeft, backwardUpperTailRight,
      Measure.map_apply (measurable_upperTail (n+1)) hC,
      Measure.map_apply (measurable_upperTail (n+1)) hC,
      Measure.restrict_apply hpre, withDensity_apply _ hpre]
    exact orbitalBetaExtension_backward_tailCylinder θ μ hμ n I S hS B hB
  exact ext_of_generate_finite
    (measurableCylinders (fun k : {k : ℕ // n+1 ≤ k} => Row (k.val+1)))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders h
    (h Set.univ (univ_mem_measurableCylinders _))




theorem orbitalBetaExtension_coherent (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) :
    Draft.Coherent (dixonAnderson θ) (orbitalBetaExtension θ μ) := by
  constructor
  · exact orbitalBetaExtension_ae_interlaces θ μ hμ
  · intro n E hE B hB
    rw [tailSigma_eq_comap_upperTail] at hE
    obtain ⟨S,hS,hSE⟩ := MeasurableSpace.measurableSet_comap.mp hE
    have h := congrArg (fun ρ : Measure (UpperTailRows (n+1)) => ρ S)
      (backwardUpperTail_eq θ μ hμ n B hB)
    have hpre := hS.preimage (measurable_upperTail (n+1))
    rw [backwardUpperTailLeft, backwardUpperTailRight,
      Measure.map_apply (measurable_upperTail (n+1)) hS,
      Measure.map_apply (measurable_upperTail (n+1)) hS,
      Measure.restrict_apply hpre, withDensity_apply _ hpre, hSE] at h
    exact h

/-- Every probability row family satisfying the adjacent DA marginal law
has an actual coherent infinite array extension with those exact marginals. -/
theorem exists_coherent_orbitalBetaExtension (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) :
    ∃ M : Draft.Law, Draft.Coherent (dixonAnderson θ) M ∧
      ∀ n, Measure.map (fun a : Draft.Array => a n) (M : Measure Draft.Array) =
        (μ n : Measure (Row (n+1))) :=
  ⟨orbitalBetaExtension θ μ, orbitalBetaExtension_coherent θ μ hμ,
    orbitalBetaExtension_row θ μ hμ⟩

theorem existsUnique_coherent_orbitalBetaPrefixExtension (θ : Theta) (μ : RowMarginals)
    (hμ : BackwardMarginals (dixonAnderson θ) μ) :
    ∃! M : Draft.Law, Draft.Coherent (dixonAnderson θ) M ∧
      ∀ n, Measure.map (arrayPrefix n) (M : Measure Draft.Array) =
        prefixMarginal (dixonAnderson θ) μ n :=
  ⟨orbitalBetaExtension θ μ,
    ⟨orbitalBetaExtension_coherent θ μ hμ, orbitalBetaExtension_prefix θ μ hμ⟩,
    fun ν hν => orbitalBetaExtension_unique_prefix θ μ hμ ν hν.2⟩

end OrbitalBeta.Foundations
