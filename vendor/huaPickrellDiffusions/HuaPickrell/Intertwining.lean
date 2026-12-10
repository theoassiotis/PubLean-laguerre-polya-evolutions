module

public import HuaPickrell.IntertwiningDensity
public import HuaPickrell.FinitePaths
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! Theorem 5.1 from the raw determinant intertwining, scalar Doob density,
and the finite-level Feller properties. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ZeroAtInfty

namespace HuaPickrell

variable {n : ℕ}

private theorem continuous_chamber_coordinate {m : ℕ} (i : Fin m) :
    Continuous (fun x : Chamber m => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

private theorem continuous_vandermonde_chamber {m : ℕ} :
    Continuous (fun x : Chamber m => vandermonde x.val) := by
  simp_rw [vandermonde_eq_det]
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_chamber_coordinate i).pow j.val

private theorem measurable_interlaces_pair :
    MeasurableSet {z : Chamber (n + 1) × Chamber n | Interlaces z.1 z.2} := by
  apply IsClosed.measurableSet
  simp only [Interlaces, Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun i =>
    (isClosed_le ((continuous_chamber_coordinate i.castSucc).comp continuous_fst)
      ((continuous_chamber_coordinate i).comp continuous_snd)).inter
      (isClosed_le ((continuous_chamber_coordinate i).comp continuous_snd)
        ((continuous_chamber_coordinate i.succ).comp continuous_fst))

private theorem measurable_spectralLinkDensity :
    Measurable (fun z : Chamber (n + 1) × Chamber n => spectralLinkDensity z.1 z.2) := by
  classical
  unfold spectralLinkDensity
  have hNum := (continuous_vandermonde_chamber.comp
    (continuous_snd : Continuous (Prod.snd : Chamber (n + 1) × Chamber n → Chamber n))).measurable
  have hDen := (continuous_vandermonde_chamber.comp
    (continuous_fst : Continuous (Prod.fst : Chamber (n + 1) × Chamber n → Chamber (n + 1)))).measurable
  exact Measurable.ite (measurable_interlaces_pair (n := n))
    ((measurable_const.mul hNum).div hDen) measurable_const

private theorem measurable_hpDensity {p : TransitionDensity} {t : Time}
    (s : ℂ) (hp : Continuous (fun z : ℝ × ℝ => p t z.1 z.2)) :
    Measurable (fun z : Chamber n × Chamber n => hpDensity s p t z.1 z.2) := by
  have hKM : Continuous (fun z : Chamber n × Chamber n => karlinMcGregor p t z.1 z.2) := by
    unfold karlinMcGregor
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j =>
      hp.comp (((continuous_chamber_coordinate i).comp continuous_fst).prodMk
        ((continuous_chamber_coordinate j).comp continuous_snd))
  unfold hpDensity
  exact (measurable_const.mul ((continuous_vandermonde_chamber.comp continuous_snd).measurable.div
    (continuous_vandermonde_chamber.comp continuous_fst).measurable)).mul hKM.measurable

private theorem spectralLinkDensity_nonneg (x : Chamber (n + 1)) (hx : Strict x) (y : Chamber n) :
    0 ≤ spectralLinkDensity x y := by
  classical
  unfold spectralLinkDensity
  split_ifs
  · have hx' := vandermonde_pos_of_strictMono hx
    have hy : 0 ≤ vandermonde y.val := by
      unfold vandermonde
      exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ hj =>
        sub_nonneg.mpr (y.property (Finset.mem_filter.mp hj).2.le)
    positivity
  · exact le_rfl

private theorem spectralLinkDensity_zero (x : Chamber (n + 1)) (y : Chamber n)
    (hy : ¬ Strict y) : spectralLinkDensity x y = 0 := by
  classical
  simp [spectralLinkDensity, vandermonde_eq_zero_of_not_strict y hy]

private theorem ae_of_density_support {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {r : X → ℝ≥0∞} {p : X → Prop} (hs : MeasurableSet {x | p x})
    (hr : ν = μ.withDensity r) (hzero : ∀ x, ¬ p x → r x = 0) :
    ∀ᵐ x ∂ν, p x := by
  rw [ae_iff, hr]
  change (μ.withDensity r) {x | p x}ᶜ = 0
  rw [withDensity_apply _ hs.compl]
  have hz : r =ᵐ[μ.restrict {x | p x}ᶜ] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    exact hzero x hx
  rw [lintegral_congr_ae hz, lintegral_zero]

private theorem comp_apply_eq_densityIntegral {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {κ : Kernel A B} {η : Kernel B C} (a : A)
    {μ : Measure B} {ν : Measure C} [SFinite μ] [SFinite ν]
    {ρ : B → ℝ≥0∞} {τ : B × C → ℝ≥0∞}
    (hρ : Measurable ρ) (hτ : Measurable τ)
    (hκ : κ a = μ.withDensity ρ)
    (hη : ∀ᵐ b ∂κ a, η b = ν.withDensity (fun c => τ (b, c)))
    {U : Set C} (hU : MeasurableSet U) :
    (η.comp κ) a U = ∫⁻ c in U, ∫⁻ b, ρ b * τ (b, c) ∂μ ∂ν := by
  have hmτ : Measurable (Function.uncurry (fun b c => τ (b, c))) := hτ
  have hmeas : Measurable (fun b => ∫⁻ c in U, τ (b, c) ∂ν) := hmτ.lintegral_prod_right
  rw [Kernel.comp_apply' _ _ _ hU]
  calc
    _ = ∫⁻ b, ∫⁻ c in U, τ (b, c) ∂ν ∂κ a := by
      apply lintegral_congr_ae
      filter_upwards [hη] with b hb
      rw [hb, withDensity_apply _ hU]
    _ = ∫⁻ b, ρ b * (∫⁻ c in U, τ (b, c) ∂ν) ∂μ := by
      rw [hκ, lintegral_withDensity_eq_lintegral_mul _ hρ hmeas]
      rfl
    _ = ∫⁻ b, ∫⁻ c in U, ρ b * τ (b, c) ∂ν ∂μ := by
      apply lintegral_congr
      intro b
      have hm : Measurable (fun c => τ (b, c)) :=
        hτ.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_const_mul (ρ b) hm).symm
    _ = _ := lintegral_lintegral_swap (show Measurable
      (Function.uncurry (fun b c => ρ b * τ (b, c))) from
        (hρ.comp measurable_fst).mul hτ).aemeasurable

/-- Equality of the two actual compositions at interior upper starts. -/
theorem intertwining_kernel_of_weighted {s : ℂ} {upper primal dual : TransitionDensity}
    {P : MarkovSemigroup (Chamber n)} {P' : MarkovSemigroup (Chamber (n + 1))}
    {K : Kernel (Chamber (n + 1)) (Chamber n)}
    (hP : HasHPInteriorDensity s primal P) (hP' : HasHPInteriorDensity s upper P')
    (hK : IsSpectralLink K)
    (hp : ∀ t : Time, 0 < t → Continuous (fun z : ℝ × ℝ => primal t z.1 z.2))
    (hp' : ∀ t : Time, 0 < t → Continuous (fun z : ℝ × ℝ => upper t z.1 z.2))
    (hRaw : WeightedIntertwining (n := n) s upper dual) (hDoob : ScalarDoobDensity s n primal dual)
    {t : Time} (ht : 0 < t) (x : Chamber (n + 1)) (hx : Strict x) :
    (K.comp (P'.kernel t)) x = ((P.kernel t).comp K) x := by
  let _ := sigmaFinite_chamberVolume n
  let _ := sigmaFinite_chamberVolume (n + 1)
  have hKstrict : ∀ᵐ y ∂K x, Strict y :=
    ae_of_density_support (measurableSet_strict n) (hK.2.1 x hx) fun y hy =>
      by simp [spectralLinkDensity_zero x y hy]
  have hPstrict : ∀ᵐ y ∂P'.kernel t x, Strict y :=
    ae_of_density_support (measurableSet_strict (n + 1)) (hP' t ht x hx).2 fun y hy =>
      by simp [hpDensity, vandermonde_eq_zero_of_not_strict y hy]
  have hA := (measurable_hpDensity (n := n + 1) s (hp' t ht)).ennreal_ofReal
  have hB := (measurable_hpDensity (n := n) s (hp t ht)).ennreal_ofReal
  have hL := (measurable_spectralLinkDensity (n := n)).ennreal_ofReal
  ext U hU
  rw [comp_apply_eq_densityIntegral x (hA.comp (measurable_const.prodMk measurable_id)) hL
        (hP' t ht x hx).2 (hPstrict.mono fun y hy => hK.2.1 y hy) hU,
      comp_apply_eq_densityIntegral x (hL.comp (measurable_const.prodMk measurable_id)) hB
        (hK.2.1 x hx) (hKstrict.mono fun y hy => (hP t ht y hy).2) hU]
  apply lintegral_congr
  intro z
  calc
    _ = ∫⁻ y, ENNReal.ofReal (hpDensity s upper t x y * spectralLinkDensity y z)
        ∂chamberVolume (n + 1) := lintegral_congr fun y =>
      (ENNReal.ofReal_mul ((hP' t ht x hx).1 y)).symm
    _ = ∫⁻ y, ENNReal.ofReal (spectralLinkDensity x y * hpDensity s primal t y z)
        ∂chamberVolume n := hp_intertwining_density_of_weighted hRaw hDoob ht x hx z
    _ = _ := lintegral_congr fun y => ENNReal.ofReal_mul (spectralLinkDensity_nonneg x hx y)

private theorem action_comp_of_c0 {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [TopologicalSpace C] [OpensMeasurableSpace C]
    (κ : Kernel A B) (η : Kernel B C) [IsMarkovKernel κ] [IsMarkovKernel η]
    (f : C₀(C, ℝ)) (x : A) :
    kernelAction (η.comp κ) f x = kernelAction κ (kernelAction η f) x := by
  exact Kernel.integral_comp (f.toBCF.integrable ((η.comp κ) x))

/-- Extend the source's strict-start equality by density and the three Feller properties. -/
theorem intertwining_c0_of_strict {P : MarkovSemigroup (Chamber n)}
    {P' : MarkovSemigroup (Chamber (n + 1))}
    {K : Kernel (Chamber (n + 1)) (Chamber n)} [IsMarkovKernel K]
    (hP : IsFeller P) (hP' : IsFeller P') (hK : MapsC0 K)
    (hInt : ∀ (t : Time), 0 < t → ∀ (x : Chamber (n + 1)), Strict x →
      (K.comp (P'.kernel t)) x = ((P.kernel t).comp K) x)
    (t : Time) (f : C₀(Chamber n, ℝ)) (x : Chamber (n + 1)) :
    kernelAction (P'.kernel t) (kernelAction K f) x =
      kernelAction K (kernelAction (P.kernel t) f) x := by
  let _ := P.isMarkov t
  let _ := P'.isMarkov t
  rw [← action_comp_of_c0 (P'.kernel t) K, ← action_comp_of_c0 K (P.kernel t)]
  by_cases ht0 : t = 0
  · simp [ht0, P.zero, P'.zero, Kernel.comp_id, Kernel.id_comp]
  · obtain ⟨g, hg⟩ := hK f
    obtain ⟨L, hL, _⟩ := hP' g
    obtain ⟨M, hM, _⟩ := hP f
    obtain ⟨R, hR⟩ := hK (M t)
    have hLeft : (fun y => kernelAction (P'.kernel t) (kernelAction K f) y) =
        fun y => L t y := by
      funext y
      rw [hL t y, funext hg]
    have hRight : (fun y => kernelAction K (kernelAction (P.kernel t) f) y) =
        fun y => R y := by
      funext y
      rw [hR y, funext (hM t)]
    rw [action_comp_of_c0, action_comp_of_c0, congrFun hLeft x, congrFun hRight x]
    have hEq : Set.EqOn (⇑(L t)) (⇑R) {y : Chamber (n + 1) | Strict y} := by
      intro y hy
      rw [← congrFun hLeft y, ← congrFun hRight y]
      rw [← action_comp_of_c0 (P'.kernel t) K, ← action_comp_of_c0 K (P.kernel t)]
      unfold kernelAction
      rw [hInt t (pos_of_ne_zero ht0) y hy]
    exact congrFun (Continuous.ext_on (dense_setOf_strict _) (L t).continuous R.continuous hEq) x

universe u

/-- Analytic inputs to Theorem 5.1, with a common dual transition density for both identities. -/
def ScalarIntertwiningInputs : Prop :=
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    ∀ (U V : MarkovSemigroup ℝ) (upper primal : TransitionDensity),
      IsScalarDiffusion.{u} (drift s (n + 1)) U upper →
      IsScalarDiffusion.{u} (drift s n) V primal →
      ∃ dual : TransitionDensity,
        WeightedIntertwining (n := n) s upper dual ∧ ScalarDoobDensity s n primal dual

 
theorem theorem51_of_scalarIntertwiningInputs
    (hScalar : ScalarIntertwiningInputs.{u}) (hFeller : Lemma43.{u})
    (hLink : ∀ n : ℕ, 0 < n → ∀ K : Kernel (Chamber (n + 1)) (Chamber n),
      IsSpectralLink K → MapsC0 K) : Theorem51.{u} := by
  intro s n hn P P' K hP hP' hK
  have hf := hFeller s n hn P hP
  have hf' := hFeller s (n + 1) (Nat.succ_pos n) P' hP'
  obtain ⟨p, T, hp, hden, _⟩ := hP
  obtain ⟨p', T', hp', hden', _⟩ := hP'
  obtain ⟨q, hRaw, hDoob⟩ := hScalar s n hn T' T p' p hp' hp
  have : IsMarkovKernel K := hK.1
  apply intertwining_c0_of_strict hf hf' (hLink n hn K hK)
  intro t ht x hx
  exact intertwining_kernel_of_weighted hden hden' hK hp.2.1 hp'.2.1 hRaw hDoob ht x hx

end HuaPickrell
