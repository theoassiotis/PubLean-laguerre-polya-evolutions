module

public import OrbitalBeta.Foundations.GammaTransform
public import OrbitalBeta.Foundations.GammaSeries
public import OrbitalBeta.Foundations.CharacteristicProducts
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

 
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal
namespace OrbitalBeta.Foundations
open Draft

def signedSeriesMap (ω : Omega) : Option (Bool × ℕ) → ℝ → ℝ
  | none, y => y
  | some (b,k), y => (if b then ω.alphaPlus k else -ω.alphaMinus k) * (y-1)

theorem measurable_signedSeriesMap (ω : Omega) (i : Option (Bool × ℕ)) :
    Measurable (signedSeriesMap ω i) := by
  cases i with
  | none => exact measurable_id
  | some p => exact measurable_const.mul (measurable_id.sub_const 1)

def signedSeriesTerm (ω : Omega) (i : Option (Bool × ℕ))
    (u : Option (Bool × ℕ) → ℝ) : ℝ := signedSeriesMap ω i (u i)

theorem measurable_signedSeriesTerm (ω : Omega) (i : Option (Bool × ℕ)) :
    Measurable (signedSeriesTerm ω i) :=
  (measurable_signedSeriesMap ω i).comp (measurable_pi_apply i)

theorem signedSeriesTerm_iIndepFun (t : PositiveTheta) (ω : Omega) :
    iIndepFun (signedSeriesTerm ω) (seriesInputLaw t ω) :=
  (seriesInputLaw_iIndepFun t ω).comp (signedSeriesMap ω) (measurable_signedSeriesMap ω)

def gaussianDiagonalFactor (t : PositiveTheta) (ω : Omega) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ω.gamma1:ℂ) * (x:ℂ) -
    (ω.gamma2:ℂ) * (x:ℂ)^2 / (2*(t.val:ℂ)))

theorem charFun_signedSeriesTerm (t : PositiveTheta) (ω : Omega)
    (i : Option (Bool × ℕ)) (x : ℝ) :
    charFun ((seriesInputLaw t ω).map (signedSeriesTerm ω i)) x =
      match i with
      | none => gaussianDiagonalFactor t ω x
      | some (b,k) => gammaFactor (if b then ω.alphaPlus k else -ω.alphaMinus k) t.val x := by
  unfold signedSeriesTerm
  rw [show (fun u : Option (Bool × ℕ) → ℝ => signedSeriesMap ω i (u i)) =
    signedSeriesMap ω i ∘ (fun u => u i) from rfl,
    ← Measure.map_map (measurable_signedSeriesMap ω i) (measurable_pi_apply i),
    seriesInputLaw_map_eval]
  cases i with
  | none =>
    let v : NNReal := ⟨ω.gamma2 / t.val, div_nonneg ω.gamma2_nonneg t.property.le⟩
    change charFun ((gaussianReal ω.gamma1 v).map id) x = gaussianDiagonalFactor t ω x
    rw [Measure.map_id]
    calc
      charFun (gaussianReal ω.gamma1 v) x =
          Complex.exp ((x:ℂ)*(ω.gamma1:ℂ)*Complex.I - (v:ℂ)*(x:ℂ)^2/2) :=
        charFun_gaussianReal x
      _ = gaussianDiagonalFactor t ω x := by
        unfold gaussianDiagonalFactor
        change Complex.exp ((x:ℂ)*(ω.gamma1:ℂ)*Complex.I -
          ((ω.gamma2 / t.val:ℝ):ℂ)*(x:ℂ)^2/2) = _
        congr 1
        push_cast
        ring
  | some p =>
    exact charFun_centered_scaled_gammaMeasure t.property _ x

def pairedPartialSum (ω : Omega) (n : ℕ) (u : Option (Bool × ℕ) → ℝ) : ℝ :=
  u none + (∑ k ∈ Finset.range n, centeredTerm ω u true k) -
    ∑ k ∈ Finset.range n, centeredTerm ω u false k

def partialSeriesIndex (n : ℕ) : Option (Fin n ⊕ Fin n) → Option (Bool × ℕ)
  | none => none
  | some (.inl k) => some (true, k.val)
  | some (.inr k) => some (false, k.val)

theorem partialSeriesIndex_injective (n : ℕ) : Function.Injective (partialSeriesIndex n) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => cases j <;> simp_all [partialSeriesIndex]
  | some i =>
    cases j with
    | none => cases i <;> simp_all [partialSeriesIndex]
    | some j =>
      cases i <;> cases j <;> simp_all [partialSeriesIndex, Fin.ext_iff]

theorem pairedPartialSum_eq_sum (ω : Omega) (n : ℕ) (u : Option (Bool × ℕ) → ℝ) :
    pairedPartialSum ω n u =
      ∑ i : Option (Fin n ⊕ Fin n), signedSeriesTerm ω (partialSeriesIndex n i) u := by
  simp only [pairedPartialSum, Fintype.sum_option, Fintype.sum_sum_type,
    signedSeriesTerm, partialSeriesIndex, signedSeriesMap, centeredTerm,
    Bool.false_eq_true, ite_false, ite_true, neg_mul, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ω.alphaPlus k * (u (some (true,k))-1)) n,
    Fin.sum_univ_eq_sum_range (fun k => ω.alphaMinus k * (u (some (false,k))-1)) n]
  ring

theorem measurable_pairedPartialSum (ω : Omega) (n : ℕ) :
    Measurable (pairedPartialSum ω n) := by
  exact ((measurable_pi_apply none).add
    (Finset.measurable_fun_sum (Finset.range n) fun k _ =>
      measurable_centeredTerm ω true k)).sub
    (Finset.measurable_fun_sum (Finset.range n) fun k _ =>
      measurable_centeredTerm ω false k)

theorem charFun_pairedPartialSum (t : PositiveTheta) (ω : Omega) (n : ℕ) (x : ℝ) :
    charFun ((seriesInputLaw t ω).map (pairedPartialSum ω n)) x =
      gaussianDiagonalFactor t ω x *
        (∏ k ∈ Finset.range n, gammaFactor (ω.alphaPlus k) t.val x) *
        ∏ k ∈ Finset.range n, gammaFactor (-ω.alphaMinus k) t.val x := by
  have hind := iIndepFun.precomp (partialSeriesIndex_injective n)
    (signedSeriesTerm_iIndepFun t ω)
  have hm : ∀ i : Option (Fin n ⊕ Fin n),
      AEMeasurable (signedSeriesTerm ω (partialSeriesIndex n i)) (seriesInputLaw t ω) :=
    fun i => (measurable_signedSeriesTerm ω _).aemeasurable
  rw [show pairedPartialSum ω n =
      (fun u => ∑ i : Option (Fin n ⊕ Fin n),
        signedSeriesTerm ω (partialSeriesIndex n i) u) from
    funext (pairedPartialSum_eq_sum ω n)]
  have h := congrFun (hind.charFun_map_fun_sum_eq_prod hm) x
  simp only [Finset.prod_apply, charFun_signedSeriesTerm, Fintype.prod_option,
    Fintype.prod_sum_type, partialSeriesIndex, ite_true, Bool.false_eq_true, ite_false] at h
  simp only [partialSeriesIndex]
  rw [h, Fin.prod_univ_eq_prod_range (fun k => gammaFactor (ω.alphaPlus k) t.val x) n,
    Fin.prod_univ_eq_prod_range (fun k => gammaFactor (-ω.alphaMinus k) t.val x) n]
  ring

theorem ae_tendsto_pairedPartialSum (t : PositiveTheta) (ω : Omega) :
    ∀ᵐ u ∂seriesInputLaw t ω,
      Tendsto (fun n => pairedPartialSum ω n u) atTop (𝓝 (seriesValue ω u)) := by
  filter_upwards [gammaSeriesConverge t ω] with u hu
  exact (tendsto_const_nhds.add (tendsto_naturalSum hu.1)).sub (tendsto_naturalSum hu.2)

theorem tendsto_charFun_pairedPartialSum (t : PositiveTheta) (ω : Omega) (x : ℝ) :
    Tendsto (fun n => charFun ((seriesInputLaw t ω).map (pairedPartialSum ω n)) x)
      atTop (𝓝 (charFun (finiteDiagonalLaw t ω) x)) := by
  have hlim : Tendsto
      (fun n => ∫ u, Complex.exp ((x:ℂ)*(pairedPartialSum ω n u:ℂ)*Complex.I)
        ∂seriesInputLaw t ω) atTop
      (𝓝 (∫ u, Complex.exp ((x:ℂ)*(seriesValue ω u:ℂ)*Complex.I) ∂seriesInputLaw t ω)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · intro n
      have hm := measurable_pairedPartialSum ω n
      fun_prop
    · exact integrable_const 1
    · intro n
      exact ae_of_all _ fun u => by simp [Complex.norm_exp]
    · filter_upwards [ae_tendsto_pairedPartialSum t ω] with u hu
      have hc : Continuous (fun y : ℝ => Complex.exp ((x:ℂ)*(y:ℂ)*Complex.I)) := by fun_prop
      exact (hc.tendsto _).comp hu
  have hmap (n : ℕ) :
      charFun ((seriesInputLaw t ω).map (pairedPartialSum ω n)) x =
        ∫ u, Complex.exp ((x:ℂ)*(pairedPartialSum ω n u:ℂ)*Complex.I)
          ∂seriesInputLaw t ω := by
    rw [charFun_apply_real, integral_map (measurable_pairedPartialSum ω n).aemeasurable
      (by fun_prop)]
  have hmaplim : charFun (finiteDiagonalLaw t ω) x =
      ∫ u, Complex.exp ((x:ℂ)*(seriesValue ω u:ℂ)*Complex.I) ∂seriesInputLaw t ω := by
    rw [finiteDiagonalLaw, charFun_apply_real,
      integral_map (measurable_seriesValue ω).aemeasurable (by fun_prop)]
  simpa only [hmap, hmaplim] using hlim

theorem charFun_finiteDiagonalLaw (t : PositiveTheta) (ω : Omega) (x : ℝ) :
    charFun (finiteDiagonalLaw t ω) x = characteristic ω (.finite t) x := by
  have hp := tendsto_gammaFactor_prod ω.plus_sq_summable t.val x t.property.ne'
  have hm := tendsto_gammaFactor_prod
    (a := fun k => -ω.alphaMinus k) (by simpa only [neg_sq] using ω.minus_sq_summable)
    t.val x t.property.ne'
  have hprod := (hp.const_mul (gaussianDiagonalFactor t ω x)).mul hm
  have hCF : Tendsto
      (fun n => charFun ((seriesInputLaw t ω).map (pairedPartialSum ω n)) x)
      atTop (𝓝 (characteristic ω (.finite t) x)) := by
    simpa only [charFun_pairedPartialSum, characteristic, gaussianDiagonalFactor] using hprod
  exact tendsto_nhds_unique (tendsto_charFun_pairedPartialSum t ω x) hCF

theorem integral_exp_seriesValue (t : PositiveTheta) (ω : Omega) (x : ℝ) :
    (∫ u, Complex.exp (Complex.I*(x:ℂ)*(seriesValue ω u:ℂ)) ∂seriesInputLaw t ω) =
      characteristic ω (.finite t) x := by
  rw [← charFun_finiteDiagonalLaw t ω x, finiteDiagonalLaw, charFun_apply_real,
    integral_map (measurable_seriesValue ω).aemeasurable (by fun_prop)]
  congr 1
  funext u
  congr 1
  ring

end OrbitalBeta.Foundations
