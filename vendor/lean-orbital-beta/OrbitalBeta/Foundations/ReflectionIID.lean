module

public import OrbitalBeta.Foundations.ReflectionBoundary
public import OrbitalBeta.Boundary.ReflectionCoherence



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace OrbitalBeta
open Draft Foundations

theorem map_diagonal_reflectLaw (M : Draft.Law) (n : ℕ) :
    (reflectLaw M : Measure Array).map (fun a => diagonal a n) =
      ((M : Measure Array).map (fun a => diagonal a n)).map Neg.neg := by
  rw [reflectLaw_coe, Measure.map_map (measurable_diagonal n) measurable_reflectArray,
    Measure.map_map measurable_neg (measurable_diagonal n)]
  congr 1
  funext a
  exact diagonal_reflectArray a n

theorem iIndepFun_diagonal_reflectLaw (M : Draft.Law)
    (h : iIndepFun (fun n a => diagonal a n) (M : Measure Array)) :
    iIndepFun (fun n a => diagonal a n) (reflectLaw M : Measure Array) := by
  have hneg : iIndepFun (fun n (a : Draft.Array) => -diagonal a n) (M : Measure Array) :=
    h.comp (fun _ (x : ℝ) => -x) (fun _ => measurable_neg)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_diagonal]
  simp_rw [map_diagonal_reflectLaw]
  rw [reflectLaw_coe, Measure.map_map (Measurable.of_eval measurable_diagonal) measurable_reflectArray]
  have heq : (fun a : Draft.Array => diagonal (reflectArray a)) =
      (fun a n => -diagonal a n) := by
    funext a n
    exact diagonal_reflectArray a n
  simp only [Function.comp_def]
  rw [heq]
  simpa only [Function.comp_def,
    Measure.map_map measurable_neg (measurable_diagonal _)] using
    iIndepFun.map_fun_eq_infinitePi_map
      (X := fun n (a : Draft.Array) => -diagonal a n)
      (fun n => (measurable_diagonal n).neg) hneg

theorem iidDiagonal_reflectLaw {θ : Theta} {ω : Omega} {M : Draft.Law}
    (h : IIDDiagonal θ ω M) : IIDDiagonal θ (reflectOmega ω) (reflectLaw M) := by
  refine ⟨iIndepFun_diagonal_reflectLaw M h.1, ?_, ?_⟩
  · intro n
    rw [map_diagonal_reflectLaw, map_diagonal_reflectLaw, h.2.1 n]
  · intro n x
    have hm := measurable_diagonal n
    rw [characteristic_reflectOmega, reflectLaw_coe,
      integral_map measurable_reflectArray.aemeasurable (by fun_prop)]
    calc
      (∫ a, Complex.exp (Complex.I * (x : ℂ) * (diagonal (reflectArray a) n : ℂ))
          ∂(M : Measure Array)) =
          ∫ a, Complex.exp (Complex.I * ((-x : ℝ) : ℂ) * (diagonal a n : ℂ))
            ∂(M : Measure Array) := by
        apply integral_congr_ae
        exact ae_of_all _ fun a => by
          dsimp only
          rw [diagonal_reflectArray]
          push_cast
          congr 1
          ring
      _ = _ := h.2.2 n (-x)

theorem iidDiagonal_reflectLaw_iff (θ : Theta) (ω : Omega) (M : Draft.Law) :
    IIDDiagonal θ (reflectOmega ω) (reflectLaw M) ↔ IIDDiagonal θ ω M := by
  constructor
  · intro h
    simpa only [reflectOmega_involutive, reflectLaw_involutive] using iidDiagonal_reflectLaw h
  · exact iidDiagonal_reflectLaw

theorem ae_ovLimit_reflectLaw {ω : Omega} {M : Draft.Law}
    (h : ∀ᵐ a ∂(M : Measure Array), OVLimit a ω) :
    ∀ᵐ a ∂(reflectLaw M : Measure Array), OVLimit a (reflectOmega ω) := by
  have hset : MeasurableSet {a : Array | OVLimit a (reflectOmega ω)} := by
    simp_rw [OVLimit, Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.iInter fun k => ?_).inter
      ((MeasurableSet.iInter fun k => ?_).inter (MeasurableSet.inter ?_ ?_))
    · exact measurableSet_tendsto_fun (fun n => measurable_alphaPlusAt n k) measurable_const
    · exact measurableSet_tendsto_fun (fun n => measurable_alphaMinusAt n k) measurable_const
    · exact measurableSet_tendsto_fun measurable_gamma1At measurable_const
    · exact measurableSet_tendsto_fun measurable_deltaAt measurable_const
  rw [reflectLaw_coe, ae_map_iff measurable_reflectArray.aemeasurable hset]
  filter_upwards [h] with a ha
  exact ovLimit_reflectArray ha

end OrbitalBeta
