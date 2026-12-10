import GLNSpde.Stochastic.ComplexCompensator
import GLNSpde.Entire.ContourLocalMartingale

/-! Assemble jointly indexed real-coordinate martingale tests into a
complex residual and its bilinear compensated product. The four real
tests may use different versions on exceptional paths. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace GLNSpde
open MatrixBougerol.ComplexItoProduct (asComplex)

local notation "Time" => ℝ≥0

/-- Combine the four real pair compensators for the complex bilinear
product. False is real and true is imaginary. -/
def complexBilinearCompensator (c : Bool → Bool → ℝ) : ℂ :=
  ⟨c false false - c true true, c false true + c true false⟩

/-- Literal Boolean-coordinate contraction of the complex pair bracket. -/
theorem complexBilinearCompensator_eq_sum (c : Bool → Bool → ℝ) :
    complexBilinearCompensator c = ∑ i : Bool, ∑ j : Bool,
      (if i then Complex.I else 1) * (if j then Complex.I else 1) * (c i j : ℂ) := by
  apply Complex.ext <;>
    simp [complexBilinearCompensator, Complex.mul_re, Complex.mul_im] <;> ring

/-- The real pair products reconstruct complex multiplication, without
conjugating the second variable. -/
theorem complexBilinearCompensator_mul_projections (x y : ℂ) :
    complexBilinearCompensator (fun i j => complexProjection i x * complexProjection j y) = x * y := by
  apply Complex.ext <;> simp [complexBilinearCompensator, complexProjection, Complex.mul_re, Complex.mul_im]

private theorem complexBilinearCompensator_sub (c d : Bool → Bool → ℝ) :
    complexBilinearCompensator (fun i j => c i j - d i j) =
      complexBilinearCompensator c - complexBilinearCompensator d := by
  apply Complex.ext <;> simp [complexBilinearCompensator] <;> ring

private theorem continuous_complex_mk {S : Type*} [TopologicalSpace S] {u v : S → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun x => (⟨u x, v x⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hu.prodMk hv)

/-- Continuous versions of the four real tests identify the complex
residuals and the exact bilinear compensated product in one filtration.
No agreement of the four versions on exceptional paths is needed. -/
theorem exists_complexMartingale_pair_of_realVersions
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration Time mΩ}
    (X Y K : Time → Ω → ℂ) (u v c : Bool → Bool → Time → Ω → ℝ)
    (hTests : ∀ i j, Martingale (u i j) F P ∧ Martingale (v i j) F P ∧
      Martingale (fun t p => u i j t p * v i j t p - c i j t p) F P)
    (hCont : ∀ i j p, Continuous (fun t => u i j t p) ∧
      Continuous (fun t => v i j t p) ∧ Continuous (fun t => c i j t p))
    (hAgree : ∀ i j, ∀ᵐ p ∂P, ∀ t,
      u i j t p = complexProjection i (X t p) ∧ v i j t p = complexProjection j (Y t p))
    (hK : ∀ᵐ p ∂P, ∀ t, complexBilinearCompensator (fun i j => c i j t p) = K t p) :
    ∃ M N Q : Time → Ω → ℂ,
      Martingale M F P ∧ Martingale N F P ∧ StronglyAdapted F Q ∧
      Martingale (fun t p => M t p * N t p - Q t p) F P ∧
      (∀ p, Continuous (fun t => M t p) ∧ Continuous (fun t => N t p) ∧ Continuous (fun t => Q t p)) ∧
      (∀ᵐ p ∂P, ∀ t, M t p = X t p ∧ N t p = Y t p ∧ Q t p = K t p) := by
  let M := asComplex (fun i => u i false)
  let N := asComplex (fun j => v false j)
  let C (i j : Bool) (t : Time) (p : Ω) := u i j t p * v i j t p - c i j t p
  let S (t : Time) (p : Ω) := complexBilinearCompensator (fun i j => C i j t p)
  let Q (t : Time) (p : Ω) := M t p * N t p - S t p
  have hM : Martingale M F P := martingale_complex_of_re_im
    (hTests false false).1 (hTests true false).1
  have hN : Martingale N F P := martingale_complex_of_re_im
    (hTests false false).2.1 (hTests false true).2.1
  have hS : Martingale S F P := martingale_complex_of_re_im
    ((hTests false false).2.2.sub (hTests true true).2.2)
    ((hTests false true).2.2.add (hTests true false).2.2)
  have hQa : StronglyAdapted F Q := (hM.stronglyAdapted.mul hN.stronglyAdapted).sub hS.stronglyAdapted
  have hProd : Martingale (fun t p => M t p * N t p - Q t p) F P := by
    simpa only [Q, sub_sub_cancel] using hS
  refine ⟨M, N, Q, hM, hN, hQa, hProd, ?_, ?_⟩
  · intro p
    have hMc : Continuous (fun t => M t p) :=
      continuous_complex_mk (hCont false false p).1 (hCont true false p).1
    have hNc : Continuous (fun t => N t p) :=
      continuous_complex_mk (hCont false false p).2.1 (hCont false true p).2.1
    have hC (i j : Bool) : Continuous (fun t => C i j t p) :=
      (((hCont i j p).1.mul (hCont i j p).2.1).sub (hCont i j p).2.2)
    have hSc : Continuous (fun t => S t p) :=
      continuous_complex_mk ((hC false false).sub (hC true true)) ((hC false true).add (hC true false))
    exact ⟨hMc, hNc, (hMc.mul hNc).sub hSc⟩
  · filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hAgree i)), hK] with p hp hk t
    have hm : M t p = X t p := Complex.ext (hp false false t).1 (hp true false t).1
    have hn : N t p = Y t p := Complex.ext (hp false false t).2 (hp false true t).2
    have hs : S t p = X t p * Y t p - K t p := by
      change complexBilinearCompensator (fun i j => u i j t p * v i j t p - c i j t p) = _
      simp only [fun i j => (hp i j t).1, fun i j => (hp i j t).2,
        complexBilinearCompensator_sub, complexBilinearCompensator_mul_projections, hk t]
    exact ⟨hm, hn, by simp only [Q, hm, hn, hs, sub_sub_cancel]⟩

end GLNSpde
