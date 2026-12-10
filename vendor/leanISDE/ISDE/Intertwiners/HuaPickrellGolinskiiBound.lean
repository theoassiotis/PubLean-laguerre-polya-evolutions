import ISDE.Intertwiners.HuaPickrellAngularSequence
import ISDE.Intertwiners.HuaPickrellClassicalJacobiEndpoint
import ISDE.Intertwiners.HuaPickrellGolinskiiParity
import ISDE.Intertwiners.HuaPickrellJacobiAnchors
import ISDE.Intertwiners.HuaPickrellJacobiBoundAssembly

/-! The two classical Jacobi families in Golinskii's proof of the
angular estimate used by Qiu. -/

open Polynomial Set

namespace ISDE

/-- The explicit classical polynomials have unit norm for the exact
Jacobi weight in the cosine substitution. -/
theorem orthonormalClassicalJacobi_isOrthonormal (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    IsOrthonormalJacobiSequence α β (orthonormalClassicalJacobi α β) :=
  ⟨fun n => orthonormalClassicalJacobi_degree α β n hα hβ,
    fun i j => orthonormalClassicalJacobi_orthonormal α β i j hα hβ⟩

/-- The exact normalized parity argument requires only the pointwise
Jacobi estimates for its two explicitly chosen families. -/
theorem huaPickrellGolinskiiAngularUpperBound_of_classicalJacobi
    (s : ℝ) (hs : (-1/2 : ℝ) < s) (P : ℕ → ℂ[X]) (hP : HuaPickrellAngularOrthonormalSequence s P)
    (hJ : JacobiEndpointBound (-1/2) (s-1/2) (orthonormalClassicalJacobi (-1/2) (s-1/2)))
    (hK : JacobiEndpointBound (1/2) (s+1/2) (orthonormalClassicalJacobi (1/2) (s+1/2))) :
    HuaPickrellGolinskiiAngularUpperBound s P := by
  have hOrthoJ := orthonormalClassicalJacobi_isOrthonormal (-1/2) (s-1/2) (by norm_num)
    (by linarith)
  have hOrthoK := orthonormalClassicalJacobi_isOrthonormal (1/2) (s+1/2) (by norm_num)
    (by linarith)
  exact huaPickrellGolinskiiAngularUpperBound_of_jacobi s hs P _ _ hJ hK
    (golinskiiJacobiParityBound_of_orthonormality hP hOrthoJ hOrthoK)

/-- The two first-parameter cases of Szegő's estimate needed by
Golinskii. The classical endpoint values control the two Sonin anchors,
and the regularized weight handles the full closed interval. -/
theorem orthonormalClassicalJacobi_endpointBound (α β : ℝ)
    (hα : -1 < α) (hβ : -1 < β) (hαsq : α^2 = 1/4) :
    JacobiEndpointBound α β (orthonormalClassicalJacobi α β) := by
  let d := szegoJacobiTrim β
  have hd : 0 < d := szegoJacobiTrim_pos β
  have hCut₀ : 0 ≤ 2*d/Real.pi := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (|α+β+1| + 2*d/Real.pi)
  let N := max 2 m
  have hLarge (n : ℕ) (hn : N ≤ n) : 2 ≤ n := (le_max_left _ _).trans hn
  have hPos (n : ℕ) (hn : N ≤ n) : 0 < n := by have := hLarge n hn; omega
  have hBoth (n : ℕ) (hn : N ≤ n) : |α+β+1| + 2*d/Real.pi ≤ (n : ℝ) :=
    hm.trans (Nat.cast_le.mpr ((le_max_right 2 m).trans hn))
  have hRank (n : ℕ) (hn : N ≤ n) : |α+β+1| ≤ (n : ℝ) := by linarith [hBoth n hn]
  have hCut (n : ℕ) (hn : N ≤ n) : d / (n : ℝ) ≤ Real.pi/2 := by
    have hp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hPos n hn)
    have hb : 2*d/Real.pi ≤ (n : ℝ) := by linarith [abs_nonneg (α+β+1), hBoth n hn]
    have hc := (div_le_iff₀ Real.pi_pos).mp hb
    apply (div_le_iff₀ hp).mpr
    linarith only [hc, mul_comm (n : ℝ) Real.pi]
  obtain ⟨A, B, hA, hB, hAnchors⟩ := exists_orthonormalClassicalJacobiEndpoint_bounds α β hα hβ d hd.le
  obtain ⟨CM, hCM, hMid⟩ := exists_szegoJacobiAngularInterior_bound hαsq hA hB
    (N := N) (P := orthonormalClassicalJacobi α β)
    (fun n _ => orthonormalClassicalJacobi_satisfiesJacobiDifferentialEquation α β n hα)
    hPos hRank hCut (fun n hn => hAnchors n (hLarge n hn))
  obtain ⟨CL, hCL, hL⟩ := exists_orthonormalClassicalJacobi_eval_leftWindow_bound α β hα hβ d hd.le
  obtain ⟨CR, hCR, hR⟩ := exists_orthonormalClassicalJacobi_eval_rightWindow_bound α β hα hβ d hd.le
  apply jacobiEndpointBound_of_angular_regions α β _ hd N hCM hCL hCR
  · exact fun n hn _ => hMid n hn
  · intro n _ hn θ hθ
    exact hL n hn θ (by simpa only [abs_of_nonneg hθ.1] using hθ.2)
  · intro n _ hn θ hθ
    have hReflect : 0 ≤ Real.pi-θ := sub_nonneg.mpr hθ.2
    have hWindow : |Real.pi-θ| ≤ d/(n : ℝ) := by rw [abs_of_nonneg hReflect]; linarith [hθ.1]
    have h := hR n hn (Real.pi-θ) hWindow
    simpa only [Real.cos_pi_sub, neg_neg] using h

/-- Golinskii's angular upper estimate for all real parameters in the
integrable Hua–Pickrell range, with the same weight as Qiu's intensity. -/
theorem huaPickrellGolinskiiAngularInput (s : ℝ) (hs : (-1/2 : ℝ) < s) :
    HuaPickrellGolinskiiAngularInput s := by
  obtain ⟨P, hP⟩ := exists_huaPickrellAngularOrthonormalSequence s hs
  refine ⟨P, hP, huaPickrellGolinskiiAngularUpperBound_of_classicalJacobi s hs P hP ?_ ?_⟩
  · exact orthonormalClassicalJacobi_endpointBound _ _ (by norm_num) (by linarith) (by norm_num)
  · exact orthonormalClassicalJacobi_endpointBound _ _ (by norm_num) (by linarith) (by norm_num)

end ISDE
