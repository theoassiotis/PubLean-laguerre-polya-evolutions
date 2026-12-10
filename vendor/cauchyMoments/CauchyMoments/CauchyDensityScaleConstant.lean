module
public import CauchyMoments.GammaRatioLimit
public import CauchyMoments.PseudoJacobiNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The actual finite squared-norm prefactor and its Gamma limit. -/

public section
noncomputable section
open Filter Topology
namespace CauchyMoments

@[expose] def cauchyDensityScaleConstant (s : ℝ) (N : ℕ) (hs : 0<s) : ℝ :=
  ((N+1:ℕ):ℝ)^(-2*s-1)/pseudoJacobiNorm (s+((N+1:ℕ):ℝ)) N (by push_cast; linarith)

@[expose] def cauchyDensityScaleLimit (s : ℝ) : ℝ :=
  Real.Gamma (s+1)/(Real.sqrt Real.pi*Real.Gamma (s+1/2)*Real.Gamma (2*s+2))

theorem cauchyDensityScaleConstant_eq_gamma (s : ℝ) (N : ℕ) (hs : 0<s) :
    cauchyDensityScaleConstant s N hs=
      (Real.Gamma (((N+1:ℕ):ℝ)+(2*s+1))/
        (Real.Gamma ((N+1:ℕ):ℝ)*((N+1:ℕ):ℝ)^(2*s+1)))*cauchyDensityScaleLimit s := by
  unfold cauchyDensityScaleConstant cauchyDensityScaleLimit
  rw [pseudoJacobiNorm_eq_gamma_expression _ _ _ (by push_cast; linarith),
    show s+((N+1:ℕ):ℝ)-(N:ℝ)-1/2=s+1/2 by push_cast; ring,
    show 2*(s+((N+1:ℕ):ℝ))-2*(N:ℝ)=2*s+2 by push_cast; ring,
    show s+((N+1:ℕ):ℝ)-(N:ℝ)=s+1 by push_cast; ring,
    show 2*(s+((N+1:ℕ):ℝ))-(N:ℝ)=((N+1:ℕ):ℝ)+(2*s+1) by push_cast; ring,
    show (N.factorial:ℝ)=Real.Gamma ((N+1:ℕ):ℝ) by rw [Nat.cast_add,Nat.cast_one,Real.Gamma_nat_eq_factorial],
    show -2*s-1= -(2*s+1) by ring,Real.rpow_neg (by positivity : (0:ℝ)≤((N+1:ℕ):ℝ))]
  have hM : ((N+1:ℕ):ℝ)^(2*s+1)≠0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h1 : Real.Gamma (s+1)≠0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : Real.Gamma (((N+1:ℕ):ℝ)+(2*s+1))≠0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp

theorem tendsto_cauchyDensityScaleConstant (s : ℝ) (hs : 0<s) :
    Tendsto (fun N : ℕ => cauchyDensityScaleConstant s N hs) atTop (𝓝 (cauchyDensityScaleLimit s)) := by
  have h := ((tendsto_realGamma_ratio (2*s+1) (by linarith)).comp (tendsto_add_atTop_nat 1)).mul_const
    (cauchyDensityScaleLimit s)
  rw [one_mul] at h
  apply h.congr'
  exact Eventually.of_forall (fun N => by
    dsimp only [Function.comp_apply]
    exact (cauchyDensityScaleConstant_eq_gamma s N hs).symm)

end CauchyMoments
end
