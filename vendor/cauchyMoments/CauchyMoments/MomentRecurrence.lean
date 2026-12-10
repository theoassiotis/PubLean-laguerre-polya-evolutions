/- Source equation (28) for the actual real eigenvalue-kernel moment. -/
module
public import CauchyMoments.RealMoment
public import CauchyMoments.EigenvalueMomentReal
public import CauchyMoments.PseudoJacobiProductODE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

public section
noncomputable section
open Polynomial MeasureTheory Set
namespace CauchyMoments

private theorem mellin_degree_integrable (A t : ℝ) (p : ℝ[X]) (d : ℕ)
    (hp : p.natDegree≤d) (ht : -1<t) (hAt : t+(d:ℝ)<2*A-1) :
    IntegrableOn (fun x : ℝ => x^t*p.eval x*cauchyWeight A x) (Ioi 0) := by
  apply integrableOn_cauchyMellinPolynomial A t p ht
  have hc : (p.natDegree:ℝ)≤d := by exact_mod_cast hp
  linarith

private theorem mellin_shift_twice (A t : ℝ) (p : ℝ[X]) (d : ℕ)
    (hd : 1≤d) (hp : p.natDegree≤d) (ht : 1<t)
    (hAt : t+(d:ℝ)<2*A-3) :
    cauchyMellinIntegral A t (pseudoJacobiShift (-2*A) (pseudoJacobiShift (-2*A) p)) =
      t*(t-1)*cauchyMellinIntegral A (t-2) p+
        2*(t+1)^2*cauchyMellinIntegral A t p+
        (t+2)*(t+3)*cauchyMellinIntegral A (t+2) p := by
  have hpd : (p.natDegree:ℝ)≤d := by exact_mod_cast hp
  have hshift := natDegree_pseudoJacobiShift_le (-2*A) p d hd hp
  have hsd : ((pseudoJacobiShift (-2*A) p).natDegree:ℝ)≤(d:ℝ)+1 := by exact_mod_cast hshift
  rw [cauchyMellinIntegral_pseudoJacobiShift A t (-2*A) _ (by linarith) (by linarith),
    cauchyMellinIntegral_pseudoJacobiShift A (t+1) (-2*A) p (by linarith) (by linarith),
    cauchyMellinIntegral_pseudoJacobiShift A (t-1) (-2*A) p (by linarith) (by linarith)]
  rw [show t+1+1=t+2 by ring, show t+1-1=t by ring,
    show t-1+1=t by ring, show t-1-1=t-2 by ring]
  ring

private theorem mellin_integrable_C_mul (A t c : ℝ) (p : ℝ[X])
    (hp : IntegrableOn (fun x : ℝ => x^t*p.eval x*cauchyWeight A x) (Ioi 0)) :
    IntegrableOn (fun x : ℝ => x^t*(C c*p).eval x*cauchyWeight A x) (Ioi 0) := by
  have hc : IntegrableOn (fun x : ℝ => c*(x^t*p.eval x*cauchyWeight A x)) (Ioi 0) :=
    hp.const_mul c
  exact hc.congr_fun (fun x _ => by simp only [eval_mul, eval_C]; ring) measurableSet_Ioi

/-- The product-polynomial Mellin recurrence, with every differential and
convergence premise supplied by the actual pseudo-Jacobi family. -/
theorem pseudoJacobiProductMellin_recurrence (s t : ℝ) (n : ℕ)
    (hs : 0<s) (ht : 1<t) (hst : t<2*s-2) :
    let A := s+((n+1:ℕ):ℝ)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    let u := p*q
    (t+3)*((t+2)^2-4*s^2)*cauchyMellinIntegral A (t+2) u+
      (t+2)*(2*(t+1)^2+4*((n:ℝ)+1)*((n:ℝ)+1+2*s))*cauchyMellinIntegral A t u+
      (t+2)*t*(t-1)*cauchyMellinIntegral A (t-2) u=0 := by
  let A := s+((n+1:ℕ):ℝ)
  let B := ((n:ℝ)+1)*((n:ℝ)+1+2*s)
  let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
  let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
  let u := p*q
  let W := diagonalWronskian p q
  let D := pseudoJacobiShift (-2*A) (pseudoJacobiShift (-2*A) u)
  have hp : p.natDegree=n := natDegree_pseudoJacobiPolynomial _ _ _
  have hq : q.natDegree=n+1 := natDegree_pseudoJacobiPolynomial _ _ _
  have hu : u.natDegree≤2*n+1 := by
    have he := natDegree_mul_le (p:=p) (q:=q)
    rw [hp,hq] at he
    exact he.trans (by omega)
  have hW : W.natDegree≤2*n := by
    have he := natDegree_polynomial_wronskian_le p q
    rw [hp,hq] at he
    dsimp [W,diagonalWronskian]
    rw [mul_comm q p.derivative]
    exact he.trans (by omega)
  have hd1 := natDegree_pseudoJacobiShift_le (-2*A) u (2*n+1) (by omega) hu
  have hd2 := natDegree_pseudoJacobiShift_le (-2*A) (pseudoJacobiShift (-2*A) u)
    (2*n+2) (by omega) (by simpa only [Nat.add_assoc] using hd1)
  have hD : D.natDegree≤2*n+3 := by exact hd2
  have hsig : (1+(X:ℝ[X])^2).natDegree=2 := by simp
  have hSW : ((1+X^2)*W : ℝ[X]).natDegree≤2*n+2 := by
    have hd := @natDegree_mul_le ℝ _ (1+X^2) W
    rw [hsig] at hd
    omega
  have hXSW : (X*((1+X^2)*W) : ℝ[X]).natDegree≤2*n+3 := by
    have hd := @natDegree_mul_le ℝ _ X ((1+X^2)*W)
    rw [natDegree_X] at hd
    omega
  have hX2u : (X^2*u : ℝ[X]).natDegree≤2*n+3 := by
    have hd := @natDegree_mul_le ℝ _ (X^2) u
    rw [natDegree_X_pow] at hd
    omega
  have hcap : t+((2*n+3:ℕ):ℝ)<2*A-1 := by
    dsimp [A]
    push_cast
    linarith
  have hiD := mellin_degree_integrable A t D (2*n+3) hD (by linarith) hcap
  have hiu := mellin_degree_integrable A t u (2*n+3) (by omega) (by linarith) hcap
  have hiX := mellin_degree_integrable A t (X^2*u) (2*n+3) hX2u (by linarith) hcap
  have hiW := mellin_degree_integrable A t (X*((1+X^2)*W)) (2*n+3) hXSW (by linarith) hcap
  have hiB := mellin_integrable_C_mul A t (4*B) u hiu
  have hiS := mellin_integrable_C_mul A t (4*s^2) (X^2*u) hiX
  have hiSW := mellin_integrable_C_mul A t (2*s) (X*((1+X^2)*W)) hiW
  have hiAdd : IntegrableOn (fun x : ℝ => x^t*(D+C (4*B)*u).eval x*cauchyWeight A x) (Ioi 0) := by
    simpa only [eval_add,mul_add,add_mul,Pi.add_apply] using hiD.fun_add hiB
  have hiSub : IntegrableOn (fun x : ℝ =>
      x^t*(D+C (4*B)*u-C (4*s^2)*(X^2*u)).eval x*cauchyWeight A x) (Ioi 0) := by
    simpa only [eval_sub,mul_sub,sub_mul,Pi.sub_apply] using hiAdd.fun_sub hiS
  have hode := pseudoJacobiProduct_delta_squared s n hs
  change D+4*(C B-C (s^2)*X^2)*u-C (2*s)*X*(1+X^2)*W=0 at hode
  have he : D+C (4*B)*u-C (4*s^2)*(X^2*u)-C (2*s)*(X*((1+X^2)*W))=0 := by
    convert hode using 1
    simp only [map_mul,map_ofNat]
    ring
  have hI := congrArg (cauchyMellinIntegral A t) he
  rw [cauchyMellinIntegral_sub A t _ _ hiSub hiSW,
    cauchyMellinIntegral_sub A t _ _ hiAdd hiS,
    cauchyMellinIntegral_add A t _ _ hiD hiB,
    cauchyMellinIntegral_C_mul,cauchyMellinIntegral_C_mul,cauchyMellinIntegral_C_mul,
    cauchyMellinIntegral_X_pow_mul,cauchyMellinIntegral_X_mul] at hI
  norm_num only [Nat.cast_ofNat] at hI
  have hzero : cauchyMellinIntegral A t 0=0 := by simp [cauchyMellinIntegral]
  rw [hzero] at hI
  have hdelta := mellin_shift_twice A t u (2*n+1) (by omega) hu ht (by
    dsimp [A]; push_cast; linarith)
  change cauchyMellinIntegral A t D=_ at hdelta
  rw [hdelta] at hI
  have hWI := pseudoJacobiWronskianMellin_identity s t n hs (by linarith) hst
  change (t+2)*cauchyMellinIntegral A (t+1) ((1+X^2)*W)=
    2*s*cauchyMellinIntegral A (t+2) u at hWI
  change (t+3)*((t+2)^2-4*s^2)*cauchyMellinIntegral A (t+2) u+
    (t+2)*(2*(t+1)^2+4*((n:ℝ)+1)*((n:ℝ)+1+2*s))*cauchyMellinIntegral A t u+
    (t+2)*t*(t-1)*cauchyMellinIntegral A (t-2) u=0
  dsimp only [B] at hI
  linear_combination (t+2)*hI+2*s*hWI

private theorem realMoment_productMellin (s k : ℝ) (n : ℕ)
    (hs : 0<s) (hk : -1/2<k) (hsk : k<s-1/2) :
    let A := s+((n+1:ℕ):ℝ)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    let h := pseudoJacobiNorm A n (by dsimp [A]; push_cast; linarith)
    (2*k+1)*pseudoJacobiRealKernelMomentIntegral s (n+1) hs k =
      (4*s/h)*cauchyMellinIntegral A (2*k+1) (p*q) := by
  dsimp only
  have h24 := pseudoJacobiKernelMoment_eq24 s k n hs hk hsk
  dsimp only at h24
  change pseudoJacobiRealKernelMomentIntegral s (n+1) hs k = _ at h24
  rw [h24]
  unfold cauchyMellinIntegral
  simp only [eval_mul]
  simp_rw [←mul_assoc]
  have hden : 2*k+1≠0 := by linarith
  field_simp [hden]

/-- Source equation (28) for the literal real whole-line kernel moment.
Every shifted exponent lies in the moment strip on the stated interval. -/
theorem pseudoJacobiRealKernelMomentIntegral_recurrence (s : ℝ) (N : ℕ)
    (hs : 0<s) (hs3 : 3<s) (k : ℝ) (hk : 1/2<k) (hsk : k<s-5/2) :
    (2*k+4)*(4*s^2-(2*k+3)^2)*pseudoJacobiRealKernelMomentIntegral s N hs (k+1) -
      2*(2*k+1)*(2*(N:ℝ)*((N:ℝ)+2*s)+(2*k+2)^2)*
        pseudoJacobiRealKernelMomentIntegral s N hs k -
      (2*k+1)*(2*k)*(2*k-1)*pseudoJacobiRealKernelMomentIntegral s N hs (k-1)=0 := by
  cases N with
  | zero =>
    have hK : pseudoJacobiKernelPolynomial s 0 hs=0 :=
      Finset.sum_eq_zero (fun j _ => Fin.elim0 j)
    have hQ (l : ℝ) : pseudoJacobiRealKernelMomentIntegral s 0 hs l=0 := by
      simp only [pseudoJacobiRealKernelMomentIntegral,pseudoJacobiKernelDensity,hK,
        eval_zero,zero_mul,mul_zero,integral_zero]
    rw [hQ,hQ,hQ]
    ring
  | succ n =>
    let A := s+((n+1:ℕ):ℝ)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    let u := p*q
    let h := pseudoJacobiNorm A n (by dsimp [A]; push_cast; linarith)
    let c := 4*s/h
    let Q := pseudoJacobiRealKernelMomentIntegral s (n+1) hs
    have hminus := realMoment_productMellin s (k-1) n hs (by linarith) (by linarith)
    have hmid := realMoment_productMellin s k n hs (by linarith) (by linarith)
    have hplus := realMoment_productMellin s (k+1) n hs (by linarith) (by linarith)
    change (2*(k-1)+1)*Q (k-1)=c*cauchyMellinIntegral A (2*(k-1)+1) u at hminus
    change (2*k+1)*Q k=c*cauchyMellinIntegral A (2*k+1) u at hmid
    change (2*(k+1)+1)*Q (k+1)=c*cauchyMellinIntegral A (2*(k+1)+1) u at hplus
    rw [show 2*(k-1)+1=2*k-1 by ring] at hminus
    rw [show 2*(k+1)+1=2*k+3 by ring] at hplus
    have hrec := pseudoJacobiProductMellin_recurrence s (2*k+1) n hs (by linarith) (by linarith)
    change (2*k+1+3)*((2*k+1+2)^2-4*s^2)*cauchyMellinIntegral A (2*k+1+2) u+
      (2*k+1+2)*(2*(2*k+1+1)^2+4*((n:ℝ)+1)*((n:ℝ)+1+2*s))*cauchyMellinIntegral A (2*k+1) u+
      (2*k+1+2)*(2*k+1)*(2*k+1-1)*cauchyMellinIntegral A (2*k+1-2) u=0 at hrec
    rw [show 2*k+1+2=2*k+3 by ring,show 2*k+1-2=2*k-1 by ring] at hrec
    have hraw : (2*k+3)*((2*k+4)*(4*s^2-(2*k+3)^2)*Q (k+1)-
        2*(2*k+1)*(2*((n:ℝ)+1)*((n:ℝ)+1+2*s)+(2*k+2)^2)*Q k-
        (2*k+1)*(2*k)*(2*k-1)*Q (k-1))=0 := by
      linear_combination -c*hrec+
        (2*k+4)*(4*s^2-(2*k+3)^2)*hplus-
        2*(2*k+3)*(2*((n:ℝ)+1)*((n:ℝ)+1+2*s)+(2*k+2)^2)*hmid-
        (2*k+3)*(2*k+1)*(2*k)*hminus
    have hnonzero : 2*k+3≠0 := by linarith
    have he := (mul_eq_zero.mp hraw).resolve_left hnonzero
    simpa only [Q,Nat.cast_succ] using he

/-- Equation (28) for the strip-restricted, literal eigenvalue-ensemble
moment at a real exponent. The three strip proofs are supplied internally. -/
theorem cauchyEigenvalueMoment_recurrence (s : ℝ) (N : ℕ)
    (hs : 0<s) (hs3 : 3<s) (k : ℝ) (hk : 1/2<k) (hsk : k<s-5/2) :
    (2*(k:ℂ)+4)*(4*(s:ℂ)^2-(2*(k:ℂ)+3)^2)*
        cauchyEigenvalueMoment s N hs ((k+1:ℝ):ℂ)
          (by simp only [Complex.ofReal_re]; linarith)
          (by simp only [Complex.ofReal_re]; linarith) -
      2*(2*(k:ℂ)+1)*(2*(N:ℂ)*((N:ℂ)+2*(s:ℂ))+(2*(k:ℂ)+2)^2)*
        cauchyEigenvalueMoment s N hs (k:ℂ)
          (by simp only [Complex.ofReal_re]; linarith)
          (by simp only [Complex.ofReal_re]; linarith) -
      (2*(k:ℂ)+1)*(2*(k:ℂ))*(2*(k:ℂ)-1)*
        cauchyEigenvalueMoment s N hs ((k-1:ℝ):ℂ)
          (by simp only [Complex.ofReal_re]; linarith)
          (by simp only [Complex.ofReal_re]; linarith)=0 := by
  rw [cauchyEigenvalueMoment_ofReal s N hs (k+1) (by linarith) (by linarith),
    cauchyEigenvalueMoment_ofReal s N hs k (by linarith) (by linarith),
    cauchyEigenvalueMoment_ofReal s N hs (k-1) (by linarith) (by linarith)]
  exact_mod_cast pseudoJacobiRealKernelMomentIntegral_recurrence s N hs hs3 k hk hsk

end CauchyMoments
end
