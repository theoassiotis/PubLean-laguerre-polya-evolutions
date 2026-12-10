module
public import CauchyMoments.CayleyMatrix
public import CauchyMoments.PhaseMobius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The actual one-coordinate phase action in Cayley coordinates

With u=c+it and d=c-ta, the actual Hermitian border transformation has
new diagonal (t+ca)/d, lower-left column conjugate(u)z/d, and tail
B+(t/d)zz*. On d≠0 the literal matrix factors prove that its Cayley image
is diag(u²,I) times the original image. Actual determinant identities give
det(I+H_new²).re*d²=det(I+H²).re. The rational formulas are used only on
the genuine denominator chart when claiming this action.
-/

public section
noncomputable section
open Matrix
namespace CauchyMoments

@[expose] def phaseScalar (c t : ℝ) : ℂ := (c:ℂ)+Complex.I*(t:ℂ)

theorem phaseScalar_normSq (c t : ℝ) (hc : c^2+t^2=1) : Complex.normSq (phaseScalar c t)=1 := by
  simpa only [phaseScalar,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,mul_zero,zero_sub,add_zero,zero_add,sub_zero,pow_two] using hc

theorem phaseScalar_star_mul (c t : ℝ) (hc : c^2+t^2=1) :
    star (phaseScalar c t)*phaseScalar c t=1 := by
  change (starRingEnd ℂ) (phaseScalar c t)*phaseScalar c t=1
  rw [←Complex.normSq_eq_conj_mul_self,phaseScalar_normSq c t hc]
  rfl

theorem phaseScalar_mul_star (c t : ℝ) (hc : c^2+t^2=1) :
    phaseScalar c t*star (phaseScalar c t)=1 := by
  rw [mul_comm,phaseScalar_star_mul c t hc]

theorem phaseScalar_plus_factor (c t a : ℝ) (hc : c^2+t^2=1) (hd : c-t*a≠0) :
    (Complex.I+(phaseMobius c t a:ℂ))*phaseScalar c t*((c-t*a:ℝ):ℂ)=Complex.I+(a:ℂ) := by
  have hdC : ((c-t*a:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd
  have hcC : (c:ℂ)^2+(t:ℂ)^2=1 := by exact_mod_cast hc
  unfold phaseMobius phaseScalar
  push_cast at hdC ⊢
  field_simp
  linear_combination (norm := (ring_nf; norm_num [Complex.I_sq]))
    (Complex.I+(a:ℂ))*hcC

theorem phaseScalar_minus_factor (c t a : ℝ) (hd : c-t*a≠0) :
    (Complex.I-(phaseMobius c t a:ℂ))*phaseScalar c t*((c-t*a:ℝ):ℂ)=
      phaseScalar c t^2*(Complex.I-(a:ℂ)) := by
  have hdC : ((c-t*a:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd
  unfold phaseMobius phaseScalar
  push_cast at hdC ⊢
  field_simp
  ring_nf
  norm_num [Complex.I_sq]
  all_goals ring

theorem phaseScalar_plus_row (c t a : ℝ) (hc : c^2+t^2=1) (hd : c-t*a≠0) :
    (-phaseScalar c t*(t:ℂ))*(Complex.I+(phaseMobius c t a:ℂ))+
      phaseScalar c t/((c-t*a:ℝ):ℂ)=1 := by
  have hdC : ((c-t*a:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd
  have hcC : (c:ℂ)^2+(t:ℂ)^2=1 := by exact_mod_cast hc
  unfold phaseMobius phaseScalar
  push_cast at hdC ⊢
  field_simp
  linear_combination (norm := (ring_nf; norm_num [Complex.I_sq]))
    (-((t:ℂ)*((a:ℂ)+Complex.I)))*hcC

theorem phaseScalar_minus_row (c t a : ℝ) (hc : c^2+t^2=1) (hd : c-t*a≠0) :
    (-phaseScalar c t*(t:ℂ))*(Complex.I-(phaseMobius c t a:ℂ))-
      phaseScalar c t/((c-t*a:ℝ):ℂ)=-phaseScalar c t^2 := by
  have hdC : ((c-t*a:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd
  have hcC : (c:ℂ)^2+(t:ℂ)^2=1 := by exact_mod_cast hc
  unfold phaseMobius phaseScalar
  push_cast at hdC ⊢
  field_simp
  linear_combination (norm := ring_nf)
    ((c:ℂ)+Complex.I*(t:ℂ))*hcC

@[expose] def hermitianRankOne {n : ℕ} (z : Fin n → ℂ) : HermitianMatrix n :=
  ⟨Matrix.vecMulVec z (star z),by
    change (Matrix.vecMulVec z (star z)).conjTranspose=Matrix.vecMulVec z (star z)
    rw [Matrix.conjTranspose_vecMulVec,star_star]⟩

@[expose] def phaseHermitianBorder {n : ℕ} (c t : ℝ) (B : HermitianMatrix n) (a : ℝ)
    (z : Fin n → ℂ) : HermitianMatrix (n+1) :=
  hermitianBorder (B+(t/(c-t*a)) • hermitianRankOne z) (phaseMobius c t a)
    (fun i => (star (phaseScalar c t)/((c-t*a:ℝ):ℂ))*z i)

@[expose] def phaseDenominatorMatrix {n : ℕ} (c t a : ℝ) (z : Fin n → ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j => Fin.cases
    (Fin.cases (phaseScalar c t*((c-t*a:ℝ):ℂ))
      (fun j => -phaseScalar c t*(t:ℂ)*star (z j)) j)
    (fun i => Fin.cases 0 (fun j => (1:Matrix (Fin n) (Fin n) ℂ) i j) j) i

@[expose] def phaseDiagonalMatrix (n : ℕ) (c t : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.diagonal (Fin.cons (phaseScalar c t^2) (fun _ => 1))

theorem phaseHermitianBorder_plus_factor {n : ℕ} (c t : ℝ) (hc : c^2+t^2=1)
    (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) (hd : c-t*a≠0) :
    (Complex.I • 1+(phaseHermitianBorder c t B a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ))*
      phaseDenominatorMatrix c t a z=
        Complex.I • 1+(hermitianBorder B a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Matrix.mul_apply,Fin.sum_univ_succ,phaseDenominatorMatrix,phaseHermitianBorder,
        Matrix.smul_apply]
      simpa only [Complex.ofReal_sub,Complex.ofReal_mul,mul_assoc] using
        phaseScalar_plus_factor c t a hc hd
    · simp [Matrix.mul_apply,Fin.sum_univ_succ,phaseDenominatorMatrix,phaseHermitianBorder,
        Matrix.smul_apply,Matrix.one_apply]
      have hr := phaseScalar_plus_row c t a hc hd
      push_cast at hr
      linear_combination ((starRingEnd ℂ) (z j))*hr
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Matrix.mul_apply,Fin.sum_univ_succ,phaseDenominatorMatrix,phaseHermitianBorder,
        Matrix.smul_apply,Matrix.one_apply]
      have hunit := phaseScalar_star_mul c t hc
      change (starRingEnd ℂ) (phaseScalar c t)*phaseScalar c t=1 at hunit
      have hdC : (c:ℂ)-(t:ℂ)*(a:ℂ)≠0 := by exact_mod_cast hd
      field_simp
      linear_combination (z i)*hunit
    · simp [Matrix.mul_apply,Fin.sum_univ_succ,phaseDenominatorMatrix,phaseHermitianBorder,
        Matrix.smul_apply,Matrix.one_apply,hermitianRankOne,Matrix.vecMulVec]
      have hunit := phaseScalar_star_mul c t hc
      change (starRingEnd ℂ) (phaseScalar c t)*phaseScalar c t=1 at hunit
      linear_combination (-((t:ℂ)/((c:ℂ)-(t:ℂ)*(a:ℂ)))*z i*((starRingEnd ℂ) (z j)))*hunit

theorem phaseHermitianBorder_minus_factor {n : ℕ} (c t : ℝ) (hc : c^2+t^2=1)
    (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) (hd : c-t*a≠0) :
    (Complex.I • 1-(phaseHermitianBorder c t B a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ))*
      phaseDenominatorMatrix c t a z=
        phaseDiagonalMatrix n c t*
          (Complex.I • 1-(hermitianBorder B a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Matrix.mul_apply,Fin.sum_univ_succ,phaseDenominatorMatrix,phaseHermitianBorder,
        phaseDiagonalMatrix,Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply]
      simpa only [Complex.ofReal_sub,Complex.ofReal_mul,mul_assoc] using phaseScalar_minus_factor c t a hd
    · simp [Matrix.mul_apply,Fin.sum_univ_succ,phaseDenominatorMatrix,phaseHermitianBorder,
        phaseDiagonalMatrix,Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply]
      have h0 : ¬(0:Fin (n+1))=j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [ite_eq_right h0]
      have hr := phaseScalar_minus_row c t a hc hd
      push_cast at hr
      linear_combination ((starRingEnd ℂ) (z j))*hr
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Matrix.mul_apply,Fin.sum_univ_succ,phaseDenominatorMatrix,phaseHermitianBorder,
        phaseDiagonalMatrix,Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply]
      have hunit := phaseScalar_star_mul c t hc
      change (starRingEnd ℂ) (phaseScalar c t)*phaseScalar c t=1 at hunit
      have hdC : (c:ℂ)-(t:ℂ)*(a:ℂ)≠0 := by exact_mod_cast hd
      field_simp
      linear_combination (z i)*hunit
    · simp [Matrix.mul_apply,Fin.sum_univ_succ,phaseDenominatorMatrix,phaseHermitianBorder,
        phaseDiagonalMatrix,Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply,
        hermitianRankOne,Matrix.vecMulVec]
      have hunit := phaseScalar_star_mul c t hc
      change (starRingEnd ℂ) (phaseScalar c t)*phaseScalar c t=1 at hunit
      linear_combination (((t:ℂ)/((c:ℂ)-(t:ℂ)*(a:ℂ)))*z i*((starRingEnd ℂ) (z j)))*hunit

theorem det_phaseDenominatorMatrix {n : ℕ} (c t a : ℝ) (z : Fin n → ℂ) :
    Matrix.det (phaseDenominatorMatrix c t a z)=phaseScalar c t*((c-t*a:ℝ):ℂ) := by
  have hminor : (phaseDenominatorMatrix c t a z).submatrix Fin.succ Fin.succ=1 := by
    ext i j
    rfl
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,hminor,Matrix.det_one,mul_one]
  simp [phaseDenominatorMatrix]

theorem phaseDiagonalMatrix_mem_unitary (n : ℕ) (c t : ℝ) (hc : c^2+t^2=1) :
    phaseDiagonalMatrix n c t ∈ unitary (Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := by
  rw [phaseDiagonalMatrix,Matrix.diagonal_mem_unitary,Pi.mem_unitary_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change phaseScalar c t^2 ∈ unitary ℂ
    exact (unitary ℂ).pow_mem ⟨phaseScalar_star_mul c t hc,phaseScalar_mul_star c t hc⟩ 2
  · change (1:ℂ) ∈ unitary ℂ
    exact (unitary ℂ).one_mem

@[expose] def phaseUnitary (n : ℕ) (c t : ℝ) (hc : c^2+t^2=1) :
    Matrix.unitaryGroup (Fin (n+1)) ℂ :=
  ⟨phaseDiagonalMatrix n c t,phaseDiagonalMatrix_mem_unitary n c t hc⟩

theorem hermitianCayleyMatrix_mul_denominator {N : ℕ} (H : HermitianMatrix N) :
    hermitianCayleyMatrix H*(Complex.I • 1+(H:Matrix (Fin N) (Fin N) ℂ))=
      Complex.I • 1-(H:Matrix (Fin N) (Fin N) ℂ) := by
  rw [hermitianCayleyMatrix,mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cayleyDenominator H)),mul_one]

theorem hermitianCayleyMatrix_phaseHermitianBorder {n : ℕ} (c t : ℝ) (hc : c^2+t^2=1)
    (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) (hd : c-t*a≠0) :
    hermitianCayleyMatrix (phaseHermitianBorder c t B a z)=
      phaseDiagonalMatrix n c t*hermitianCayleyMatrix (hermitianBorder B a z) := by
  apply (isUnit_cayleyDenominator (hermitianBorder B a z)).mul_left_inj.mp
  calc
    _ = hermitianCayleyMatrix (phaseHermitianBorder c t B a z)*
        ((Complex.I • 1+(phaseHermitianBorder c t B a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ))*
          phaseDenominatorMatrix c t a z) := by rw [phaseHermitianBorder_plus_factor c t hc B a z hd]
    _ = (Complex.I • 1-(phaseHermitianBorder c t B a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ))*
        phaseDenominatorMatrix c t a z := by rw [←mul_assoc,hermitianCayleyMatrix_mul_denominator]
    _ = phaseDiagonalMatrix n c t*(Complex.I • 1-(hermitianBorder B a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) :=
      phaseHermitianBorder_minus_factor c t hc B a z hd
    _ = _ := by rw [mul_assoc,hermitianCayleyMatrix_mul_denominator]

theorem hermitianCayley_phaseHermitianBorder {n : ℕ} (c t : ℝ) (hc : c^2+t^2=1)
    (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) (hd : c-t*a≠0) :
    hermitianCayley (phaseHermitianBorder c t B a z)=
      phaseUnitary n c t hc*hermitianCayley (hermitianBorder B a z) := by
  apply Subtype.ext
  exact hermitianCayleyMatrix_phaseHermitianBorder c t hc B a z hd

theorem normSq_det_cayleyDenominator {N : ℕ} (H : HermitianMatrix N) :
    Complex.normSq (Matrix.det (Complex.I • 1+(H:Matrix (Fin N) (Fin N) ℂ)))=
      (Matrix.det (1+(H:Matrix (Fin N) (Fin N) ℂ)^2)).re := by
  rw [cayleyDenominator_eq_cfc,det_hermitianComplexCFC,
    det_one_add_sq_of_isHermitian _ H.isHermitian,Complex.ofReal_re,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem det_one_add_sq_phaseHermitianBorder_mul {n : ℕ} (c t : ℝ) (hc : c^2+t^2=1)
    (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) (hd : c-t*a≠0) :
    (Matrix.det (1+(phaseHermitianBorder c t B a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)^2)).re*(c-t*a)^2=
      (Matrix.det (1+(hermitianBorder B a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)^2)).re := by
  have he := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => Complex.normSq (Matrix.det A))
    (phaseHermitianBorder_plus_factor c t hc B a z hd)
  rw [Matrix.det_mul,map_mul,normSq_det_cayleyDenominator,normSq_det_cayleyDenominator,
    det_phaseDenominatorMatrix,map_mul,phaseScalar_normSq c t hc,one_mul] at he
  simpa only [Complex.normSq_ofReal,pow_two] using he

end CauchyMoments
end
