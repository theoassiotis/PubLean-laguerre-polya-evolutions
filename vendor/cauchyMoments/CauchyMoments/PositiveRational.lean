/- Rational functions of a strictly positive real parameter. -/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
noncomputable section
open Polynomial
namespace CauchyMoments

abbrev PositiveParameter := {s : ℝ // 0<s}

/-- A rational function whose chosen denominator has no pole on the
strictly positive real parameters. -/
@[expose] def RationalOnPositive (f : PositiveParameter → ℝ) : Prop :=
  ∃ p q : ℝ[X], (∀ s : PositiveParameter, q.eval s.val≠0) ∧
    ∀ s : PositiveParameter, f s=p.eval s.val/q.eval s.val

namespace RationalOnPositive
variable {f g : PositiveParameter → ℝ}

theorem const (c : ℝ) : RationalOnPositive (fun _ => c) := by
  refine ⟨C c,1,?_,?_⟩ <;> simp

theorem parameter : RationalOnPositive (fun s : PositiveParameter => s.val) := by
  refine ⟨X,1,?_,?_⟩ <;> simp

theorem add (hf : RationalOnPositive f) (hg : RationalOnPositive g) :
    RationalOnPositive (fun s => f s+g s) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  obtain ⟨r,t,ht,hg⟩ := hg
  refine ⟨p*t+r*q,q*t,?_,?_⟩
  · intro s
    exact (by simpa only [eval_mul] using mul_ne_zero (hq s) (ht s))
  · intro s
    dsimp only
    rw [hf s,hg s]
    simp only [eval_add,eval_mul]
    field_simp [hq s,ht s]

theorem neg (hf : RationalOnPositive f) : RationalOnPositive (fun s => -f s) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  refine ⟨-p,q,hq,?_⟩
  intro s
  dsimp only
  rw [hf s,eval_neg,neg_div]

theorem sub (hf : RationalOnPositive f) (hg : RationalOnPositive g) :
    RationalOnPositive (fun s => f s-g s) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : RationalOnPositive f) (hg : RationalOnPositive g) :
    RationalOnPositive (fun s => f s*g s) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  obtain ⟨r,t,ht,hg⟩ := hg
  refine ⟨p*r,q*t,?_,?_⟩
  · intro s
    simpa only [eval_mul] using mul_ne_zero (hq s) (ht s)
  · intro s
    dsimp only
    rw [hf s,hg s]
    simp only [eval_mul,mul_div_mul_comm]

theorem inv (hf : RationalOnPositive f) (hne : ∀ s, f s≠0) :
    RationalOnPositive (fun s => (f s)⁻¹) := by
  obtain ⟨p,q,hq,hf⟩ := hf
  have hp (s : PositiveParameter) : p.eval s.val≠0 := by
    intro hp0
    apply hne s
    rw [hf s,hp0,zero_div]
  refine ⟨q,p,hp,?_⟩
  intro s
  dsimp only
  rw [hf s,inv_div]

theorem div (hf : RationalOnPositive f) (hg : RationalOnPositive g)
    (hne : ∀ s, g s≠0) : RationalOnPositive (fun s => f s/g s) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hne)

theorem pow (hf : RationalOnPositive f) (n : ℕ) :
    RationalOnPositive (fun s => (f s)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem const_mul (c : ℝ) (hf : RationalOnPositive f) :
    RationalOnPositive (fun s => c*f s) := (const c).mul hf

theorem mul_const (hf : RationalOnPositive f) (c : ℝ) :
    RationalOnPositive (fun s => f s*c) := hf.mul (const c)

theorem finset_sum {ι : Type*} (t : Finset ι) (F : ι → PositiveParameter → ℝ)
    (hF : ∀ i ∈ t, RationalOnPositive (F i)) :
    RationalOnPositive (fun s => ∑ i ∈ t, F i s) := by
  classical
  revert hF
  induction t using Finset.induction_on with
  | empty => intro _; simpa only [Finset.sum_empty] using const 0
  | @insert a t ha ih =>
    intro hF
    have htail := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hhead := hF a (Finset.mem_insert_self a t)
    simpa only [Finset.sum_insert ha] using hhead.add htail

theorem finset_prod {ι : Type*} (t : Finset ι) (F : ι → PositiveParameter → ℝ)
    (hF : ∀ i ∈ t, RationalOnPositive (F i)) :
    RationalOnPositive (fun s => ∏ i ∈ t, F i s) := by
  classical
  revert hF
  induction t using Finset.induction_on with
  | empty => intro _; simpa only [Finset.prod_empty] using const 1
  | @insert a t ha ih =>
    intro hF
    have htail := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hhead := hF a (Finset.mem_insert_self a t)
    simpa only [Finset.prod_insert ha] using hhead.mul htail

theorem polynomial_eval (p : ℝ[X]) (hf : RationalOnPositive f) :
    RationalOnPositive (fun s => p.eval (f s)) := by
  have h := finset_sum (Finset.range (p.natDegree+1))
    (fun d s => p.coeff d*(f s)^d) (fun d _ => (hf.pow d).const_mul (p.coeff d))
  have he (s : PositiveParameter) : p.eval (f s)=
      ∑ d ∈ Finset.range (p.natDegree+1), p.coeff d*(f s)^d := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  simpa only [←he] using h

theorem polynomial_eval_affine (p : ℝ[X]) (a b : ℝ) :
    RationalOnPositive (fun s : PositiveParameter => p.eval (a*s.val+b)) :=
  polynomial_eval p ((parameter.const_mul a).add (const b))

/-- Agreement on the positive tail forces equality everywhere on the
positive parameter domain. -/
theorem eq_of_eq_on_gt_three (hf : RationalOnPositive f) (hg : RationalOnPositive g)
    (heq : ∀ s : PositiveParameter, 3<s.val → f s=g s) : f=g := by
  obtain ⟨p,q,hq,hf⟩ := hf
  obtain ⟨r,t,ht,hg⟩ := hg
  have hpoly : p*t=r*q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (3:ℝ)).mono
    intro x hx
    let s : PositiveParameter := ⟨x,lt_trans (by norm_num) hx⟩
    have he := heq s hx
    rw [hf s,hg s] at he
    have hc := (div_eq_div_iff (hq s) (ht s)).mp he
    change (p*t).eval x=(r*q).eval x
    simpa only [eval_mul] using hc
  funext s
  rw [hf s,hg s]
  apply (div_eq_div_iff (hq s) (ht s)).mpr
  simpa only [eval_mul] using congrArg (Polynomial.eval s.val) hpoly

theorem eq_of_eq_above_three (hf : RationalOnPositive f) (hg : RationalOnPositive g)
    (heq : ∀ s : PositiveParameter, 3<s.val → f s=g s) : ∀ s, f s=g s :=
  congrFun (hf.eq_of_eq_on_gt_three hg heq)

theorem eq_zero_of_eq_zero_on_gt_three (hf : RationalOnPositive f)
    (heq : ∀ s : PositiveParameter, 3<s.val → f s=0) : f=fun _ => 0 :=
  hf.eq_of_eq_on_gt_three (const 0) heq

end RationalOnPositive

/-- Coefficientwise rationality of a polynomial family on positive real
parameters. Each coefficient has a completed rational representation. -/
@[expose] def RationalPolynomialOnPositive (P : PositiveParameter → ℝ[X]) : Prop :=
  ∀ d : ℕ, RationalOnPositive (fun s => (P s).coeff d)

namespace RationalPolynomialOnPositive
variable {P Q : PositiveParameter → ℝ[X]} {f : PositiveParameter → ℝ}

theorem const (p : ℝ[X]) : RationalPolynomialOnPositive (fun _ => p) := by
  intro d
  exact RationalOnPositive.const (p.coeff d)

theorem C (hf : RationalOnPositive f) : RationalPolynomialOnPositive (fun s => Polynomial.C (f s)) := by
  intro d
  by_cases hd : d=0
  · simpa only [coeff_C,hd,ite_true] using hf
  · simpa only [coeff_C,hd,ite_false] using RationalOnPositive.const 0

theorem X : RationalPolynomialOnPositive (fun _ => (Polynomial.X : ℝ[X])) := const _

theorem add (hP : RationalPolynomialOnPositive P) (hQ : RationalPolynomialOnPositive Q) :
    RationalPolynomialOnPositive (fun s => P s+Q s) := by
  intro d
  simpa only [coeff_add] using (hP d).add (hQ d)

theorem neg (hP : RationalPolynomialOnPositive P) :
    RationalPolynomialOnPositive (fun s => -P s) := by
  intro d
  simpa only [coeff_neg] using (hP d).neg

theorem sub (hP : RationalPolynomialOnPositive P) (hQ : RationalPolynomialOnPositive Q) :
    RationalPolynomialOnPositive (fun s => P s-Q s) := by
  intro d
  simpa only [coeff_sub] using (hP d).sub (hQ d)

theorem mul (hP : RationalPolynomialOnPositive P) (hQ : RationalPolynomialOnPositive Q) :
    RationalPolynomialOnPositive (fun s => P s*Q s) := by
  intro d
  have h := RationalOnPositive.finset_sum (Finset.antidiagonal d)
    (fun v s => (P s).coeff v.1*(Q s).coeff v.2)
    (fun v _ => (hP v.1).mul (hQ v.2))
  simpa only [coeff_mul] using h

theorem pow (hP : RationalPolynomialOnPositive P) (n : ℕ) :
    RationalPolynomialOnPositive (fun s => (P s)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hP

theorem C_mul (hf : RationalOnPositive f) (hP : RationalPolynomialOnPositive P) :
    RationalPolynomialOnPositive (fun s => Polynomial.C (f s)*P s) := (C hf).mul hP

theorem mul_C (hP : RationalPolynomialOnPositive P) (hf : RationalOnPositive f) :
    RationalPolynomialOnPositive (fun s => P s*Polynomial.C (f s)) := hP.mul (C hf)

theorem smul (hf : RationalOnPositive f) (hP : RationalPolynomialOnPositive P) :
    RationalPolynomialOnPositive (fun s => f s • P s) := by
  intro d
  simpa only [coeff_smul,smul_eq_mul] using hf.mul (hP d)

theorem finset_sum {ι : Type*} (t : Finset ι) (F : ι → PositiveParameter → ℝ[X])
    (hF : ∀ i ∈ t, RationalPolynomialOnPositive (F i)) :
    RationalPolynomialOnPositive (fun s => ∑ i ∈ t, F i s) := by
  intro d
  simpa only [finsetSum_coeff] using RationalOnPositive.finset_sum t
    (fun i s => (F i s).coeff d) (fun i hi => hF i hi d)

theorem finset_prod {ι : Type*} (t : Finset ι) (F : ι → PositiveParameter → ℝ[X])
    (hF : ∀ i ∈ t, RationalPolynomialOnPositive (F i)) :
    RationalPolynomialOnPositive (fun s => ∏ i ∈ t, F i s) := by
  classical
  revert hF
  induction t using Finset.induction_on with
  | empty => intro _; simpa only [Finset.prod_empty] using const 1
  | @insert a t ha ih =>
    intro hF
    have htail := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hhead := hF a (Finset.mem_insert_self a t)
    simpa only [Finset.prod_insert ha] using hhead.mul htail

/-- Contracting exponents selects existing rational coefficient functions. -/
theorem contract (hP : RationalPolynomialOnPositive P) (n : ℕ) (hn : n≠0) :
    RationalPolynomialOnPositive (fun s => (P s).contract n) := by
  intro d
  simpa only [coeff_contract hn] using hP (d*n)

/-- Composition with one fixed outer polynomial is a finite polynomial
expression in the varying inner family. -/
theorem comp_left (p : ℝ[X]) (hQ : RationalPolynomialOnPositive Q) :
    RationalPolynomialOnPositive (fun s => p.comp (Q s)) := by
  have h := finset_sum (Finset.range (p.natDegree+1))
    (fun d s => Polynomial.C (p.coeff d)*(Q s)^d)
    (fun d _ => (const (Polynomial.C (p.coeff d))).mul (hQ.pow d))
  have he (s : PositiveParameter) : p.comp (Q s)=
      ∑ d ∈ Finset.range (p.natDegree+1), Polynomial.C (p.coeff d)*(Q s)^d := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp]
  simpa only [←he] using h

/-- Equality of rational polynomial families continues from `s > 3` to
all strictly positive parameters, coefficient by coefficient. -/
theorem eq_of_eq_on_gt_three (hP : RationalPolynomialOnPositive P)
    (hQ : RationalPolynomialOnPositive Q)
    (heq : ∀ s : PositiveParameter, 3<s.val → P s=Q s) : P=Q := by
  funext s
  ext d
  have hcoeff : (fun t : PositiveParameter => (P t).coeff d)=
      (fun t : PositiveParameter => (Q t).coeff d) :=
    (hP d).eq_of_eq_on_gt_three (hQ d) (fun t ht => congrArg (fun p : ℝ[X] => p.coeff d) (heq t ht))
  exact congrFun hcoeff s

theorem eq_of_eq_above_three (hP : RationalPolynomialOnPositive P)
    (hQ : RationalPolynomialOnPositive Q)
    (heq : ∀ s : PositiveParameter, 3<s.val → P s=Q s) : ∀ s, P s=Q s :=
  congrFun (hP.eq_of_eq_on_gt_three hQ heq)

end RationalPolynomialOnPositive
end CauchyMoments
end
