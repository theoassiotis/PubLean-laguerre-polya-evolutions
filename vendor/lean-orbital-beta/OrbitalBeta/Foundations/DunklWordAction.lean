module

public import OrbitalBeta.Foundations.AnalyticDunklGermAlgebra
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! A literal pointwise ordered-word interpretation of polynomial Dunkl
operators. Raw functions are NOT equipped with an assumed linear or commuting
operator algebra. On actual analytic germs, the interpretation agrees with
the proved commuting polynomial action. -/
@[expose] public section
noncomputable section
open Filter MvPolynomial
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The head operator acts outside the tail: [i,j] means D_i(D_j f). -/
def dunklAnalyticWord (κ : ℝ) (w : List σ) (f : (σ → ℂ) → ℂ) : (σ → ℂ) → ℂ :=
  w.foldr (fun i g => dunklAnalytic κ i g) f

@[simp] theorem dunklAnalyticWord_nil (κ : ℝ) (f : (σ → ℂ) → ℂ) :
    dunklAnalyticWord κ [] f = f := rfl

@[simp] theorem dunklAnalyticWord_cons (κ : ℝ) (i : σ) (w : List σ)
    (f : (σ → ℂ) → ℂ) :
    dunklAnalyticWord κ (i::w) f = dunklAnalytic κ i (dunklAnalyticWord κ w f) := rfl

theorem dunklAnalyticWord_append (κ : ℝ) (w v : List σ) (f : (σ → ℂ) → ℂ) :
    dunklAnalyticWord κ (w++v) f = dunklAnalyticWord κ w (dunklAnalyticWord κ v f) := by
  exact List.foldr_append

/-- The commutative polynomial represented by an explicit ordered word. -/
def dunklWordMonomial (w : List σ) : MvPolynomial σ ℂ := (w.map (fun i => X i)).prod

omit [Fintype σ] [DecidableEq σ] in
@[simp] theorem dunklWordMonomial_nil : dunklWordMonomial ([] : List σ) = 1 := rfl

omit [Fintype σ] [DecidableEq σ] in
@[simp] theorem dunklWordMonomial_cons (i : σ) (w : List σ) :
    dunklWordMonomial (i::w) = X i*dunklWordMonomial w := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem dunklWordMonomial_append (w v : List σ) :
    dunklWordMonomial (w++v) = dunklWordMonomial w*dunklWordMonomial v := by
  simp [dunklWordMonomial]

omit [Fintype σ] [DecidableEq σ] in
@[simp] theorem dunklWordMonomial_replicate (n : ℕ) (i : σ) :
    dunklWordMonomial (List.replicate n i) = (X i : MvPolynomial σ ℂ)^n := by
  simp [dunklWordMonomial]

omit [Fintype σ] [DecidableEq σ] in
theorem eval_dunklWordMonomial (a : σ → ℂ) (w : List σ) :
    eval a (dunklWordMonomial w) = (w.map a).prod := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih]

/-- Analyticity at zero is preserved through every actual ordered word. -/
theorem analyticAt_dunklAnalyticWord (κ : ℝ) (w : List σ)
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dunklAnalyticWord κ w f) 0 := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact analyticAt_dunklAnalytic κ i ih

/-- Actual analytic word germs agree with the genuine polynomial germ action. -/
theorem analyticGermOfFunction_dunklAnalyticWord (κ : ℝ) (w : List σ)
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    analyticGermOfFunction (analyticAt_dunklAnalyticWord κ w hf) =
      analyticDunklGermAction κ (dunklWordMonomial w) (analyticGermOfFunction hf) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [dunklWordMonomial_cons, analyticDunklGermAction_mul_apply,
      analyticDunklGermAction_X_apply, ← ih]
    rfl

theorem dunklAnalyticWord_germ (κ : ℝ) (w : List σ)
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    (dunklAnalyticWord κ w f : Germ (𝓝 (0 : σ → ℂ)) ℂ) =
      (analyticDunklGermAction κ (dunklWordMonomial w) (analyticGermOfFunction hf) :
        Germ (𝓝 (0 : σ → ℂ)) ℂ) :=
  congrArg (fun g : analyticGermSubmodule (σ := σ) => (g : Germ (𝓝 (0 : σ → ℂ)) ℂ))
    (analyticGermOfFunction_dunklAnalyticWord κ w hf)

/-- An explicit finite word from the actual support enumeration and exponent
multiplicities. Its representing polynomial is proved below before use in P(D). -/
def dunklMonomialWord (d : σ →₀ ℕ) : List σ :=
  d.support.toList.flatMap (fun i => List.replicate (d i) i)

omit [Fintype σ] [DecidableEq σ] in
@[simp] theorem dunklMonomialWord_zero : dunklMonomialWord (0 : σ →₀ ℕ) = [] := by
  simp [dunklMonomialWord]

omit [Fintype σ] [DecidableEq σ] in
/-- The chosen finite support enumeration has exactly the required exponents;
no ordering structure or unproved word representation is assumed. -/
theorem dunklWordMonomial_dunklMonomialWord (d : σ →₀ ℕ) :
    dunklWordMonomial (dunklMonomialWord d) = monomial d (1 : ℂ) := by
  have hword (l : List σ) :
      dunklWordMonomial (l.flatMap (fun i => List.replicate (d i) i)) =
        (l.map (fun i => (X i : MvPolynomial σ ℂ)^(d i))).prod := by
    induction l with
    | nil => simp
    | cons i l ih => simp [List.flatMap_cons, dunklWordMonomial_append, ih]
  rw [dunklMonomialWord, hword, Finset.prod_map_toList]
  exact prod_X_pow_eq_monomial

omit [Fintype σ] [DecidableEq σ] in
/-- The exact scalar product formula needed for literal word eigen-equations. -/
theorem dunklMonomialWord_eval_prod (d : σ →₀ ℕ) (a : σ → ℂ) :
    ((dunklMonomialWord d).map a).prod = eval a (monomial d (1 : ℂ)) := by
  rw [← eval_dunklWordMonomial, dunklWordMonomial_dunklMonomialWord]

omit [Fintype σ] [DecidableEq σ] in
/-- The original polynomial is the finite scalar combination of the proved
word monomials used by the pointwise definition below. -/
theorem eq_sum_smul_dunklWordMonomial (p : MvPolynomial σ ℂ) :
    p = ∑ d ∈ p.support, p.coeff d • dunklWordMonomial (dunklMonomialWord d) := by
  simp only [dunklWordMonomial_dunklMonomialWord, smul_monomial, smul_eq_mul, mul_one]
  exact p.as_sum

/-- Literal pointwise P(D), with explicit ordered words. This is a raw
function construction, not an algebra homomorphism on all raw functions. -/
def dunklAnalyticPolynomial (κ : ℝ) (p : MvPolynomial σ ℂ)
    (f : (σ → ℂ) → ℂ) : (σ → ℂ) → ℂ :=
  ∑ d ∈ p.support, p.coeff d • dunklAnalyticWord κ (dunklMonomialWord d) f

theorem dunklAnalyticPolynomial_apply (κ : ℝ) (p : MvPolynomial σ ℂ)
    (f : (σ → ℂ) → ℂ) (z : σ → ℂ) :
    dunklAnalyticPolynomial κ p f z =
      ∑ d ∈ p.support, p.coeff d*dunklAnalyticWord κ (dunklMonomialWord d) f z := by
  simp [dunklAnalyticPolynomial, smul_eq_mul]

/-- The actual pointwise polynomial word operator preserves analytic germs. -/
theorem analyticAt_dunklAnalyticPolynomial (κ : ℝ) (p : MvPolynomial σ ℂ)
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dunklAnalyticPolynomial κ p f) 0 := by
  exact p.support.analyticAt_sum (fun d _ =>
    (analyticAt_dunklAnalyticWord κ (dunklMonomialWord d) hf).const_smul)

/-- The literal finite word sum has exactly the already proved polynomial
action on the actual analytic germ of f. -/
theorem dunklAnalyticPolynomial_germ (κ : ℝ) (p : MvPolynomial σ ℂ)
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    (dunklAnalyticPolynomial κ p f : Germ (𝓝 (0 : σ → ℂ)) ℂ) =
      (analyticDunklGermAction κ p (analyticGermOfFunction hf) : Germ (𝓝 (0 : σ → ℂ)) ℂ) := by
  have hsum : (dunklAnalyticPolynomial κ p f : Germ (𝓝 (0 : σ → ℂ)) ℂ) =
      ∑ d ∈ p.support, p.coeff d •
        (dunklAnalyticWord κ (dunklMonomialWord d) f : Germ (𝓝 (0 : σ → ℂ)) ℂ) := by
    change (Germ.coeAddHom (𝓝 (0 : σ → ℂ)))
      (∑ d ∈ p.support, p.coeff d • dunklAnalyticWord κ (dunklMonomialWord d) f) = _
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rfl
  have hact : analyticDunklGermAction κ p (analyticGermOfFunction hf) =
      ∑ d ∈ p.support, p.coeff d • analyticDunklGermAction κ
        (dunklWordMonomial (dunklMonomialWord d)) (analyticGermOfFunction hf) := by
    conv_lhs => rw [eq_sum_smul_dunklWordMonomial p]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  rw [hsum,hact]
  simp only [dunklAnalyticWord_germ κ _ hf, Submodule.coe_sum, Submodule.coe_smul]

theorem analyticGermOfFunction_dunklAnalyticPolynomial (κ : ℝ) (p : MvPolynomial σ ℂ)
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    analyticGermOfFunction (analyticAt_dunklAnalyticPolynomial κ p hf) =
      analyticDunklGermAction κ p (analyticGermOfFunction hf) := by
  apply Subtype.ext
  exact dunklAnalyticPolynomial_germ κ p hf

/-- Exact bridge from literal local pointwise equations to the actual germ
polynomial action. This is local equality, not global continuation. -/
theorem dunklAnalyticPolynomial_eventuallyEq_iff (κ : ℝ) (p : MvPolynomial σ ℂ)
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (a : ℂ) :
    (dunklAnalyticPolynomial κ p f =ᶠ[𝓝 (0 : σ → ℂ)] fun z => a*f z) ↔
      analyticDunklGermAction κ p (analyticGermOfFunction hf) = a • analyticGermOfFunction hf := by
  rw [← Germ.coe_eq]
  rw [dunklAnalyticPolynomial_germ κ p hf]
  change ((analyticDunklGermAction κ p (analyticGermOfFunction hf) :
      Germ (𝓝 (0 : σ → ℂ)) ℂ) =
      ((a • analyticGermOfFunction hf : analyticGermSubmodule (σ := σ)) :
        Germ (𝓝 (0 : σ → ℂ)) ℂ)) ↔ _
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    exact congrArg (fun g : analyticGermSubmodule (σ := σ) =>
      (g : Germ (𝓝 (0 : σ → ℂ)) ℂ)) h

end OrbitalBeta.Foundations
