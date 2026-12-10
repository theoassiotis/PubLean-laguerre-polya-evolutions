module

public import LaguerreGeneral.Internal.PolynomialCalculus
public import LaguerreGeneral.Frozen.PolynomialImage
public import LaguerreGeneral.Internal.GeneratorPolynomials
import Mathlib.Tactic

public section

open scoped BigOperators Topology
open Set Filter MvPolynomial

namespace LaguerreGeneral.Internal

lemma isOpen_strictChamber (n : ℕ) : IsOpen {x : Fin n → ℝ | StrictMono x} := by
  change IsOpen {x : Fin n → ℝ | ∀ i j : Fin n, i < j → x i < x j}
  simp_rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _
  exact isOpen_lt (continuous_apply i) (continuous_apply j)

/-- Coordinate derivatives respect equality on an open ambient set, without
requiring either function to be globally differentiable. -/
lemma partialExpr_congr_on_isOpen (n : ℕ) (i : Fin n) (s : Set (Fin n → ℝ))
    (hs : IsOpen s) (f g : (Fin n → ℝ) → ℝ) (hfg : Set.EqOn f g s)
    (x : Fin n → ℝ) (hx : x ∈ s) : partialExpr n i f x = partialExpr n i g x := by
  have hupdate : Continuous (fun t : ℝ => Function.update x i t) := by fun_prop
  have ht : Tendsto (fun t : ℝ => Function.update x i t) (𝓝 (x i)) (𝓝 x) := by
    simpa only [Function.update_eq_self] using hupdate.tendsto (x i)
  have heq : (fun t : ℝ => f (Function.update x i t)) =ᶠ[𝓝 (x i)]
      (fun t : ℝ => g (Function.update x i t)) :=
    (ht.eventually (hs.mem_nhds hx)).mono (fun t h => hfg h)
  exact heq.deriv_eq

lemma secondPartialExpr_congr_on_isOpen (n : ℕ) (i j : Fin n) (s : Set (Fin n → ℝ))
    (hs : IsOpen s) (f g : (Fin n → ℝ) → ℝ) (hfg : Set.EqOn f g s)
    (x : Fin n → ℝ) (hx : x ∈ s) :
    partialExpr n i (partialExpr n j f) x = partialExpr n i (partialExpr n j g) x := by
  exact partialExpr_congr_on_isOpen n i s hs _ _
    (fun y hy => partialExpr_congr_on_isOpen n j s hs f g hfg y hy) x hx

lemma generators_congr_on_isOpen (n : ℕ) (d θ a b : ℝ) (s : Set (Fin n → ℝ))
    (hs : IsOpen s) (f g : (Fin n → ℝ) → ℝ) (hfg : Set.EqOn f g s)
    (x : Fin n → ℝ) (hx : x ∈ s) :
    laguerreGeneratorExpr n d θ f x = laguerreGeneratorExpr n d θ g x ∧
      jacobiGeneratorExpr n a b θ f x = jacobiGeneratorExpr n a b θ g x := by
  have hfirst (i : Fin n) := partialExpr_congr_on_isOpen n i s hs f g hfg x hx
  have hsecond (i : Fin n) := secondPartialExpr_congr_on_isOpen n i i s hs f g hfg x hx
  simp only [laguerreGeneratorExpr, jacobiGeneratorExpr, hfirst, hsecond, and_self]

/-- Apply the proved polynomial-image theorem before differentiating the actual
link. This covers physical endpoints, since the equality is on the signed open chamber. -/
lemma exists_link_generator_polynomials (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (d a b : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ L J : MvPolynomial (Fin (n + 1)) ℝ, ∀ x : Fin (n + 1) → ℝ, StrictMono x →
      laguerreGeneratorExpr (n + 1) d θ (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
          MvPolynomial.eval x L ∧
        jacobiGeneratorExpr (n + 1) a b θ (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
          MvPolynomial.eval x J := by
  obtain ⟨q, hqs, _, hq⟩ := dixonAnderson_symmetricPolynomial_image_of_pos n θ hθ p hp
  obtain ⟨L, J, hgen⟩ := exists_generator_polynomials (n + 1) d θ a b q hqs
  refine ⟨L, J, ?_⟩
  intro x hx
  have hcongr := generators_congr_on_isOpen (n + 1) d θ a b _ (isOpen_strictChamber (n + 1))
    (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p))
    (fun y => MvPolynomial.eval y q) (fun y hy => hq y hy) x hx
  exact ⟨hcongr.1.trans (hgen x hx.injective).1, hcongr.2.trans (hgen x hx.injective).2⟩

end LaguerreGeneral.Internal
