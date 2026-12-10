module

public import OV.Converse

/-!
# Proposition 2.5 of Assiotis, arXiv:2202.03362v3

The main theorem specialises the internal results for arbitrary finite tuple sizes to
exactly `x^(N) ∈ W_N`. Natural sequence indices start at zero. Adding the empty tuple at
`N = 0` has no effect on limits along `atTop`.

`Parameters` is Omega-hat from Definition 2.1, and `Parameters.gamma2` implements (4).
`E` is the explicit genus-one Hadamard product (1), not a function defined by the
approximating polynomials. Its independent convergence and entireness are proved in
`canonicalProduct_tendstoLocallyUniformlyOn` and `E_entire`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace OV

/-- **Proposition 2.5**: the Olshanski–Vershik conditions with limit point `ω` are
equivalent to locally uniform convergence on the complex plane of the polynomials
`∏ i : Fin N, (1 - z * x_i^(N))` to the explicit entire function `E ω` in (1). -/
theorem proposition_2_5 (x : (N : ℕ) → Tuple N) (ω : Parameters) :
    Conditions x ω ↔ Converges x ω :=
  ⟨Conditions.converges, Converges.conditions⟩

/-- The same proposition with every limit and compact-set quantifier displayed. -/
theorem proposition_2_5_on_compacts (x : (N : ℕ) → Tuple N) (ω : Parameters) :
    ((∀ i, Tendsto (fun N => (x N).pos i) atTop (𝓝 (ω.pos i))) ∧
      (∀ i, Tendsto (fun N => (x N).neg i) atTop (𝓝 (ω.neg i))) ∧
      Tendsto (fun N => (x N).sum) atTop (𝓝 ω.gamma1) ∧
      Tendsto (fun N => (x N).sumSq) atTop (𝓝 ω.delta)) ↔
    ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun N => (x N).polynomial) (E ω) atTop K := by
  change Conditions x ω ↔ _
  rw [proposition_2_5 x ω]
  unfold Converges
  simp only [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ,
    Set.subset_univ, forall_const]

end OV
