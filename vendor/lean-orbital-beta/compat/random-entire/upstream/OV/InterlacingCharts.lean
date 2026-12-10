module

public import OV.StrictInterlacing

/-! # Exact closed and open coordinate charts for interlacing roots

For a simple top row the actual root map is a homeomorphism from the
closed weight simplex to the closed interlacing region. It restricts to
positive weights and open interlacing gaps, with explicit residue inverse.
-/

@[expose] public section

open Set

namespace OV.Orbital

abbrev InterlacingRegion {N : ℕ} (y : Tuple (N + 1)) := {x : Tuple N // Interlaces x y}
abbrev OpenInterlacingRegion {N : ℕ} (y : Tuple (N + 1)) := {x : Tuple N // StrictInterlaces x y}
abbrev PositiveWeights (N : ℕ) := {d : Weights N // ∀ j, 0 < d.val j}

noncomputable def weightsOfInterlaces {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (x : Tuple N) (hx : Interlaces x y) : Weights N :=
  ⟨residueWeights y x, residueWeights_nonneg hy hx, residueWeights_sum y hy.injective x⟩

theorem interlacingRoots_weightsOfInterlaces {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (x : Tuple N) (hx : Interlaces x y) :
    interlacingRoots y (weightsOfInterlaces y hy x hx) = x := by
  apply rootPolynomial_injective N
  exact (interlacingRoots_spec y (weightsOfInterlaces y hy x hx)).2.symm.trans
    (weightedDeletePolynomial_residueWeights y hy.injective x)

theorem strictInterlaces_interlacingRoots_iff {N : ℕ} (y : Tuple (N + 1))
    (hy : StrictAnti y.x) (d : Weights N) :
    StrictInterlaces (interlacingRoots y d) y ↔ ∀ j, 0 < d.val j := by
  constructor
  · intro hx j
    have hp := residueWeights_pos hy hx j
    rwa [residueWeights_interlacingRoots y hy.injective d] at hp
  · exact strictInterlaces_interlacingRoots y hy d

noncomputable def interlacingHomeomorph {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    Weights N ≃ₜ InterlacingRegion y where
  toFun d := ⟨interlacingRoots y d, (interlacingRoots_spec y d).1⟩
  invFun x := weightsOfInterlaces y hy x.val x.property
  left_inv d := Subtype.ext (residueWeights_interlacingRoots y hy.injective d)
  right_inv x := Subtype.ext (interlacingRoots_weightsOfInterlaces y hy x.val x.property)
  continuous_toFun := ((continuous_interlacingRoots N).comp
    (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun := ((continuous_residueWeights y).comp continuous_subtype_val).subtype_mk _

noncomputable def openInterlacingHomeomorph {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    PositiveWeights N ≃ₜ OpenInterlacingRegion y where
  toFun d := ⟨interlacingRoots y d.val, strictInterlaces_interlacingRoots y hy d.val d.property⟩
  invFun x := ⟨weightsOfInterlaces y hy x.val x.property.interlaces, residueWeights_pos hy x.property⟩
  left_inv d := Subtype.ext (Subtype.ext (residueWeights_interlacingRoots y hy.injective d.val))
  right_inv x := Subtype.ext (interlacingRoots_weightsOfInterlaces y hy x.val x.property.interlaces)
  continuous_toFun := ((continuous_interlacingRoots N).comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  continuous_invFun := (((continuous_residueWeights y).comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The strict region is open in the existing tuple topology. -/
theorem isOpen_strictInterlaces {N : ℕ} (y : Tuple (N + 1)) :
    IsOpen {x : Tuple N | StrictInterlaces x y} := by
  simp only [StrictInterlaces, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite (fun i =>
    (isOpen_lt (Tuple.continuous_entry i) continuous_const).inter
      (isOpen_lt continuous_const (Tuple.continuous_entry i)))

/-- Positive Dirichlet weights place the kernel entirely in the open gaps
when the top row is simple. The boundary is proved null for this actual kernel. -/
theorem dixonAndersonKernel_ae_strictInterlaces {N : ℕ} (θ : ℝ) (hθ : 0 < θ)
    (y : Tuple (N + 1)) (hy : StrictAnti y.x) :
    ∀ᵐ x ∂dixonAndersonKernel N θ hθ y, StrictInterlaces x y := by
  rw [dixonAndersonKernel_apply]
  apply (MeasureTheory.ae_map_iff
    ((measurable_interlacingRoots N).comp measurable_prodMk_left).aemeasurable
    (isOpen_strictInterlaces y).measurableSet).mpr
  filter_upwards [symmetricDirichlet_ae_pos N hθ] with d hd
  exact strictInterlaces_interlacingRoots y hy d hd

end OV.Orbital
