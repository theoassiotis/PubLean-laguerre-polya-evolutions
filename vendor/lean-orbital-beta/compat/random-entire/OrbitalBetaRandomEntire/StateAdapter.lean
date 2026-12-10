module

public import OV.StateSpaces
public import OrbitalBeta.Foundations.OVLimits
public import OrbitalBeta.Foundations.RowPolynomial
public import OrbitalBeta.Boundary.MixtureConstruction

/-! Exact state adapters to the pinned native Random-entire definitions.
Rows keep their decreasing order, weak ties and literal coordinates. Only the
empty native row is dropped; normalization is performed exactly once. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology BigOperators
namespace OrbitalBetaRandomEntire
open OrbitalBeta.Draft OrbitalBeta.Foundations

def toTuple {N : ℕ} (b : Row N) : OV.Tuple N := ⟨b.val,b.property⟩
def ofTuple {N : ℕ} (b : OV.Tuple N) : Row N := ⟨b.x,b.ordered⟩

@[simp] theorem ofTuple_toTuple {N : ℕ} (b : Row N) : ofTuple (toTuple b) = b := rfl
@[simp] theorem toTuple_ofTuple {N : ℕ} (b : OV.Tuple N) : toTuple (ofTuple b) = b := by cases b; rfl

lemma continuous_toTuple (N : ℕ) : Continuous (toTuple : Row N → OV.Tuple N) := by
  apply continuous_induced_rng.mpr
  exact continuous_subtype_val
lemma continuous_ofTuple (N : ℕ) : Continuous (ofTuple : OV.Tuple N → Row N) :=
  OV.Tuple.continuous_x.subtype_mk _
lemma measurable_toTuple (N : ℕ) : Measurable (toTuple : Row N → OV.Tuple N) :=
  (continuous_toTuple N).measurable
lemma measurable_ofTuple (N : ℕ) : Measurable (ofTuple : OV.Tuple N → Row N) :=
  (continuous_ofTuple N).measurable

def rowEquiv (N : ℕ) : Row N ≃ᵐ OV.Tuple N where
  toFun := toTuple
  invFun := ofTuple
  left_inv := ofTuple_toTuple
  right_inv := toTuple_ofTuple
  measurable_toFun := measurable_toTuple N
  measurable_invFun := measurable_ofTuple N

lemma interlaces_iff {N : ℕ} (a : Row N) (b : Row (N+1)) :
    OV.Interlaces (toTuple a) (toTuple b) ↔ Interlaces a b := by
  constructor <;> intro h i <;> exact (h i).symm

def toParameters (ω : Omega) : OV.Parameters where
  pos := ω.alphaPlus
  neg := ω.alphaMinus
  gamma1 := ω.gamma1
  delta := ω.delta
  pos_nonneg := ω.plus_nonneg
  neg_nonneg := ω.minus_nonneg
  pos_ordered := ω.plus_antitone
  neg_ordered := ω.minus_antitone
  pos_sq_summable := ω.plus_sq_summable
  neg_sq_summable := ω.minus_sq_summable
  square_sum_le := by unfold Omega.delta; linarith [ω.gamma2_nonneg]

@[simp] theorem toParameters_pos (ω : Omega) : (toParameters ω).pos = ω.alphaPlus := rfl
@[simp] theorem toParameters_neg (ω : Omega) : (toParameters ω).neg = ω.alphaMinus := rfl
@[simp] theorem toParameters_gamma1 (ω : Omega) : (toParameters ω).gamma1 = ω.gamma1 := rfl
@[simp] theorem toParameters_delta (ω : Omega) : (toParameters ω).delta = ω.delta := rfl

def ofParameters (p : OV.Parameters) : Omega where
  alphaPlus := p.pos
  alphaMinus := p.neg
  gamma1 := p.gamma1
  gamma2 := p.gamma2
  plus_nonneg := p.pos_nonneg
  minus_nonneg := p.neg_nonneg
  plus_antitone := p.pos_ordered
  minus_antitone := p.neg_ordered
  plus_sq_summable := p.pos_sq_summable
  minus_sq_summable := p.neg_sq_summable
  gamma2_nonneg := p.gamma2_nonneg

@[simp] theorem toParameters_gamma2 (ω : Omega) : (toParameters ω).gamma2 = ω.gamma2 := by
  unfold OV.Parameters.gamma2 toParameters Omega.delta
  ring

@[simp] theorem ofParameters_delta (p : OV.Parameters) : (ofParameters p).delta = p.delta := by
  exact p.delta_eq.symm

@[simp] theorem ofParameters_toParameters (ω : Omega) : ofParameters (toParameters ω) = ω := by
  apply omega_ext <;> first | rfl | exact toParameters_gamma2 ω

@[simp] theorem toParameters_ofParameters (p : OV.Parameters) : toParameters (ofParameters p) = p := by
  apply OV.Parameters.coordinates_injective
  change ((p.pos,p.neg),(p.gamma1,(ofParameters p).delta)) = _
  rw [ofParameters_delta]
  rfl

lemma continuous_toParameters : Continuous toParameters := by
  apply continuous_induced_rng.mpr
  exact (continuous_alphaPlus.prodMk continuous_alphaMinus).prodMk
    (continuous_gamma1.prodMk continuous_delta)

lemma continuous_ofParameters : Continuous ofParameters := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : OV.Parameters => (p.pos,p.neg,p.gamma1,(ofParameters p).delta))
  simp only [ofParameters_delta]
  exact (continuous_pi OV.Parameters.continuous_pos).prodMk
    ((continuous_pi OV.Parameters.continuous_neg).prodMk
      (OV.Parameters.continuous_gamma1.prodMk OV.Parameters.continuous_delta))

lemma measurable_toParameters : Measurable toParameters := continuous_toParameters.measurable
lemma measurable_ofParameters : Measurable ofParameters := continuous_ofParameters.measurable

def parameterEquiv : Omega ≃ᵐ OV.Parameters where
  toFun := toParameters
  invFun := ofParameters
  left_inv := ofParameters_toParameters
  right_inv := toParameters_ofParameters
  measurable_toFun := measurable_toParameters
  measurable_invFun := measurable_ofParameters

/-- The native empty row is explicitly constructed; positive rows are unchanged. -/
def emptyTuple : OV.Tuple 0 := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩

def rawTupleFamily (a : Array) : (N : ℕ) → OV.Tuple N
  | 0 => emptyTuple
  | n+1 => toTuple (a n)

def normalizedTupleFamily (a : Array) (N : ℕ) : OV.Tuple N :=
  (rawTupleFamily a N).normalize

@[simp] lemma rawTupleFamily_succ (a : Array) (n : ℕ) : rawTupleFamily a (n+1) = toTuple (a n) := rfl

lemma normalizedTupleFamily_pos (a : Array) (n k : ℕ) :
    (normalizedTupleFamily a (n+1)).pos k = alphaPlusAt a n k := by
  change ((toTuple (a n)).normalize).pos k = _
  rw [OV.Tuple.normalize_pos]
  by_cases hk : k < n+1
  · simp only [OV.Tuple.pos,toTuple,alphaPlusAt,dite_eq_left hk]
  · simp only [OV.Tuple.pos,alphaPlusAt,dite_eq_right hk,zero_div]

lemma normalizedTupleFamily_neg (a : Array) (n k : ℕ) :
    (normalizedTupleFamily a (n+1)).neg k = alphaMinusAt a n k := by
  change ((toTuple (a n)).normalize).neg k = _
  rw [OV.Tuple.normalize_neg]
  by_cases hk : k < n+1
  · simp only [OV.Tuple.neg,toTuple,alphaMinusAt,dite_eq_left hk,Nat.add_sub_cancel]
  · simp only [OV.Tuple.neg,alphaMinusAt,dite_eq_right hk,zero_div]

lemma normalizedTupleFamily_sum (a : Array) (n : ℕ) :
    (normalizedTupleFamily a (n+1)).sum = gamma1At a n := by
  change ((toTuple (a n)).normalize).sum = _
  rw [OV.Tuple.normalize_sum]
  rfl

lemma normalizedTupleFamily_sumSq (a : Array) (n : ℕ) :
    (normalizedTupleFamily a (n+1)).sumSq = deltaAt a n := by
  change ((toTuple (a n)).normalize).sumSq = _
  rw [OV.Tuple.normalize_sumSq]
  simp only [OV.Tuple.sumSq,toTuple,deltaAt,div_pow,Finset.sum_div]



theorem conditions_normalizedTupleFamily_iff (a : Array) (ω : Omega) :
    OV.Conditions (normalizedTupleFamily a) (toParameters ω) ↔ OVLimit a ω := by
  constructor
  · rintro ⟨hp,hn,hg,hd⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro k
      simpa only [Function.comp_def,normalizedTupleFamily_pos,toParameters_pos] using
        (hp k).comp (tendsto_add_atTop_nat 1)
    · intro k
      simpa only [Function.comp_def,normalizedTupleFamily_neg,toParameters_neg] using
        (hn k).comp (tendsto_add_atTop_nat 1)
    · simpa only [Function.comp_def,normalizedTupleFamily_sum,toParameters_gamma1] using hg.comp (tendsto_add_atTop_nat 1)
    · simpa only [Function.comp_def,normalizedTupleFamily_sumSq,toParameters_delta] using hd.comp (tendsto_add_atTop_nat 1)
  · rintro ⟨hp,hn,hg,hd⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro k
      change Tendsto (fun N => (normalizedTupleFamily a N).pos k) atTop (𝓝 (ω.alphaPlus k))
      apply (tendsto_add_atTop_iff_nat 1).mp
      simpa only [normalizedTupleFamily_pos] using hp k
    · intro k
      change Tendsto (fun N => (normalizedTupleFamily a N).neg k) atTop (𝓝 (ω.alphaMinus k))
      apply (tendsto_add_atTop_iff_nat 1).mp
      simpa only [normalizedTupleFamily_neg] using hn k
    · change Tendsto (fun N => (normalizedTupleFamily a N).sum) atTop (𝓝 ω.gamma1)
      apply (tendsto_add_atTop_iff_nat 1).mp
      simpa only [normalizedTupleFamily_sum] using hg
    · change Tendsto (fun N => (normalizedTupleFamily a N).sumSq) atTop (𝓝 ω.delta)
      apply (tendsto_add_atTop_iff_nat 1).mp
      simpa only [normalizedTupleFamily_sumSq] using hd

/-- Forget only the harmless native empty row, with no coordinate reversal. -/
def forgetArray (a : OV.InterlacingArray) : Array := fun n => ofTuple (a.row (n+1))

lemma forgetArray_interlaces (a : OV.InterlacingArray) : IsInterlacing (forgetArray a) := by
  intro n i
  exact (a.interlaces (n+1) i).symm

lemma continuous_forgetArray : Continuous forgetArray := by
  apply continuous_pi
  intro n
  exact (continuous_ofTuple (n+1)).comp (OV.InterlacingArray.continuous_row (n+1))

lemma measurable_forgetArray : Measurable forgetArray := continuous_forgetArray.measurable

lemma rawTupleFamily_forgetArray (a : OV.InterlacingArray) : rawTupleFamily (forgetArray a) = a.row := by
  funext N
  cases N with
  | zero => apply OV.Tuple.ext; funext i; exact Fin.elim0 i
  | succ n => exact toTuple_ofTuple (a.row (n+1))

/-- Native interlacing-array version of the exact normalization correspondence. -/
theorem conditions_normalizedRows_iff (a : OV.InterlacingArray) (ω : Omega) :
    OV.Conditions a.normalizedRows (toParameters ω) ↔ OVLimit (forgetArray a) ω := by
  have heq : normalizedTupleFamily (forgetArray a) = a.normalizedRows := by
    funext N
    simp only [normalizedTupleFamily,rawTupleFamily_forgetArray,OV.InterlacingArray.normalizedRows]
  rw [← heq]
  exact conditions_normalizedTupleFamily_iff (forgetArray a) ω

def toInterlacingArray (a : Array) (ha : IsInterlacing a) : OV.InterlacingArray where
  row := rawTupleFamily a
  interlaces N := by
    cases N with
    | zero => intro i; exact Fin.elim0 i
    | succ n => exact (interlaces_iff (a n) (a (n+1))).mpr (ha n)

@[simp] theorem forgetArray_toInterlacingArray (a : Array) (ha : IsInterlacing a) :
    forgetArray (toInterlacingArray a ha) = a := rfl

@[simp] theorem toInterlacingArray_forgetArray (a : OV.InterlacingArray) :
    toInterlacingArray (forgetArray a) (forgetArray_interlaces a) = a := by
  apply OV.InterlacingArray.ext
  exact rawTupleFamily_forgetArray a

lemma continuous_toInterlacingArray :
    Continuous (fun a : {a : Array // IsInterlacing a} => toInterlacingArray a.val a.property) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro N
  cases N with
  | zero => exact continuous_const
  | succ n =>
      have h : Continuous (fun a : {a : Array // IsInterlacing a} => a.val n) :=
        (continuous_apply n).comp continuous_subtype_val
      exact (continuous_toTuple (n+1)).comp h

def interlacingArrayEquiv : OV.InterlacingArray ≃ᵐ {a : Array // IsInterlacing a} where
  toFun a := ⟨forgetArray a,forgetArray_interlaces a⟩
  invFun a := toInterlacingArray a.val a.property
  left_inv := toInterlacingArray_forgetArray
  right_inv a := Subtype.ext (forgetArray_toInterlacingArray a.val a.property)
  measurable_toFun := measurable_forgetArray.subtype_mk
  measurable_invFun := continuous_toInterlacingArray.measurable

def zeroNativeArray : OV.InterlacingArray where
  row _N := ⟨fun _ => 0,fun _ _ _ => le_rfl⟩
  interlaces _ _ := ⟨le_rfl,le_rfl⟩

/-- Explicit measurable extension, equal to the zero array off the interlacing locus. -/
def packArray : Array → OV.InterlacingArray :=
  Function.extend Subtype.val interlacingArrayEquiv.symm (fun _ => zeroNativeArray)

lemma measurable_packArray : Measurable packArray :=
  (MeasurableEmbedding.subtype_coe OrbitalBeta.measurableSet_isInterlacing).measurable_extend
    interlacingArrayEquiv.symm.measurable measurable_const

lemma packArray_eq (a : Array) (ha : IsInterlacing a) :
    packArray a = toInterlacingArray a ha := by
  exact Subtype.val_injective.extend_apply interlacingArrayEquiv.symm
    (fun _ => zeroNativeArray) ⟨a,ha⟩

lemma forgetArray_packArray (a : Array) (ha : IsInterlacing a) : forgetArray (packArray a) = a := by
  rw [packArray_eq a ha,forgetArray_toInterlacingArray]

end OrbitalBetaRandomEntire
