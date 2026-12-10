module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial root bounds from a two-shift balance

At a root with maximal real part, the factorization into actual complex
roots compares polynomial norms at the two unit shifts. Positive real
parameters give the opposite strict coefficient comparison in the shift
balance. This excludes roots to the right of the symmetry line. The
continuous-Hahn application supplies its already proved difference equation.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

theorem norm_sub_real_le_norm_add_real (w : ℂ) (a : ℝ)
    (hw : 0≤w.re) (ha : 0≤a) : ‖w-(a:ℂ)‖≤‖w+(a:ℂ)‖ := by
  have he : Complex.normSq (w+(a:ℂ))-Complex.normSq (w-(a:ℂ))=4*a*w.re := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.sub_re,Complex.add_im,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hh : 0≤4*a*w.re := mul_nonneg (mul_nonneg (by norm_num) ha) hw
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at he
  nlinarith only [he,hh,norm_nonneg (w-(a:ℂ)),norm_nonneg (w+(a:ℂ))]

theorem norm_sub_real_lt_norm_add_real (w : ℂ) (a : ℝ)
    (hw : 0<w.re) (ha : 0<a) : ‖w-(a:ℂ)‖<‖w+(a:ℂ)‖ := by
  have he : Complex.normSq (w+(a:ℂ))-Complex.normSq (w-(a:ℂ))=4*a*w.re := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.sub_re,Complex.add_im,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hh : 0<4*a*w.re := mul_pos (mul_pos (by norm_num) ha) hw
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at he
  nlinarith only [he,hh,norm_nonneg (w-(a:ℂ)),norm_nonneg (w+(a:ℂ))]

theorem norm_eval_sub_one_le_norm_eval_add_one (p : ℂ[X]) (z : ℂ)
    (hmax : ∀ r ∈ p.roots,r.re≤z.re) : ‖p.eval (z-1)‖≤‖p.eval (z+1)‖ := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots,(IsAlgClosed.splits p).eval_eq_prod_roots,
    norm_mul,norm_mul,Multiset.norm_prod,Multiset.norm_prod,
    Multiset.map_map,Multiset.map_map]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Multiset.prod_map_le_prod_map₀
  · intro r _
    exact norm_nonneg _
  · intro r hr
    change ‖z-1-r‖≤‖z+1-r‖
    rw [show z-1-r=(z-r)-(1:ℂ) by ring,show z+1-r=(z-r)+(1:ℂ) by ring]
    exact norm_sub_real_le_norm_add_real (z-r) 1
      (by simp only [Complex.sub_re]; linarith only [hmax r hr]) (by norm_num)

/-- A nonzero complex polynomial obeying the two-shift root balance has no
root to the right of the vertical symmetry line. -/
theorem root_re_le_neg_one_of_shift_balance (b : ℝ) (hb : 0<b) (p : ℂ[X]) (hp : p≠0)
    (hbalance : ∀ z : ℂ,p.eval z=0 →
      ((z+1)+1)*((z+1)+(b:ℂ))*p.eval (z+1)+
        ((z+1)-1)*((z+1)-(b:ℂ))*p.eval (z-1)=0)
    (z : ℂ) (hz : p.eval z=0) : z.re≤-1 := by
  classical
  by_contra! hright
  have hzmem : z ∈ p.roots := (Polynomial.mem_roots hp).mpr hz
  have hroots : p.roots≠0 := by
    intro he
    simp only [he,Multiset.notMem_zero] at hzmem
  obtain ⟨w,hw,hmax⟩ := Multiset.exists_max_image Complex.re hroots
  have hwzero : p.eval w=0 := (Polynomial.mem_roots hp).mp hw
  have hwright : -1<w.re := lt_of_lt_of_le hright (hmax z hzmem)
  have hwpos : 0<(w+1).re := by simp only [Complex.add_re,Complex.one_re]; linarith only [hwright]
  have hplus : p.eval (w+1)≠0 := by
    intro hzero
    have hh := hmax (w+1) ((Polynomial.mem_roots hp).mpr hzero)
    simp only [Complex.add_re,Complex.one_re] at hh
    linarith only [hh]
  have hnorm := norm_eval_sub_one_le_norm_eval_add_one p w hmax
  have h1 := norm_sub_real_lt_norm_add_real (w+1) 1 hwpos (by norm_num)
  have hb' := norm_sub_real_lt_norm_add_real (w+1) b hwpos hb
  have hcoeff : ‖((w+1)-1)*((w+1)-(b:ℂ))‖<‖((w+1)+1)*((w+1)+(b:ℂ))‖ := by
    rw [norm_mul,norm_mul]
    calc
      _ ≤ ‖(w+1)-1‖*‖(w+1)+(b:ℂ)‖ :=
        mul_le_mul_of_nonneg_left hb'.le (norm_nonneg _)
      _ < _ := mul_lt_mul_of_pos_right h1 (lt_of_le_of_lt (norm_nonneg _) hb')
  have heq := hbalance w hwzero
  have heq' : ((w+1)+1)*((w+1)+(b:ℂ))*p.eval (w+1)=
      -(((w+1)-1)*((w+1)-(b:ℂ))*p.eval (w-1)) := eq_neg_of_add_eq_zero_left heq
  have hn := congrArg norm heq'
  simp only [norm_mul,norm_neg] at hn
  have hle := mul_le_mul_of_nonneg_left hnorm (norm_nonneg (((w+1)-1)*((w+1)-(b:ℂ))))
  have hlt := mul_lt_mul_of_pos_right hcoeff (norm_pos_iff.mpr hplus)
  simp only [norm_mul] at hle hlt
  linarith only [hn,hle,hlt]

end CauchyMoments
end
