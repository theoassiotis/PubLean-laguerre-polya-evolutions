module

public import OrbitalBeta.Foundations.OVStatistics
public import OrbitalBeta.Foundations.OmegaChart






@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OrbitalBeta.Foundations
open Draft

def statisticCoordinates (a : Array) (n : ℕ) : DeltaSpace :=
  (alphaPlusAt a n, alphaMinusAt a n, gamma1At a n, deltaAt a n)

theorem statisticCoordinates_valid (a : Array) (n : ℕ) :
    ValidDelta (statisticCoordinates a n) := by
  exact ⟨alphaPlusAt_nonneg a n, alphaMinusAt_nonneg a n,
    alphaPlusAt_antitone a n, alphaMinusAt_antitone a n,
    sum_alphaAt_sq_le_deltaAt a n⟩

theorem tendsto_statisticCoordinates {a : Array} {q : DeltaSpace}
    (hp : ∀ k, Tendsto (fun n => alphaPlusAt a n k) atTop (𝓝 (q.1 k)))
    (hm : ∀ k, Tendsto (fun n => alphaMinusAt a n k) atTop (𝓝 (q.2.1 k)))
    (hg : Tendsto (gamma1At a) atTop (𝓝 q.2.2.1))
    (hd : Tendsto (deltaAt a) atTop (𝓝 q.2.2.2)) :
    Tendsto (statisticCoordinates a) atTop (𝓝 q) := by
  exact (tendsto_pi_nhds.mpr hp).prodMk_nhds
    ((tendsto_pi_nhds.mpr hm).prodMk_nhds (hg.prodMk_nhds hd))

theorem validDelta_of_statistic_limits {a : Array} {q : DeltaSpace}
    (hp : ∀ k, Tendsto (fun n => alphaPlusAt a n k) atTop (𝓝 (q.1 k)))
    (hm : ∀ k, Tendsto (fun n => alphaMinusAt a n k) atTop (𝓝 (q.2.1 k)))
    (hg : Tendsto (gamma1At a) atTop (𝓝 q.2.2.1))
    (hd : Tendsto (deltaAt a) atTop (𝓝 q.2.2.2)) : ValidDelta q := by
  exact isClosed_validDelta.mem_of_tendsto (tendsto_statisticCoordinates hp hm hg hd)
    (Eventually.of_forall (statisticCoordinates_valid a))

theorem ovLimit_iff_tendsto_statisticCoordinates {a : Array} {ω : Omega} :
    OVLimit a ω ↔ Tendsto (statisticCoordinates a) atTop (𝓝 ω.deltaCoordinates) := by
  constructor
  · intro h
    exact tendsto_statisticCoordinates h.1 h.2.1 h.2.2.1 h.2.2.2
  · intro h
    have hp : Tendsto (fun n => alphaPlusAt a n) atTop (𝓝 ω.alphaPlus) := h.fst_nhds
    have hm : Tendsto (fun n => alphaMinusAt a n) atTop (𝓝 ω.alphaMinus) := h.snd_nhds.fst_nhds
    have hg : Tendsto (gamma1At a) atTop (𝓝 ω.gamma1) := h.snd_nhds.snd_nhds.fst_nhds
    have hd : Tendsto (deltaAt a) atTop (𝓝 ω.delta) := h.snd_nhds.snd_nhds.snd_nhds
    exact ⟨tendsto_pi_nhds.mp hp, tendsto_pi_nhds.mp hm, hg, hd⟩

theorem hasOVLimit_iff_exists_statistic_limits (a : Array) :
    HasOVLimit a ↔ ∃ q : DeltaSpace,
      (∀ k, Tendsto (fun n => alphaPlusAt a n k) atTop (𝓝 (q.1 k))) ∧
      (∀ k, Tendsto (fun n => alphaMinusAt a n k) atTop (𝓝 (q.2.1 k))) ∧
      Tendsto (gamma1At a) atTop (𝓝 q.2.2.1) ∧
      Tendsto (deltaAt a) atTop (𝓝 q.2.2.2) := by
  constructor
  · rintro ⟨ω, hω⟩
    exact ⟨ω.deltaCoordinates, hω⟩
  · rintro ⟨q, hp, hm, hg, hd⟩
    let hq := validDelta_of_statistic_limits hp hm hg hd
    refine ⟨omegaOfDelta q hq, hp, hm, hg, ?_⟩
    simpa only [omegaOfDelta_delta] using hd

theorem hasOVLimit_iff_tendsto_statisticCoordinates (a : Array) :
    HasOVLimit a ↔ ∃ q : DeltaSpace, Tendsto (statisticCoordinates a) atTop (𝓝 q) := by
  rw [hasOVLimit_iff_exists_statistic_limits]
  constructor
  · rintro ⟨q, hp, hm, hg, hd⟩
    exact ⟨q, tendsto_statisticCoordinates hp hm hg hd⟩
  · rintro ⟨q, hq⟩
    have hp : Tendsto (fun n => alphaPlusAt a n) atTop (𝓝 q.1) := hq.fst_nhds
    have hm : Tendsto (fun n => alphaMinusAt a n) atTop (𝓝 q.2.1) := hq.snd_nhds.fst_nhds
    have hg : Tendsto (gamma1At a) atTop (𝓝 q.2.2.1) := hq.snd_nhds.snd_nhds.fst_nhds
    have hd : Tendsto (deltaAt a) atTop (𝓝 q.2.2.2) := hq.snd_nhds.snd_nhds.snd_nhds
    exact ⟨q, tendsto_pi_nhds.mp hp, tendsto_pi_nhds.mp hm, hg, hd⟩

theorem hasOVLimit_iff_scalarLimits (a : Array) :
    HasOVLimit a ↔
      (∀ k, ∃ p : ℝ, Tendsto (fun n => alphaPlusAt a n k) atTop (𝓝 p)) ∧
      (∀ k, ∃ p : ℝ, Tendsto (fun n => alphaMinusAt a n k) atTop (𝓝 p)) ∧
      (∃ g : ℝ, Tendsto (gamma1At a) atTop (𝓝 g)) ∧
      ∃ d : ℝ, Tendsto (deltaAt a) atTop (𝓝 d) := by
  rw [hasOVLimit_iff_exists_statistic_limits]
  constructor
  · rintro ⟨q, hp, hm, hg, hd⟩
    exact ⟨fun k => ⟨q.1 k, hp k⟩, fun k => ⟨q.2.1 k, hm k⟩,
      ⟨q.2.2.1, hg⟩, ⟨q.2.2.2, hd⟩⟩
  · rintro ⟨hp, hm, ⟨g, hg⟩, ⟨d, hd⟩⟩
    choose p hp using hp
    choose m hm using hm
    exact ⟨(p, m, g, d), hp, hm, hg, hd⟩

end OrbitalBeta.Foundations
