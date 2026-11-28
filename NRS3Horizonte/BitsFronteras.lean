/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under the NRS Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import NRS3Bekenstein
public import NRS3DeSitter

/-!
# Bits on the boundaries, boundaries of the bits

This file ties `NRS3Bekenstein` (how many bits a boundary holds) to `NRS3DeSitter`
(the horizon whose entropy fixes `Λ`) through the Robertson threshold `d ≥ 4`
(whether a boundary exists at all).

* `frontier_iff`: one quantum has zero defect exactly in `d = 2, 3`.
* `vacuum_strictly_positive_four`: at `4 × 4 × 4`, `0 < floor < det Σ`.
* `bits_on_boundary_of_rupture`: from `d ≥ 4` the defect is positive and every cut
  carries at least one Bekenstein bit of area `4 ℓ_P² log 2`.
* `cubeEntropy_ge_transverseEntropy`: the de Sitter cube entropy bounds the Bekenstein
  bit entropy from above.
* `cubeCosmologicalConstant_le_operational`: the operational bit limit bounds `Λ` above.
-/

@[expose] public section

namespace NRS3Horizonte

open Real DimensionalQuantum NRS3Bekenstein HorizonCount CubeHorizon CutEntropy
  Cosmology.FLRW.FriedmannEquation

/-- **Boundary iff rupture.** One quantum has no defect exactly below the rupture. -/
theorem frontier_iff {d : ℕ} (hd : 2 ≤ d) : quantumDefect d 1 = 0 ↔ d = 2 ∨ d = 3 := by
  rw [quantumDefect, Nat.cast_one, one_mul]
  exact dimQuantum_eq_zero_iff hd

/-- **The vacuum is strictly positive at `d = 4`.** -/
theorem vacuum_strictly_positive_four :
    0 < StateCondition.floor 4 4 4 ∧
      StateCondition.floor 4 4 4 < StateCondition.detSigma 4 4 4 :=
  ⟨StateCondition.floor_pos (dx := 4) (dy := 4) (dz := 4) (by norm_num) (by norm_num)
      (by norm_num),
    StateCondition.floor_lt_det_of_four_le (dx := 4) (dy := 4) (dz := 4) (by norm_num)
      (by norm_num) (by norm_num) (Or.inl le_rfl)⟩

/-- A cut of `dy · dz · k ≥ 1` bits carries entropy at least one bit, `log 2`. -/
theorem single_bit_le_transverseEntropy {dy dz k : ℕ} (hy : 1 ≤ dy) (hz : 1 ≤ dz)
    (hk : 1 ≤ k) : Real.log 2 ≤ transverseEntropy dy dz k := by
  have hc : (1 : ℝ) ≤ (transverseCount dy dz k : ℝ) := by
    exact_mod_cast transverseCount_pos hy hz hk
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [transverseEntropy_eq_log]
  nlinarith

/-- **Bits on the boundary, from the boundary.** From the rupture `d ≥ 4` the quanta carry a
positive defect, and every cut carries at least one bit: area `≥ 4 ℓ_P² log 2`,
entropy `≥ log 2`. -/
theorem bits_on_boundary_of_rupture {d k dy dz : ℕ} {lp : ℝ} (hd : 4 ≤ d) (hlp : lp ≠ 0)
    (hy : 1 ≤ dy) (hz : 1 ≤ dz) (hk : 1 ≤ k) :
    0 < quantumDefect d k ∧ minkowskiFiberArea lp ≤ transverseArea lp dy dz k ∧
      Real.log 2 ≤ transverseEntropy dy dz k :=
  ⟨quantumDefect_pos hd hk, operational_area_ge_single_bit hlp hy hz hk,
    single_bit_le_transverseEntropy hy hz hk⟩

/-- The Bekenstein bit count on a cut is the de Sitter transverse area times `k`. -/
theorem transverseCount_eq (dy dz k : ℕ) :
    transverseCount dy dz k = cubeTransverseArea dy dz * k := rfl

/-- **The horizon holds at least the bits.** The de Sitter cube entropy
`(dy · dz) · k · log M` is at least the Bekenstein entropy `(dy · dz · k) · log 2`. -/
theorem cubeEntropy_ge_transverseEntropy {dy dz n c k : ℕ} (hM : 2 ≤ numCross n c) :
    transverseEntropy dy dz k ≤ cubeEntropy dy dz n c k := by
  have hlog : Real.log 2 ≤ Real.log (numCross n c) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  have h0 : (0 : ℝ) ≤ (dy : ℝ) * dz * k := by positivity
  rw [transverseEntropy_eq_log, cubeEntropy_eq_area_mul, entropy_eq, transverseCount_eq,
    cubeTransverseArea]
  push_cast
  calc (dy : ℝ) * dz * k * Real.log 2 ≤ (dy : ℝ) * dz * k * Real.log (numCross n c) :=
        mul_le_mul_of_nonneg_left hlog h0
    _ = (dy : ℝ) * dz * (k * Real.log (numCross n c)) := by ring

/-- **The operational bit limit bounds `Λ` from above**: `Λ_cube ≤ 3π / (ℓ² · S_bits)`. -/
theorem cubeCosmologicalConstant_le_operational {dy dz n c k : ℕ} {ℓ : ℝ} (hy : 1 ≤ dy)
    (hz : 1 ≤ dz) (hk : 1 ≤ k) (hM : 2 ≤ numCross n c) (hℓ : ℓ ≠ 0) :
    cubeCosmologicalConstant dy dz n c k ℓ ≤ 3 * π / (ℓ ^ 2 * transverseEntropy dy dz k) := by
  have hb := transverseEntropy_pos hy hz hk
  have hle := cubeEntropy_ge_transverseEntropy (dy := dy) (dz := dz) (k := k) hM
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  unfold cubeCosmologicalConstant entropyCosmologicalConstant
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hle hℓ2.le)

/-- **`C_N` is the operational limit.** The coherence constant equals `1` exactly below the
rupture (`d = 2, 3`) and exceeds `1` from `d ≥ 4`; there the bit is the fiber of area
`4 ℓ_P² log 2` and the quantum is positive. -/
theorem coherence_limit_iff {d : ℕ} (hd : 2 ≤ d) :
    Gnomon.CoherenceConstant d = 1 ↔ d = 2 ∨ d = 3 :=
  Gnomon.CoherenceConstant_eq_one_iff d hd

theorem fiber_bit_of_rupture {d : ℕ} (lp : ℝ) (hd : 4 ≤ d) :
    1 < Gnomon.CoherenceConstant d ∧ 0 < dimQuantum d ∧
      minkowskiFiberArea lp = 4 * lp ^ 2 * Real.log 2 :=
  ⟨Gnomon.one_lt_CoherenceConstant_of_four_le d hd, dimQuantum_pos hd,
    bekenstein_bit_area_eq_fiber_area lp⟩

end NRS3Horizonte
