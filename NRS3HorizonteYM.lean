/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under the NRS Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
import FibreSurgery
import SurgeryGapClosure
import NRS3Horizonte

/-!
# The mass of the fibre closes the chain

`FibreSurgery.massSq d = C_N(d)² - 1` is the squared mass of the fibre. It vanishes in
`d = 2, 3` and is strictly positive from `d ≥ 4`; the same threshold governs the quantum
defect of `HorizonCount`, the area of a Bekenstein bit and the horizon entropy.
-/

open Gnomon NRS3Bekenstein HorizonCount

namespace NRS3Horizonte

/-- The fibre mass is `C_N² - 1`. -/
theorem massSq_eq (d : ℕ) : FibreSurgery.massSq d = CoherenceConstantSq d - 1 := rfl

/-- Below the rupture the fibre mass is zero. -/
theorem massSq_zero_of_two_three {d : ℕ} (hd : d = 2 ∨ d = 3) : FibreSurgery.massSq d = 0 := by
  rcases hd with rfl | rfl
  · unfold FibreSurgery.massSq; rw [CoherenceConstantSq_two]; norm_num
  · unfold FibreSurgery.massSq; rw [CoherenceConstantSq_three]; norm_num

/-- **The whole chain from `d ≥ 4`.** The fibre mass has the floor `massSq 4 > 0`; the quanta
carry a positive defect; every cut holds at least one fibre-bit of area `4 ℓ_P² log 2` and
entropy `log 2`. -/
theorem mass_defect_bit_chain {d k dy dz : ℕ} {lp : ℝ} (hd : 4 ≤ d) (hlp : lp ≠ 0)
    (hy : 1 ≤ dy) (hz : 1 ≤ dz) (hk : 1 ≤ k) :
    FibreSurgery.massSq 4 ≤ FibreSurgery.massSq d ∧ 0 < FibreSurgery.massSq d ∧
      0 < quantumDefect d k ∧ minkowskiFiberArea lp ≤ transverseArea lp dy dz k ∧
      Real.log 2 ≤ transverseEntropy dy dz k := by
  obtain ⟨h1, h2, h3⟩ := bits_on_boundary_of_rupture (dy := dy) (dz := dz) (lp := lp) hd hlp hy hz hk
  exact ⟨FibreSurgery.massSq_floor hd, FibreSurgery.massSq_pos hd, h1, h2, h3⟩

/-- **Mass gap and bits from the same threshold.** The unified physical gap of YM is strictly
positive, and from `d ≥ 4` the fibre mass, the quantum defect and the bit carry the same
positivity. -/
theorem gap_and_bits {d k dy dz R : ℕ} {lp L σ : ℝ} (hd : 4 ≤ d) (hlp : lp ≠ 0)
    (hy : 1 ≤ dy) (hz : 1 ≤ dz) (hk : 1 ≤ k) (hL : 0 < L) (hσ : 0 < σ) (hR : 0 < R) :
    0 < SurgeryGapClosure.totalPhysicalGap L σ R ∧ 0 < FibreSurgery.massSq d ∧
      0 < quantumDefect d k ∧ minkowskiFiberArea lp ≤ transverseArea lp dy dz k :=
  by
  obtain ⟨-, h1, h2, h3, -⟩ := mass_defect_bit_chain (dy := dy) (dz := dz) (k := k) (lp := lp)
    hd hlp hy hz hk
  exact ⟨SurgeryGapClosure.totalPhysicalGap_pos L hL σ hσ R hR, h1, h2, h3⟩

end NRS3Horizonte
