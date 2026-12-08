/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under the NRS Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Physlib.CondensedMatter.TightBindingChain.Basic

/-!
# Staggered Yukawa mass on the Physlib tight-binding chain

The periodic chain `T.hamiltonian` of Physlib is coupled to a scalar field with vacuum
expectation value `v` through a **staggered** (Kogut–Susskind) Dirac mass:

  `H_m = T.hamiltonian + m • S`,   `S = ∑ n, (-1)^n |n⟩⟨n|`,   `m = y * v`.

A uniform shift `E0 ↦ E0 + y v` only translates the band `E(k) = E0 - 2 t cos (k a)` and
opens no gap; the staggered term does.

* `sublatticeOp_comp_self`: `S ∘ S = id`.
* `sublatticeOp_comp_hoppingOp`: for even `N`, `S ∘ K = -(K ∘ S)` with `K = T.hamiltonian - E0`.
* `mass_mul_norm_le`: for even `N`, `|m| ‖ψ‖ ≤ ‖(H_m - E0) ψ‖`, since
  `‖(H_m - E0) ψ‖² = m² ‖ψ‖² + ‖K ψ‖²`.
* `mass_le_norm_eigenvalue_sub`: every eigenvalue satisfies `|m| ≤ ‖E - E0‖`, so the open
  interval `(E0 - |m|, E0 + |m|)` of width `2 |m| = 2 |y v|` carries no spectrum.
* `staggeredHamiltonian_bandEdgeState`, `exists_eigenvalue_norm_sub_eq`: for `4 ∣ N` the
  band-edge state `φ_i + φ_{-i}` (mode `k a = ±π/2`) has `H_m ψ = (E0 + m) ψ`, so the gap
  is exactly `2 |m|`.
* `yukawaHamiltonian_vev_zero`: `v = 0` recovers `T.hamiltonian` exactly.
-/

@[expose] public section

namespace NRS3Horizonte.YukawaStaggeredChain

open CondensedMatter TightBindingChain
open scoped InnerProductSpace ComplexConjugate

variable (T : TightBindingChain)

/-- Sublattice sign `(-1)^n` of site `n`. -/
def sublatticeSign (n : Fin T.N) : ℂ := (-1) ^ (n : ℕ)

/-- Sublattice operator `S = ∑ n, (-1)^n |n⟩⟨n|`. -/
noncomputable def sublatticeOp : T.HilbertSpace →ₗ[ℂ] T.HilbertSpace :=
  ∑ n : Fin T.N, sublatticeSign T n • |n⟩⟨n|

/-- Hopping part `K = T.hamiltonian - E0`. -/
noncomputable def hoppingOp : T.HilbertSpace →ₗ[ℂ] T.HilbertSpace :=
  T.hamiltonian - (T.E0 : ℂ) • LinearMap.id

/-- Hamiltonian with staggered mass `m`: `T.hamiltonian + m • S`. -/
noncomputable def staggeredHamiltonian (m : ℝ) : T.HilbertSpace →ₗ[ℂ] T.HilbertSpace :=
  T.hamiltonian + (m : ℂ) • sublatticeOp T

/-! ### Sublattice signs -/

lemma sublatticeSign_mul_self (n : Fin T.N) : sublatticeSign T n * sublatticeSign T n = 1 := by
  rw [sublatticeSign, ← mul_pow]; norm_num

lemma conj_sublatticeSign (n : Fin T.N) : conj (sublatticeSign T n) = sublatticeSign T n := by
  simp [sublatticeSign]

lemma neg_one_pow_mod_of_even {N : ℕ} (hN : Even N) (a : ℕ) :
    (-1 : ℂ) ^ (a % N) = (-1) ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, hN.neg_one_pow, one_pow, one_mul]

lemma sublatticeSign_add_one (hN : Even T.N) (n : Fin T.N) :
    sublatticeSign T (n + 1) = -sublatticeSign T n := by
  simp only [sublatticeSign, Fin.val_add, neg_one_pow_mod_of_even hN, pow_add]
  rw [Fin.val_one', neg_one_pow_mod_of_even hN]
  ring

lemma sublatticeSign_sub_one (hN : Even T.N) (n : Fin T.N) :
    sublatticeSign T (n - 1) = -sublatticeSign T n := by
  have h := sublatticeSign_add_one T hN (n - 1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

/-! ### Action on localized states -/

lemma sublatticeOp_apply_localizedState (n : Fin T.N) :
    sublatticeOp T |n⟩ = sublatticeSign T n • |n⟩ := by
  simp [sublatticeOp, localizedComp_apply_localizedState]

lemma hoppingOp_apply_localizedState (n : Fin T.N) :
    hoppingOp T |n⟩ = -(T.t : ℂ) • (|n + 1⟩ + |n - 1⟩) := by
  simp only [hoppingOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    hamiltonian_apply_localizedState]
  module

/-! ### Operator algebra -/

lemma sublatticeOp_comp_self : sublatticeOp T ∘ₗ sublatticeOp T = LinearMap.id := by
  refine (localizedState (T := T)).toBasis.ext fun n => ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.id_apply,
    sublatticeOp_apply_localizedState, map_smul, smul_smul, sublatticeSign_mul_self, one_smul]

lemma sublatticeOp_comp_hoppingOp (hN : Even T.N) :
    sublatticeOp T ∘ₗ hoppingOp T = -(hoppingOp T ∘ₗ sublatticeOp T) := by
  refine (localizedState (T := T)).toBasis.ext fun n => ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearMap.neg_apply,
    sublatticeOp_apply_localizedState, hoppingOp_apply_localizedState, map_smul, map_add,
    sublatticeSign_add_one T hN, sublatticeSign_sub_one T hN]
  module

lemma sublatticeOp_hermitian (ψ φ : T.HilbertSpace) :
    ⟪sublatticeOp T ψ, φ⟫_ℂ = ⟪ψ, sublatticeOp T φ⟫_ℂ := by
  simp only [sublatticeOp, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_sublatticeSign,
    localizedComp_adjoint]

lemma hoppingOp_hermitian (ψ φ : T.HilbertSpace) :
    ⟪hoppingOp T ψ, φ⟫_ℂ = ⟪ψ, hoppingOp T φ⟫_ℂ := by
  simp only [hoppingOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hamiltonian_hermitian]

/-- The staggered Hamiltonian is Hermitian. -/
theorem staggeredHamiltonian_hermitian (m : ℝ) (ψ φ : T.HilbertSpace) :
    ⟪staggeredHamiltonian T m ψ, φ⟫_ℂ = ⟪ψ, staggeredHamiltonian T m φ⟫_ℂ := by
  simp only [staggeredHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hamiltonian_hermitian, sublatticeOp_hermitian]

/-- Zero mass recovers the Physlib chain. -/
theorem staggeredHamiltonian_zero : staggeredHamiltonian T 0 = T.hamiltonian := by
  simp [staggeredHamiltonian]

lemma staggeredHamiltonian_sub_E0 (m : ℝ) (ψ : T.HilbertSpace) :
    staggeredHamiltonian T m ψ - (T.E0 : ℂ) • ψ = (m : ℂ) • sublatticeOp T ψ + hoppingOp T ψ := by
  simp only [staggeredHamiltonian, hoppingOp, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply]
  abel

/-! ### Spectral gap -/

lemma norm_sublatticeOp (ψ : T.HilbertSpace) : ‖sublatticeOp T ψ‖ = ‖ψ‖ := by
  have h : ‖sublatticeOp T ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, sublatticeOp_hermitian,
      ← LinearMap.comp_apply, sublatticeOp_comp_self, LinearMap.id_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma re_inner_sublatticeOp_hoppingOp (hN : Even T.N) (ψ : T.HilbertSpace) :
    (⟪sublatticeOp T ψ, hoppingOp T ψ⟫_ℂ).re = 0 := by
  have h : ⟪sublatticeOp T ψ, hoppingOp T ψ⟫_ℂ = -conj ⟪sublatticeOp T ψ, hoppingOp T ψ⟫_ℂ := by
    calc ⟪sublatticeOp T ψ, hoppingOp T ψ⟫_ℂ
        = ⟪ψ, (sublatticeOp T ∘ₗ hoppingOp T) ψ⟫_ℂ := by
          rw [sublatticeOp_hermitian, LinearMap.comp_apply]
      _ = -⟪ψ, hoppingOp T (sublatticeOp T ψ)⟫_ℂ := by
          rw [sublatticeOp_comp_hoppingOp T hN, LinearMap.neg_apply, LinearMap.comp_apply,
            inner_neg_right]
      _ = -⟪hoppingOp T ψ, sublatticeOp T ψ⟫_ℂ := by rw [hoppingOp_hermitian]
      _ = -conj ⟪sublatticeOp T ψ, hoppingOp T ψ⟫_ℂ := by rw [inner_conj_symm]
  have h2 := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at h2
  linarith

/-- **Gap bound:** `‖(H_m - E0) ψ‖² = m² ‖ψ‖² + ‖K ψ‖² ≥ m² ‖ψ‖²` (for even `N`). -/
theorem mass_mul_norm_le (hN : Even T.N) (m : ℝ) (ψ : T.HilbertSpace) :
    |m| * ‖ψ‖ ≤ ‖staggeredHamiltonian T m ψ - (T.E0 : ℂ) • ψ‖ := by
  rw [staggeredHamiltonian_sub_E0]
  have hsq := @norm_add_sq ℂ _ _ _ _ ((m : ℂ) • sublatticeOp T ψ) (hoppingOp T ψ)
  have hre : RCLike.re ((m : ℂ) * ⟪sublatticeOp T ψ, hoppingOp T ψ⟫_ℂ) = 0 := by
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul, re_inner_sublatticeOp_hoppingOp T hN,
      mul_zero]
  rw [inner_smul_left, Complex.conj_ofReal, hre, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, norm_sublatticeOp] at hsq
  have h0 := norm_nonneg ((m : ℂ) • sublatticeOp T ψ + hoppingOp T ψ)
  have h1 : 0 ≤ |m| * ‖ψ‖ := mul_nonneg (abs_nonneg m) (norm_nonneg ψ)
  nlinarith [sq_nonneg ‖hoppingOp T ψ‖]

/-- **Spectral gap:** every eigenvalue `E` of `H_m` satisfies `|m| ≤ ‖E - E0‖`. -/
theorem mass_le_norm_eigenvalue_sub (hN : Even T.N) (m : ℝ) {E : ℂ} {ψ : T.HilbertSpace}
    (hψ : ψ ≠ 0) (hE : staggeredHamiltonian T m ψ = E • ψ) :
    |m| ≤ ‖E - T.E0‖ := by
  have h := mass_mul_norm_le T hN m ψ
  rw [hE, ← sub_smul, norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hψ)

/-! ### Optimality of the gap (`4 ∣ N`) -/

/-- Plane wave `φ_ζ = ∑ n, ζ^n |n⟩`. For `ζ = ±i` it is the mode `k a = ±π/2`. -/
noncomputable def planeWave (ζ : ℂ) : T.HilbertSpace :=
  ∑ n : Fin T.N, ζ ^ (n : ℕ) • |n⟩

lemma pow_mod_of_pow_eq_one {ζ : ℂ} {N : ℕ} (h : ζ ^ N = 1) (a : ℕ) :
    ζ ^ (a % N) = ζ ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, h, one_pow, one_mul]

lemma pow_val_add_one {ζ : ℂ} (h : ζ ^ T.N = 1) (n : Fin T.N) :
    ζ ^ ((n + 1 : Fin T.N) : ℕ) = ζ * ζ ^ (n : ℕ) := by
  rw [Fin.val_add, pow_mod_of_pow_eq_one h, Fin.val_one', pow_add,
    pow_mod_of_pow_eq_one h, pow_one, mul_comm]

lemma pow_val_sub_one {ζ : ℂ} (h : ζ ^ T.N = 1) (h2 : ζ ^ 2 = -1) (n : Fin T.N) :
    ζ ^ ((n - 1 : Fin T.N) : ℕ) = -ζ * ζ ^ (n : ℕ) := by
  have h1 := pow_val_add_one T h (n - 1)
  rw [sub_add_cancel] at h1
  rw [h1, ← mul_assoc, neg_mul, ← sq, h2]
  ring

lemma pow_N_eq_one_of_sq {ζ : ℂ} (h4 : 4 ∣ T.N) (h2 : ζ ^ 2 = -1) : ζ ^ T.N = 1 := by
  obtain ⟨k, hk⟩ := h4
  rw [hk, pow_mul, show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, h2]
  norm_num

/-- The hopping annihilates the mode `k a = ±π/2`: `ζ + ζ⁻¹ = 0` when `ζ² = -1`. -/
lemma hoppingOp_planeWave {ζ : ℂ} (h4 : 4 ∣ T.N) (h2 : ζ ^ 2 = -1) :
    hoppingOp T (planeWave T ζ) = 0 := by
  have hN := pow_N_eq_one_of_sq T h4 h2
  have e1 : ∑ n : Fin T.N, ζ ^ (n : ℕ) • |n + 1⟩ =
      ∑ n : Fin T.N, (-ζ * ζ ^ (n : ℕ)) • (|n⟩ : T.HilbertSpace) := by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin T.N))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Equiv.coe_addRight, pow_val_add_one T hN, ← mul_assoc, neg_mul, ← sq, h2]
    simp
  have e2 : ∑ n : Fin T.N, ζ ^ (n : ℕ) • |n - 1⟩ =
      ∑ n : Fin T.N, (ζ * ζ ^ (n : ℕ)) • (|n⟩ : T.HilbertSpace) := by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.subRight (1 : Fin T.N))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Equiv.subRight_apply, pow_val_sub_one T hN h2, ← mul_assoc, mul_neg, ← sq, h2]
    simp
  have hK : hoppingOp T (planeWave T ζ) = -(T.t : ℂ) •
      (∑ n : Fin T.N, ζ ^ (n : ℕ) • |n + 1⟩ + ∑ n : Fin T.N, ζ ^ (n : ℕ) • |n - 1⟩) := by
    simp only [planeWave, map_sum, map_smul, hoppingOp_apply_localizedState, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by module
  rw [hK, e1, e2, ← Finset.sum_add_distrib]
  simp

/-- The sublattice operator swaps `φ_ζ ↔ φ_{-ζ}`. -/
lemma sublatticeOp_planeWave (ζ : ℂ) : sublatticeOp T (planeWave T ζ) = planeWave T (-ζ) := by
  simp only [planeWave, map_sum, map_smul, sublatticeOp_apply_localizedState, smul_smul,
    sublatticeSign]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_comm, ← mul_pow, neg_one_mul]

lemma inner_localizedState_planeWave (ζ : ℂ) (q : Fin T.N) :
    ⟪|q⟩, planeWave T ζ⟫_ℂ = ζ ^ (q : ℕ) := by
  simp only [planeWave, inner_sum, inner_smul_right, localizedState_orthonormal_eq_ite, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Band-edge state `ψ = φ_i + φ_{-i}` (supported on even sites). -/
noncomputable def bandEdgeState : T.HilbertSpace :=
  planeWave T Complex.I + planeWave T (-Complex.I)

lemma bandEdgeState_ne_zero : bandEdgeState T ≠ 0 := by
  intro h
  have h0 := congrArg (fun ψ => ⟪(|0⟩ : T.HilbertSpace), ψ⟫_ℂ) h
  simp only [bandEdgeState, inner_add_right, inner_localizedState_planeWave, Fin.val_zero,
    pow_zero, inner_zero_right] at h0
  norm_num at h0

/-- **Optimality:** for `4 ∣ N`, `E0 + m` is an eigenvalue of `H_m`; the gap is
exactly `2 |m|`. -/
theorem staggeredHamiltonian_bandEdgeState (h4 : 4 ∣ T.N) (m : ℝ) :
    staggeredHamiltonian T m (bandEdgeState T) =
      ((T.E0 + m : ℝ) : ℂ) • bandEdgeState T := by
  have hK : hoppingOp T (bandEdgeState T) = 0 := by
    rw [bandEdgeState, map_add, hoppingOp_planeWave T h4 Complex.I_sq,
      hoppingOp_planeWave T h4 (by rw [neg_sq, Complex.I_sq]), add_zero]
  have hS : sublatticeOp T (bandEdgeState T) = bandEdgeState T := by
    rw [bandEdgeState, map_add, sublatticeOp_planeWave, sublatticeOp_planeWave, neg_neg,
      add_comm]
  have h := staggeredHamiltonian_sub_E0 T m (bandEdgeState T)
  rw [hS, hK, add_zero, sub_eq_iff_eq_add] at h
  rw [h, Complex.ofReal_add, add_smul, add_comm]

/-- **Exact gap:** for `4 ∣ N` some eigenvalue lies at distance exactly `|m|` from `E0`,
so the bound `mass_le_norm_eigenvalue_sub` is sharp. -/
theorem exists_eigenvalue_norm_sub_eq (h4 : 4 ∣ T.N) (m : ℝ) :
    ∃ (E : ℂ) (ψ : T.HilbertSpace), ψ ≠ 0 ∧ staggeredHamiltonian T m ψ = E • ψ ∧
      ‖E - T.E0‖ = |m| :=
  ⟨((T.E0 + m : ℝ) : ℂ), bandEdgeState T, bandEdgeState_ne_zero T,
    staggeredHamiltonian_bandEdgeState T h4 m, by
      rw [Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]⟩

/-! ### Yukawa layer -/

/-- Yukawa mass `|y v|`: half-width of the gap of the staggered Hamiltonian. -/
noncomputable def yukawaMass (y v : ℝ) : ℝ := |y * v|

/-- Yukawa-coupled chain with vacuum expectation value `v`: staggered mass `y v`. -/
noncomputable def yukawaHamiltonian (y v : ℝ) : T.HilbertSpace →ₗ[ℂ] T.HilbertSpace :=
  staggeredHamiltonian T (y * v)

theorem yukawaHamiltonian_vev_zero (y : ℝ) : yukawaHamiltonian T y 0 = T.hamiltonian := by
  simp [yukawaHamiltonian, staggeredHamiltonian_zero]

theorem yukawaHamiltonian_hermitian (y v : ℝ) (ψ φ : T.HilbertSpace) :
    ⟪yukawaHamiltonian T y v ψ, φ⟫_ℂ = ⟪ψ, yukawaHamiltonian T y v φ⟫_ℂ :=
  staggeredHamiltonian_hermitian T (y * v) ψ φ

theorem yukawaMass_pos {y v : ℝ} (hy : y ≠ 0) (hv : v ≠ 0) : 0 < yukawaMass y v :=
  abs_pos.mpr (mul_ne_zero hy hv)

/-- **Yukawa gap:** no eigenvalue of `yukawaHamiltonian` lies closer than
`yukawaMass y v = |y v|` to `E0`; the gap is at least `2 |y v|`. -/
theorem yukawaMass_le_norm_eigenvalue_sub (hN : Even T.N) (y v : ℝ) {E : ℂ}
    {ψ : T.HilbertSpace} (hψ : ψ ≠ 0) (hE : yukawaHamiltonian T y v ψ = E • ψ) :
    yukawaMass y v ≤ ‖E - T.E0‖ :=
  mass_le_norm_eigenvalue_sub T hN (y * v) hψ hE

/-- **Exact Yukawa gap:** for `4 ∣ N` some eigenvalue lies at distance exactly
`yukawaMass y v` from `E0`; the gap is `2 |y v|`. -/
theorem exists_eigenvalue_norm_sub_eq_yukawaMass (h4 : 4 ∣ T.N) (y v : ℝ) :
    ∃ (E : ℂ) (ψ : T.HilbertSpace), ψ ≠ 0 ∧ yukawaHamiltonian T y v ψ = E • ψ ∧
      ‖E - T.E0‖ = yukawaMass y v :=
  exists_eigenvalue_norm_sub_eq T h4 (y * v)

end NRS3Horizonte.YukawaStaggeredChain
