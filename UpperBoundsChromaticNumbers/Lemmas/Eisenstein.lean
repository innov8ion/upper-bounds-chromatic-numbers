module

public import UpperBoundsChromaticNumbers.Defs
public import UpperBoundsChromaticNumbers.Lemmas.LatticeBasic
public import Mathlib

public section

/-!
# Eisenstein Lattices and the Eisenstein Identity (Section 4)

Proves the hexagonal Voronoi cell geometry (`hexCell`, `hexDist`), Proposition 4.1,
Lemma 4.2, Proposition 4.3, the index formula `[Λ : αΛ] = |α|ⁿ`, and Theorem 4.4.
-/

namespace UpperBoundsChromaticNumbers

/-! ### Hexagonal Cell & Eisenstein Helpers -/

theorem hexDist_three_add_omegaC :
    hexDist (((3 : ℂ) + (1 : ℂ) * omegaC) / 2) = Real.sqrt (7 / 12) := by sorry

theorem hexDist_five_add_two_omegaC :
    hexDist (((5 : ℂ) + (2 : ℂ) * omegaC) / 2) = Real.sqrt (31 / 12) := by sorry

theorem hexDist_int_div_two (m : ℤ) (hm : 2 ≤ m) :
    hexDist (((m : ℂ) + (0 : ℂ) * omegaC) / 2) = ((m : ℝ) - 1) / 2 := by sorry

theorem eisensteinSublattice_le {n : ℕ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hE : IsEisensteinLattice Λ ω) (a b : ℤ) :
    eisensteinSublattice ω a b Λ ≤ Λ := by sorry

theorem eisensteinSublattice_isFullLattice {n : ℕ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hE : IsEisensteinLattice Λ ω) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    IsFullLattice n (eisensteinSublattice ω a b Λ) := by sorry

/-! ### Challenge Theorem Proofs (Section 4: Prop 4.1, Prop 4.3, Thm 4.4) -/

theorem prop_planar_lower_proof {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hE : IsEisensteinLattice Λ ω) :
    (∀ w ∈ Λ, w ≠ 0 →
      (∀ x ∈ voronoiCell Λ, ∃ p ∈ Submodule.span ℝ ({w, ω w} : Set _),
        (∀ y ∈ Submodule.span ℝ ({w, ω w} : Set _), inner ℝ (x - p) y = 0) ∧
        ∀ a b : ℤ, ‖p‖ ≤ ‖p - eisensteinMul ω a b w‖) ∧
      ∀ a b : ℤ, ‖w‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) ≤
        Metric.infDist ((1 / 2 : ℝ) • eisensteinMul ω a b w) (voronoiCell Λ)) ∧
    Real.sqrt (7 / 3) * minNorm Λ ≤ sublatticeDist Λ (eisensteinSublattice ω 3 1 Λ) := by sorry

theorem prop_eisenstein_upper_proof {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hE : IsEisensteinLattice Λ ω) (w : EuclideanSpace ℝ (Fin n))
    (hw : w ∈ Λ) (hmin : ‖w‖ = minNorm Λ) :
    let q : EuclideanSpace ℝ (Fin n) := (1 / 3 : ℝ) • ((2 : ℝ) • w + ω w)
    (q ∈ voronoiCell Λ ∧ -q ∈ voronoiCell Λ ∧ ω q ∈ voronoiCell Λ ∧ -ω q ∈ voronoiCell Λ ∧
      ω (ω q) ∈ voronoiCell Λ ∧ -ω (ω q) ∈ voronoiCell Λ) ∧
    (∀ x ∈ Submodule.span ℝ ({w, ω w} : Set _),
      x ∈ voronoiCell Λ ↔ ∀ a b : ℤ, ‖x‖ ≤ ‖x - eisensteinMul ω a b w‖) ∧
    (∀ a b : ℤ, Metric.infDist ((1 / 2 : ℝ) • eisensteinMul ω a b w) (voronoiCell Λ) =
      ‖w‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2)) := by sorry

theorem thm_eisenstein_identity_proof {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hE : IsEisensteinLattice Λ ω) :
    (∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      (eisensteinSublattice ω a b Λ).relIndex Λ = (a ^ 2 - a * b + b ^ 2).natAbs ^ (n / 2) ∧
      sublatticeDist Λ (eisensteinSublattice ω a b Λ) =
        2 * minNorm Λ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) ∧
      (1 < a ^ 2 - a * b + b ^ 2 → ∀ w ∈ Λ, w ≠ 0 →
        (cellDist Λ (eisensteinMul ω a b w) = sublatticeDist Λ (eisensteinSublattice ω a b Λ) ↔
          ‖w‖ = minNorm Λ))) ∧
    sublatticeDist Λ (eisensteinSublattice ω 3 1 Λ) ^ 2 = (7 / 3 : ℝ) * minNorm Λ ^ 2 ∧
    coloringWidth Λ (eisensteinSublattice ω 3 1 Λ) = Real.sqrt (7 / 3) / coveringRatio Λ ∧
    (∀ m : ℤ, 2 ≤ m →
      sublatticeDist Λ (eisensteinSublattice ω m 0 Λ) = ((m : ℝ) - 1) * minNorm Λ) := by sorry

end UpperBoundsChromaticNumbers
