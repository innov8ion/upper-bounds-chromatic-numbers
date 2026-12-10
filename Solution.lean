module

public import UpperBoundsChromaticNumbers
public import Mathlib

public section

/-!
# Proved Solution — arXiv:2609.20436v1

Delegates each compared theorem to its modular proof under `UpperBoundsChromaticNumbers/Lemmas/`.
-/

namespace UpperBoundsChromaticNumbers

theorem prop_width_criterion {n : ℕ} (hn : 0 < n)
    (Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (hΛ : IsFullLattice n Λ) (hΓ : IsFullLattice n Γ) (hle : Γ ≤ Λ)
    (hd : 1 < coloringWidth Λ Γ) :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < coloringWidth Λ Γ → ChromaticIntervalLe n (Γ.relIndex Λ) ℓ) ∧
      ChromaticLe n (Γ.relIndex Λ) :=
  prop_width_criterion_proof hn Λ Γ hΛ hΓ hle hd

theorem lem_midpoint {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    cellDist Λ v = 2 * Metric.infDist ((1 / 2 : ℝ) • v) (voronoiCell Λ) :=
  lem_midpoint_proof Λ v

theorem thm_dim4_43 :
    (∃ Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin 4)), IsFullLattice 4 Λ ∧ IsFullLattice 4 Γ ∧
      Γ ≤ Λ ∧ Γ.relIndex Λ = 43 ∧ 100411 / 100000 < coloringWidth Λ Γ) ∧
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ ≤ 100411 / 100000 → ChromaticIntervalLe 4 43 ℓ) ∧
      ChromaticLe 4 43 :=
  thm_dim4_43_proof

theorem thm_dim5_132 :
    (∃ Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin 5)), IsFullLattice 5 Λ ∧ IsFullLattice 5 Γ ∧
      Γ ≤ Λ ∧ Γ.relIndex Λ = 132 ∧ 101 / 100 < coloringWidth Λ Γ) ∧
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ ≤ 101 / 100 → ChromaticIntervalLe 5 132 ℓ) ∧
      ChromaticLe 5 132 :=
  thm_dim5_132_proof

theorem prop_planar_lower {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hE : IsEisensteinLattice Λ ω) :
    (∀ w ∈ Λ, w ≠ 0 →
      (∀ x ∈ voronoiCell Λ, ∃ p ∈ Submodule.span ℝ ({w, ω w} : Set _),
        (∀ y ∈ Submodule.span ℝ ({w, ω w} : Set _), inner ℝ (x - p) y = 0) ∧
        ∀ a b : ℤ, ‖p‖ ≤ ‖p - eisensteinMul ω a b w‖) ∧
      ∀ a b : ℤ, ‖w‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2) ≤
        Metric.infDist ((1 / 2 : ℝ) • eisensteinMul ω a b w) (voronoiCell Λ)) ∧
    Real.sqrt (7 / 3) * minNorm Λ ≤ sublatticeDist Λ (eisensteinSublattice ω 3 1 Λ) :=
  prop_planar_lower_proof hn Λ ω hE

theorem prop_eisenstein_upper {n : ℕ} (hn : 0 < n)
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
      ‖w‖ * hexDist (((a : ℂ) + (b : ℂ) * omegaC) / 2)) :=
  prop_eisenstein_upper_proof hn Λ ω hE w hw hmin

theorem thm_eisenstein_identity {n : ℕ} (hn : 0 < n)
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
      sublatticeDist Λ (eisensteinSublattice ω m 0 Λ) = ((m : ℝ) - 1) * minNorm Λ) :=
  thm_eisenstein_identity_proof hn Λ ω hE

theorem cor_exact_widths_D4_E6Dual_E8 :
    (∃ ω, IsEisensteinLattice D4Lattice ω ∧ coveringRatio D4Lattice = Real.sqrt 2 ∧
      coloringWidth D4Lattice (eisensteinSublattice ω 3 1 D4Lattice) = Real.sqrt (7 / 6) ∧
      (eisensteinSublattice ω 3 1 D4Lattice).relIndex D4Lattice = 49 ∧
      ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (7 / 6) → ChromaticIntervalLe 4 49 ℓ) ∧
    (∃ ω, IsEisensteinLattice E6DualLattice ω ∧ coveringRatio E6DualLattice = Real.sqrt 2 ∧
      coloringWidth E6DualLattice (eisensteinSublattice ω 3 1 E6DualLattice) = Real.sqrt (7 / 6) ∧
      (eisensteinSublattice ω 3 1 E6DualLattice).relIndex E6DualLattice = 343 ∧
      ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (7 / 6) → ChromaticIntervalLe 6 343 ℓ) ∧
    (∃ ω, IsEisensteinLattice E8Lattice ω ∧ coveringRatio E8Lattice = Real.sqrt 2 ∧
      coloringWidth E8Lattice (eisensteinSublattice ω 3 1 E8Lattice) = Real.sqrt (7 / 6) ∧
      (eisensteinSublattice ω 3 1 E8Lattice).relIndex E8Lattice = 2401 ∧
      ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (7 / 6) → ChromaticIntervalLe 8 2401 ℓ) :=
  cor_exact_widths_D4_E6Dual_E8_proof

theorem prop_product_rule {s : ℕ} (hs : 0 < s) (ns : Fin s → ℕ) (hns : ∀ i, 0 < ns i)
    (Λs Γs : (i : Fin s) → AddSubgroup (EuclideanSpace ℝ (Fin (ns i))))
    (hΛ : ∀ i, IsFullLattice (ns i) (Λs i)) (hΓ : ∀ i, IsFullLattice (ns i) (Γs i))
    (hle : ∀ i, Γs i ≤ Λs i) (hd : ∀ i, 0 < coloringWidth (Λs i) (Γs i)) :
    let invSum : ℝ := ∑ i, 1 / coloringWidth (Λs i) (Γs i) ^ 2
    let dMax : ℝ := Real.sqrt (1 / invSum)
    (∀ t : Fin s → ℝ, (∀ i, 0 < t i) →
      coloringWidth (scaledOrthDirectSum ns Λs t) (scaledOrthDirectSum ns Γs t) ≤ dMax) ∧
    (∀ t : Fin s → ℝ, (∀ i, 0 < t i) →
      (coloringWidth (scaledOrthDirectSum ns Λs t) (scaledOrthDirectSum ns Γs t) = dMax ↔
        ∃ c : ℝ, 0 < c ∧ ∀ i,
          (t i * Metric.diam (voronoiCell (Λs i))) ^ 2 = c / coloringWidth (Λs i) (Γs i) ^ 2)) ∧
    (∃ t : Fin s → ℝ, (∀ i, 0 < t i) ∧
      coloringWidth (scaledOrthDirectSum ns Λs t) (scaledOrthDirectSum ns Γs t) = dMax) ∧
    (invSum < 1 → ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < dMax →
      ChromaticIntervalLe (∑ i, ns i) (∏ i, (Γs i).relIndex (Λs i)) ℓ) :=
  prop_product_rule_proof hs ns hns Λs Γs hΛ hΓ hle hd

theorem thm_dim10_45619 :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (217 / 214) → ChromaticIntervalLe 10 45619 ℓ) ∧
      ChromaticLe 10 45619 :=
  thm_dim10_45619_proof

theorem cor_dim9_9604 :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (63 / 61) → ChromaticIntervalLe 9 9604 ℓ) ∧
      ChromaticLe 9 9604 :=
  cor_dim9_9604_proof

theorem lem_inradius {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (hΛ : IsFullLattice n Λ)
    (v : EuclideanSpace ℝ (Fin n)) (hv : minNorm Λ ≤ ‖v‖) :
    cellDist Λ v ≤ ‖v‖ - minNorm Λ :=
  lem_inradius_proof hn Λ hΛ v hv

theorem prop_shell_floor {n : ℕ} (hn : 0 < n)
    (Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (hΛ : IsFullLattice n Λ) (hΓ : IsFullLattice n Γ) (hle : Γ ≤ Λ)
    (γ sStar : ℝ) (hγ : 0 < γ) (hs : 0 < sStar)
    (hHermite : minNorm Γ ^ n ≤ Real.sqrt (γ ^ n) * ZLattice.covolume Γ.toIntSubmodule)
    (hShell : ∀ v ∈ Λ, v ≠ 0 → ‖v‖ ^ 2 < sStar → cellDist Λ v < Metric.diam (voronoiCell Λ))
    (hProp : 1 ≤ coloringWidth Λ Γ) :
    Real.sqrt (sStar ^ n) / (Real.sqrt (γ ^ n) * ZLattice.covolume Λ.toIntSubmodule) ≤
      (Γ.relIndex Λ : ℝ) :=
  prop_shell_floor_proof hn Λ Γ hΛ hΓ hle γ sStar hγ hs hHermite hShell hProp

theorem lem_radial_witness {n : ℕ} (hn : 0 < n)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (hΛ : IsFullLattice n Λ)
    (e : ℕ) (he : 0 < e)
    (hInt : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ k : ℤ, inner ℝ x y = (k : ℝ) / (e : ℝ))
    (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Λ) (N : ℝ) (hN : ‖v‖ ^ 2 = N)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (hShell : ∀ u ∈ Λ, u ≠ 0 → ‖u‖ ^ 2 < 4 * s ^ 2 * N →
      s * ((⌊(e : ℝ) * Real.sqrt (N * ‖u‖ ^ 2)⌋ : ℤ) : ℝ) / (e : ℝ) ≤ ‖u‖ ^ 2 / 2) :
    s • v ∈ voronoiCell Λ ∧ cellDist Λ v ≤ (1 - 2 * s) * Real.sqrt N :=
  lem_radial_witness_proof hn Λ hΛ e he hInt v hv N hN s hs0 hs1 hShell

theorem thm_e8_floor
    (hBlichfeldt : ∀ Γ : AddSubgroup (EuclideanSpace ℝ (Fin 8)),
      IsFullLattice 8 Γ → minNorm Γ ^ 8 ≤ (2 : ℝ) ^ 4 * ZLattice.covolume Γ.toIntSubmodule) :
    (∀ Γ ≤ E8Lattice, IsFullLattice 8 Γ → 1 ≤ coloringWidth E8Lattice Γ →
      2401 ≤ Γ.relIndex E8Lattice) ∧
    (∃ Γ ≤ E8Lattice, IsFullLattice 8 Γ ∧ 1 < coloringWidth E8Lattice Γ ∧
      Γ.relIndex E8Lattice = 2401) :=
  thm_e8_floor_proof hBlichfeldt

end UpperBoundsChromaticNumbers
