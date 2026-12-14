module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Logic.Equiv.Fin.Basic

public section

/-!
# Definitions for Upper Bounds on Chromatic Numbers of Euclidean Spaces

Every custom definition restated in `Challenge.lean` lives here in the exact same
declaration order. Proofs live in `UpperBoundsChromaticNumbers/Basic.lean` and
`UpperBoundsChromaticNumbers/Lemmas/*.lean`.
-/

namespace UpperBoundsChromaticNumbers

/-- A `k`-coloring of `ℝⁿ` is proper for the forbidden distance segment `[1, ℓ]` if no two
points of the same color lie at Euclidean distance in `[1, ℓ]`. -/
@[expose] def IsProperIntervalColoring (n k : ℕ) (ℓ : ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin k) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), 1 ≤ dist x y → dist x y ≤ ℓ → c x ≠ c y

/-- `χ(ℝⁿ, [1, ℓ]) ≤ k`: there exists a `k`-coloring of `ℝⁿ` proper for `[1, ℓ]`. -/
@[expose] def ChromaticIntervalLe (n k : ℕ) (ℓ : ℝ) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin n) → Fin k, IsProperIntervalColoring n k ℓ c

/-- `χ(ℝⁿ) ≤ k`: there exists a `k`-coloring of `ℝⁿ` with no monochromatic unit-distance pair. -/
@[expose] def ChromaticLe (n k : ℕ) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin n) → Fin k,
    ∀ x y : EuclideanSpace ℝ (Fin n), dist x y = 1 → c x ≠ c y

/-- A full-rank lattice in `ℝⁿ`: an additive subgroup spanned over `ℤ` by an `ℝ`-basis. -/
@[expose] def IsFullLattice (n : ℕ) (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
    (Λ : Set (EuclideanSpace ℝ (Fin n))) =
      (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n)))

/-- The Voronoi cell of the origin for a lattice `Λ ⊂ ℝⁿ`. -/
@[expose] def voronoiCell {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ b ∈ Λ, ‖x‖ ≤ ‖x - b‖}

/-- Distance `D(v) = dist(V₀, v + V₀)` between the Voronoi cell `V₀` and its translate `v + V₀`. -/
@[expose] noncomputable def cellDist {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ voronoiCell Λ, ∃ y ∈ voronoiCell Λ, r = dist x (v + y)}

/-- Minimum distance `D(Γ) = inf_{v ∈ Γ \ {0}} D(v)` between distinct same-colored Voronoi cells. -/
@[expose] noncomputable def sublatticeDist {n : ℕ}
    (Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ Γ, v ≠ 0 ∧ r = cellDist Λ v}

/-- Covering radius `R(Λ) = sup_{x ∈ V₀} ‖x‖` of a lattice `Λ`. -/
@[expose] noncomputable def coveringRadius {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x => ‖x‖) '' voronoiCell Λ)

/-- Shortest nonzero vector length `λ₁(Λ) = inf_{v ∈ Λ \ {0}} ‖v‖`. -/
@[expose] noncomputable def minNorm {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ Λ, v ≠ 0 ∧ r = ‖v‖}

/-- Width `d(Λ, Γ) = D(Γ) / diam(V₀)` of a lattice coloring `(Λ, Γ)`. -/
@[expose] noncomputable def coloringWidth {n : ℕ}
    (Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sublatticeDist Λ Γ / Metric.diam (voronoiCell Λ)

/-- Covering-to-packing ratio `ρ(Λ) = 2 R(Λ) / λ₁(Λ)`. -/
@[expose] noncomputable def coveringRatio {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (2 * coveringRadius Λ) / minNorm Λ

/-- The primitive cube root of unity `ω = e^{2πi/3} = -1/2 + (√3/2) i ∈ ℂ`. -/
@[expose] noncomputable def omegaC : ℂ :=
  ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

/-- The hexagonal Voronoi cell `H₁ ⊂ ℂ` of the Eisenstein integers `ℤ[ω]`. -/
@[expose] def hexCell : Set ℂ :=
  {z | ∀ a b : ℤ, ‖z‖ ≤ ‖z - ((a : ℂ) + (b : ℂ) * omegaC)‖}

/-- Euclidean distance `dist(z, H₁)` in `ℂ` from `z` to the hexagonal Voronoi cell `H₁`. -/
@[expose] noncomputable def hexDist (z : ℂ) : ℝ :=
  Metric.infDist z hexCell

/-- A full-rank lattice `Λ ⊂ ℝⁿ` equipped with an orthogonal linear isometry `ω` satisfying
`ω² + ω + I = 0` (so `ω³ = I` with no nonzero fixed vectors, hence of order `3` in positive
dimension) and preserving `Λ`. -/
@[expose] def IsEisensteinLattice {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : Prop :=
  IsFullLattice n Λ ∧ (∀ x, ω (ω x) + ω x + x = 0) ∧ (∀ x ∈ Λ, ω x ∈ Λ)

/-- Multiplication by `a + b ω ∈ ℤ[ω]` on an Eisenstein space. -/
@[expose] noncomputable def eisensteinMul {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (a b : ℤ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (a : ℝ) • LinearMap.id + (b : ℝ) • ω.toLinearMap

/-- The sublattice `(a + b ω) Λ` of an Eisenstein lattice `Λ`. -/
@[expose] noncomputable def eisensteinSublattice {n : ℕ}
    (ω : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (a b : ℤ)
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
  AddSubgroup.map (eisensteinMul ω a b).toAddMonoidHom Λ

/-- The checkerboard lattice `D₄ = {x ∈ ℤ⁴ : ∑ xᵢ ∈ 2ℤ}`. -/
@[expose] def D4Lattice : AddSubgroup (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x | (∀ i, ∃ k : ℤ, x i = k) ∧ ∃ m : ℤ, ∑ i, x i = 2 * m}
  zero_mem' := ⟨fun i => ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx, mx, hmx⟩ ⟨hy, my, hmy⟩
    refine ⟨fun i => ?_, ⟨mx + my, by simp only [PiLp.add_apply, Finset.sum_add_distrib, hmx, hmy, Int.cast_add]; ring⟩⟩
    obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb]⟩
  neg_mem' := by
    rintro x ⟨hx, mx, hmx⟩
    refine ⟨fun i => ?_, ⟨-mx, by simp only [PiLp.neg_apply, Finset.sum_neg_distrib, hmx, Int.cast_neg]; ring⟩⟩
    obtain ⟨a, ha⟩ := hx i
    exact ⟨-a, by simp [ha]⟩

/-- The dual lattice `E₆*` realized in `ℂ³ ≃ ℝ⁶` as
`{(z₀, z₁, z₂) ∈ ℤ[ω]³ : z₀ + z₁ + z₂ ≡ 0 (mod 1 - ω)}`, scaled with `λ₁² = 2` and `R² = 1`. -/
@[expose] def E6DualLattice : AddSubgroup (EuclideanSpace ℝ (Fin 6)) where
  carrier := {x | ∃ a0 b0 a1 b1 a2 b2 : ℤ,
    x 0 = (a0 : ℝ) - (b0 : ℝ) / 2 ∧ x 1 = Real.sqrt 3 / 2 * (b0 : ℝ) ∧
    x 2 = (a1 : ℝ) - (b1 : ℝ) / 2 ∧ x 3 = Real.sqrt 3 / 2 * (b1 : ℝ) ∧
    x 4 = (a2 : ℝ) - (b2 : ℝ) / 2 ∧ x 5 = Real.sqrt 3 / 2 * (b2 : ℝ) ∧
    (3 : ℤ) ∣ (a0 + b0 + a1 + b1 + a2 + b2)}
  zero_mem' := ⟨0, 0, 0, 0, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a0, b0, a1, b1, a2, b2, h0, h1, h2, h3, h4, h5, hd⟩
      ⟨c0, d0, c1, d1, c2, d2, g0, g1, g2, g3, g4, g5, gd⟩
    refine ⟨a0 + c0, b0 + d0, a1 + c1, b1 + d1, a2 + c2, b2 + d2,
      by simp [h0, g0]; ring, by simp [h1, g1]; ring, by simp [h2, g2]; ring,
      by simp [h3, g3]; ring, by simp [h4, g4]; ring, by simp [h5, g5]; ring, ?_⟩
    convert dvd_add hd gd using 1; ring
  neg_mem' := by
    rintro x ⟨a0, b0, a1, b1, a2, b2, h0, h1, h2, h3, h4, h5, hd⟩
    refine ⟨-a0, -b0, -a1, -b1, -a2, -b2,
      by simp [h0]; ring, by simp [h1], by simp [h2]; ring,
      by simp [h3], by simp [h4]; ring, by simp [h5], ?_⟩
    convert dvd_neg.mpr hd using 1; ring

/-- The standard even unimodular lattice `E₈ = {x ∈ ℤ⁸ ∪ (ℤ + 1/2)⁸ : ∑ xᵢ ∈ 2ℤ}`. -/
@[expose] def E8Lattice : AddSubgroup (EuclideanSpace ℝ (Fin 8)) where
  carrier := {x | ((∀ i, ∃ k : ℤ, x i = k) ∨ (∀ i, ∃ k : ℤ, x i = (k : ℝ) + 1 / 2)) ∧
    ∃ m : ℤ, ∑ i, x i = 2 * m}
  zero_mem' := ⟨Or.inl (fun i => ⟨0, by simp⟩), ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx, mx, hmx⟩ ⟨hy, my, hmy⟩
    refine ⟨?_, ⟨mx + my, by simp only [PiLp.add_apply, Finset.sum_add_distrib, hmx, hmy, Int.cast_add]; ring⟩⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · refine Or.inl fun i => ?_; obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i; exact ⟨a + b, by simp [ha, hb]⟩
    · refine Or.inr fun i => ?_; obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i; exact ⟨a + b, by simp [ha, hb]; ring⟩
    · refine Or.inr fun i => ?_; obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i; exact ⟨a + b, by simp [ha, hb]; ring⟩
    · refine Or.inl fun i => ?_; obtain ⟨a, ha⟩ := hx i; obtain ⟨b, hb⟩ := hy i; exact ⟨a + b + 1, by simp [ha, hb]; ring⟩
  neg_mem' := by
    rintro x ⟨hx, mx, hmx⟩
    refine ⟨?_, ⟨-mx, by simp only [PiLp.neg_apply, Finset.sum_neg_distrib, hmx, Int.cast_neg]; ring⟩⟩
    rcases hx with hx | hx
    · refine Or.inl fun i => ?_; obtain ⟨a, ha⟩ := hx i; exact ⟨-a, by simp [ha]⟩
    · refine Or.inr fun i => ?_; obtain ⟨a, ha⟩ := hx i; exact ⟨-a - 1, by simp [ha]; ring⟩

/-- Projection of `x ∈ ℝ^(∑ nsᵢ)` onto the `i`-th orthogonal block `ℝ^(ns i)`. -/
@[expose] def blockProj {s : ℕ} (ns : Fin s → ℕ) (i : Fin s)
    (x : EuclideanSpace ℝ (Fin (∑ j, ns j))) : EuclideanSpace ℝ (Fin (ns i)) :=
  WithLp.toLp 2 (fun k => x (finSigmaFinEquiv ⟨i, k⟩))

/-- Orthogonal direct sum `⨁ᵢ tᵢ Λᵢ` of rescaled lattices in `ℝ^(∑ nsᵢ)`. -/
@[expose] def scaledOrthDirectSum {s : ℕ} (ns : Fin s → ℕ)
    (Λs : (i : Fin s) → AddSubgroup (EuclideanSpace ℝ (Fin (ns i))))
    (t : Fin s → ℝ) : AddSubgroup (EuclideanSpace ℝ (Fin (∑ j, ns j))) where
  carrier := {x | ∀ i, ∃ v ∈ Λs i, blockProj ns i x = t i • v}
  zero_mem' := fun i => ⟨0, (Λs i).zero_mem, by ext k; simp [blockProj]⟩
  add_mem' := by
    intro x y hx hy i; rcases hx i with ⟨u, hu, hxu⟩; rcases hy i with ⟨v, hv, hyv⟩
    refine ⟨u + v, (Λs i).add_mem hu hv, ?_⟩
    ext k; have h1 := congr_arg (fun z => z k) hxu; have h2 := congr_arg (fun z => z k) hyv
    simp only [blockProj, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢; linarith
  neg_mem' := by
    intro x hx i; rcases hx i with ⟨u, hu, hxu⟩
    refine ⟨-u, (Λs i).neg_mem hu, ?_⟩
    ext k; have h1 := congr_arg (fun z => z k) hxu
    simp only [blockProj, PiLp.toLp_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢; linarith

end UpperBoundsChromaticNumbers
