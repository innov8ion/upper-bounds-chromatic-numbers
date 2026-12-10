module

public import UpperBoundsChromaticNumbers.Defs
public import UpperBoundsChromaticNumbers.Lemmas.LatticeBasic
public import Mathlib

public section

/-!
# Soundness of Rational 1-Skeleton & Supporting-Vector Certificates

Proves the general soundness theorems used by `Cert/Dim4Cert.lean` and `Cert/Dim5Cert.lean`:
1. Explicit Cholesky Gram-matrix embedding of `(ℤⁿ, G / S)` into `EuclideanSpace ℝ (Fin n)`.
2. 1-skeleton normal-cone closure via Hahn–Banach separation (`voronoiCell` radius bound).
3. Integer Cholesky Fincke–Pohst window completeness + Cauchy–Schwarz supporting-vector
   lower bound on `sublatticeDist`.
4. Sublattice index `|det B|` and assembly into lattice-pair width & interval chromatic bounds.
-/

namespace UpperBoundsChromaticNumbers

/-! ### Kernel-Friendly Certificate Checkers (Tree + Integer Arithmetic) -/

inductive CertTree (α : Type) where
  | empty : CertTree α
  | leaf : α → CertTree α
  | node : Nat → CertTree α → CertTree α → CertTree α

def CertTree.get? {α : Type} : CertTree α → Nat → Option α
  | .empty, _ => none
  | .leaf x, k => if Nat.beq k 0 then some x else none
  | .node m l r, k => if Nat.blt k m then l.get? k else r.get? (k - m)

def intEq (a b : Int) : Bool :=
  match a, b with
  | .ofNat x, .ofNat y => Nat.beq x y
  | .negSucc x, .negSucc y => Nat.beq x y
  | _, _ => false

def intLe (a b : Int) : Bool :=
  match a, b with
  | .ofNat x, .ofNat y => Nat.ble x y
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc x, .negSucc y => Nat.ble y x

def intLt (a b : Int) : Bool :=
  match a, b with
  | .ofNat x, .ofNat y => Nat.blt x y
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc x, .negSucc y => Nat.blt y x

/-- Abstract 1-skeleton normal-cone closure theorem: if `V` is a finite nonempty set of points
in `ℝⁿ` with `‖v‖ ≤ R` for all `v ∈ V`, and every `v ∈ V` has `n` active half-spaces
`⟨aⱼ, x⟩ ≤ bⱼ` (`⟨aⱼ, v⟩ = bⱼ`) and `n` neighbor points `w₀, …, w_{n-1} ∈ V` satisfying
`⟨aⱼ, wₖ⟩ = bⱼ` for `j ≠ k` and `⟨aⱼ, wⱼ⟩ < bⱼ`, then every `x ∈ P` satisfies `‖x‖ ≤ R`. -/
theorem polytope_norm_le_of_one_skeleton_closure {n : ℕ}
    {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {N : ℕ} (hN : 0 < N) (V : Fin N → EuclideanSpace ℝ (Fin n))
    (act : Fin N → Fin n → Fin m) (nbr : Fin N → Fin n → Fin N)
    {R : ℝ} (hR : 0 ≤ R)
    (hNorm : ∀ k : Fin N, ‖V k‖ ≤ R)
    (hAct : ∀ k : Fin N, ∀ j : Fin n, inner ℝ (a (act k j)) (V k) = b (act k j))
    (hNbrEq : ∀ k : Fin N, ∀ j t : Fin n, j ≠ t →
      inner ℝ (a (act k j)) (V (nbr k t)) = b (act k j))
    (hNbrLt : ∀ k : Fin N, ∀ j : Fin n,
      inner ℝ (a (act k j)) (V (nbr k j)) < b (act k j))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i : Fin m, inner ℝ (a i) x ≤ b i) :
    ‖x‖ ≤ R := by sorry

/-- Supporting-vector Cauchy–Schwarz lower bound on `cellDist Λ v`:
if `u = ∑ cⱼ bⱼ` (`cⱼ ≥ 0`, `bⱼ ∈ Λ`), `h = ∑ cⱼ ‖bⱼ‖²`, and `Δ = ⟨v, u⟩ - h > 0`,
then `cellDist Λ v ^ 2 * ‖u‖ ^ 2 ≥ Δ ^ 2`. -/
theorem cellDist_sq_mul_ge_of_supporting_vec {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n))
    {r : ℕ} (b : Fin r → EuclideanSpace ℝ (Fin n)) (hb : ∀ j, b j ∈ Λ)
    (c : Fin r → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hΔ : 0 ≤ inner ℝ v (∑ j, c j • b j) - ∑ j, c j * ‖b j‖ ^ 2) :
    (inner ℝ v (∑ j, c j • b j) - ∑ j, c j * ‖b j‖ ^ 2) ^ 2 ≤
      cellDist Λ v ^ 2 * ‖∑ j, c j • b j‖ ^ 2 := by sorry

/-- Explicit Cholesky Gram-matrix embedding: given symmetric integer Gram matrix `G`,
integer Cholesky factorization `Q_chol * G = Uᵀ diag(d) U` with `Q_chol > 0`, `d k > 0`,
`U` upper triangular with `U k k > 0`, and scale `S > 0`, there exists a linear equivalence
`Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)` with `inner ℝ (Φ x) (Φ y) = (xᵀ G y) / S`. -/
theorem exists_cholesky_embedding {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℤ)
    (Q_chol : ℤ) (hQ : 0 < Q_chol)
    (d : Fin n → ℤ) (hd : ∀ k, 0 < d k)
    (U : Matrix (Fin n) (Fin n) ℤ)
    (hU_tri : ∀ i j : Fin n, j < i → U i j = 0)
    (hU_diag : ∀ k : Fin n, 0 < U k k)
    (hChol : ∀ i j : Fin n, Q_chol * G i j = ∑ k : Fin n, d k * U k i * U k j)
    (S : ℝ) (hS : 0 < S) :
    ∃ Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x y : Fin n → ℝ,
        inner ℝ (Φ x) (Φ y) = (∑ i, ∑ j, x i * (G i j : ℝ) * y j) / S := by sorry

/-- Index of `Φ(B ℤⁿ)` inside `Φ(ℤⁿ)` equals `|det B|` when `det B ≠ 0`. -/
theorem relIndex_intMatrix_eq_natAbs_det {n : ℕ}
    (Φ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℤ) (hdet : B.det ≠ 0) :
    let Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
      AddSubgroup.map Φ.toAddMonoidHom (Submodule.span ℤ (Set.range (Pi.single · (1 : ℝ)))).toAddSubgroup
    let Γ : AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
      AddSubgroup.map Φ.toAddMonoidHom
        (Submodule.span ℤ (Set.range (fun i : Fin n => fun j : Fin n => (B i j : ℝ)))).toAddSubgroup
    IsFullLattice n Λ ∧ IsFullLattice n Γ ∧ Γ ≤ Λ ∧ Γ.relIndex Λ = B.det.natAbs := by sorry

end UpperBoundsChromaticNumbers
