module

public import UpperBoundsChromaticNumbers.Defs
public import UpperBoundsChromaticNumbers.Lemmas.LatticeBasic
public import UpperBoundsChromaticNumbers.Lemmas.Eisenstein
public import UpperBoundsChromaticNumbers.Lemmas.ConcreteLattices
public import Mathlib

public section

/-!
# Orthogonal Product Rule and Analytic Bounds in `ℝ¹⁰` and `ℝ⁹`

Proves Proposition 4.6 (`prop_product_rule`), the `ℝ¹⁰` case of Theorem 4.7
(`thm_dim10_45619`), and the `ℝ⁹` case of Corollary 4.8 (`cor_dim9_9604`). The `ℝ²⁶` and
`ℝ²⁵` cases of these two, which rest on the Leech lattice, are not formalized.
-/

namespace UpperBoundsChromaticNumbers

/-! ### Block Decomposition & Orthogonal Direct Sum Helpers -/

private def blockAssemble {s : ℕ} (ns : Fin s → ℕ)
    (xs : (i : Fin s) → EuclideanSpace ℝ (Fin (ns i))) :
    EuclideanSpace ℝ (Fin (∑ j, ns j)) :=
  WithLp.toLp 2 (fun idx => xs (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2)

private lemma blockProj_blockAssemble {s : ℕ} (ns : Fin s → ℕ) (i : Fin s)
    (xs : (j : Fin s) → EuclideanSpace ℝ (Fin (ns j))) :
    blockProj ns i (blockAssemble ns xs) = xs i := by
  ext k
  simp only [blockProj, blockAssemble, PiLp.toLp_apply]
  generalize hp : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, k⟩) = p
  rw [finSigmaFinEquiv.symm_apply_apply] at hp
  subst hp
  rfl

private lemma blockAssemble_blockProj {s : ℕ} (ns : Fin s → ℕ)
    (x : EuclideanSpace ℝ (Fin (∑ j, ns j))) :
    blockAssemble ns (fun i => blockProj ns i x) = x := by
  ext idx
  simp [blockProj, blockAssemble]

private lemma blockProj_ext {s : ℕ} (ns : Fin s → ℕ)
    {x y : EuclideanSpace ℝ (Fin (∑ j, ns j))}
    (h : ∀ i, blockProj ns i x = blockProj ns i y) : x = y := by
  rw [← blockAssemble_blockProj ns x, ← blockAssemble_blockProj ns y]
  congr 1
  funext i
  exact h i

private lemma blockProj_zero {s : ℕ} (ns : Fin s → ℕ) (i : Fin s) :
    blockProj ns i 0 = 0 := by
  ext k; simp [blockProj]

private lemma blockProj_add {s : ℕ} (ns : Fin s → ℕ) (i : Fin s)
    (x y : EuclideanSpace ℝ (Fin (∑ j, ns j))) :
    blockProj ns i (x + y) = blockProj ns i x + blockProj ns i y := by
  ext k; simp [blockProj]

private lemma blockProj_sub {s : ℕ} (ns : Fin s → ℕ) (i : Fin s)
    (x y : EuclideanSpace ℝ (Fin (∑ j, ns j))) :
    blockProj ns i (x - y) = blockProj ns i x - blockProj ns i y := by
  ext k; simp [blockProj]

private lemma blockProj_neg {s : ℕ} (ns : Fin s → ℕ) (i : Fin s)
    (x : EuclideanSpace ℝ (Fin (∑ j, ns j))) :
    blockProj ns i (-x) = -blockProj ns i x := by
  ext k; simp [blockProj]

private lemma blockProj_smul {s : ℕ} (ns : Fin s → ℕ) (i : Fin s) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (∑ j, ns j))) :
    blockProj ns i (c • x) = c • blockProj ns i x := by
  ext k; simp [blockProj]

private def blockProjLM {s : ℕ} (ns : Fin s → ℕ) (i : Fin s) :
    EuclideanSpace ℝ (Fin (∑ j, ns j)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (ns i)) where
  toFun := blockProj ns i
  map_add' := blockProj_add ns i
  map_smul' := blockProj_smul ns i

private def blockSingle {s : ℕ} (ns : Fin s → ℕ) (i : Fin s)
    (v : EuclideanSpace ℝ (Fin (ns i))) : EuclideanSpace ℝ (Fin (∑ j, ns j)) :=
  blockAssemble ns (fun j => if h : j = i then h ▸ v else 0)

private lemma blockProj_blockSingle_self {s : ℕ} (ns : Fin s → ℕ) (i : Fin s)
    (v : EuclideanSpace ℝ (Fin (ns i))) :
    blockProj ns i (blockSingle ns i v) = v := by
  rw [blockSingle, blockProj_blockAssemble]
  simp

private lemma blockProj_blockSingle_ne {s : ℕ} (ns : Fin s → ℕ) {i j : Fin s} (h : j ≠ i)
    (v : EuclideanSpace ℝ (Fin (ns i))) :
    blockProj ns j (blockSingle ns i v) = 0 := by
  rw [blockSingle, blockProj_blockAssemble]
  simp [h]

private lemma norm_sq_eq_sum_blockProj {s : ℕ} (ns : Fin s → ℕ)
    (x : EuclideanSpace ℝ (Fin (∑ j, ns j))) :
    ‖x‖ ^ 2 = ∑ i : Fin s, ‖blockProj ns i x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

private lemma dist_sq_eq_sum_blockProj {s : ℕ} (ns : Fin s → ℕ)
    (x y : EuclideanSpace ℝ (Fin (∑ j, ns j))) :
    dist x y ^ 2 = ∑ i : Fin s, dist (blockProj ns i x) (blockProj ns i y) ^ 2 := by
  simp only [dist_eq_norm, ← blockProj_sub]
  exact norm_sq_eq_sum_blockProj ns (x - y)

private lemma span_eq_of_mem_of_exists_coords {n : ℕ}
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hmem : ∀ j, b j ∈ Λ)
    (hcoords : ∀ x ∈ Λ, ∃ c : Fin n → ℤ, x = ∑ j, (c j : ℝ) • b j) :
    (Λ : Set (EuclideanSpace ℝ (Fin n))) =
      (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n))) := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := hcoords x hx
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Int.cast_smul_eq_zsmul ℝ (c j) (b j)]
    exact Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)
  · intro hx
    change x ∈ Submodule.span ℤ (Set.range b) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨j, rfl⟩
      exact hmem j
    | zero => exact Λ.zero_mem
    | add _ _ _ _ ha hb => exact Λ.add_mem ha hb
    | smul a _ _ hx' =>
      change a • _ ∈ Λ
      exact Λ.zsmul_mem hx' a

private lemma scaledOrthDirectSum_isFullLattice {s : ℕ} (ns : Fin s → ℕ)
    (Λs : (i : Fin s) → AddSubgroup (EuclideanSpace ℝ (Fin (ns i))))
    (t : Fin s → ℝ) (hΛ : ∀ i, IsFullLattice (ns i) (Λs i)) (ht : ∀ i, 0 < t i) :
    IsFullLattice (∑ j, ns j) (scaledOrthDirectSum ns Λs t) := by
  choose b hb using hΛ
  let T : EuclideanSpace ℝ (Fin (∑ j, ns j)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (∑ j, ns j)) :=
    { toFun := fun x =>
        blockAssemble ns (fun i => t i • (b i).equivFun.symm (fun k => blockProj ns i x k))
      invFun := fun y =>
        blockAssemble ns (fun i =>
          WithLp.toLp 2 (fun k => (t i)⁻¹ * (b i).equivFun (blockProj ns i y) k))
      map_add' := fun x y => by
        apply blockProj_ext ns; intro i
        rw [blockProj_add, blockProj_blockAssemble, blockProj_blockAssemble,
          blockProj_blockAssemble, ← smul_add, ← map_add]
        have harg : (fun k => (blockProj ns i (x + y)).ofLp k) =
            (fun k => (blockProj ns i x).ofLp k) + (fun k => (blockProj ns i y).ofLp k) := by
          ext k; simp [blockProj]
        rw [harg]
      map_smul' := fun c x => by
        apply blockProj_ext ns; intro i
        rw [RingHom.id_apply, blockProj_smul, blockProj_blockAssemble, blockProj_blockAssemble,
          smul_comm c (t i)]
        congr 1
        have harg : (fun k => (blockProj ns i (c • x)).ofLp k) =
            c • (fun k => (blockProj ns i x).ofLp k) := by
          ext k; simp [blockProj]
        rw [harg, map_smul]
      left_inv := fun x => by
        apply blockProj_ext ns; intro i
        rw [blockProj_blockAssemble, blockProj_blockAssemble, map_smul,
          LinearEquiv.apply_symm_apply]
        ext k
        simp [(ht i).ne']
      right_inv := fun y => by
        apply blockProj_ext ns; intro i
        rw [blockProj_blockAssemble, blockProj_blockAssemble]
        have hfun : (fun k => (WithLp.toLp 2
            (fun k => (t i)⁻¹ * (b i).equivFun (blockProj ns i y) k)) k) =
            (t i)⁻¹ • (b i).equivFun (blockProj ns i y) := by
          ext k; simp
        rw [hfun, map_smul, LinearEquiv.symm_apply_apply, smul_smul, mul_inv_cancel₀ (ht i).ne',
          one_smul] }
  let B : Module.Basis (Fin (∑ j, ns j)) ℝ (EuclideanSpace ℝ (Fin (∑ j, ns j))) :=
    (EuclideanSpace.basisFun (Fin (∑ j, ns j)) ℝ).toBasis.map T
  have hB_apply : ∀ idx : Fin (∑ j, ns j),
      B idx = blockSingle ns (finSigmaFinEquiv.symm idx).1
        (t (finSigmaFinEquiv.symm idx).1 •
          b (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2) := by
    intro idx
    set p := finSigmaFinEquiv.symm idx
    apply blockProj_ext ns; intro i
    simp only [B, Module.Basis.map_apply, T, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [blockProj_blockAssemble]
    by_cases hi : i = p.1
    · subst hi
      rw [blockProj_blockSingle_self]
      congr 1
      have harg : (fun k => blockProj ns p.1
          ((EuclideanSpace.basisFun (Fin (∑ j, ns j)) ℝ).toBasis idx) k) =
          Pi.single p.2 (1 : ℝ) := by
        ext k
        simp only [blockProj, PiLp.toLp_apply, OrthonormalBasis.coe_toBasis,
          EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply]
        have hiff : finSigmaFinEquiv ⟨p.1, k⟩ = idx ↔ k = p.2 := by
          rw [← finSigmaFinEquiv.apply_symm_apply idx]
          change finSigmaFinEquiv ⟨p.1, k⟩ = finSigmaFinEquiv p ↔ k = p.2
          rw [finSigmaFinEquiv.injective.eq_iff]
          constructor
          · intro h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
          · intro h; rw [h]
        by_cases hk : k = p.2
        · simp [hk, p]
        · have hne : finSigmaFinEquiv ⟨p.1, k⟩ ≠ idx := mt hiff.mp hk
          simp [hk, hne]
      rw [harg]
      exact (b p.1).equivFun.injective (by simp)
    · rw [blockProj_blockSingle_ne ns hi]
      have harg : (fun k => blockProj ns i
          ((EuclideanSpace.basisFun (Fin (∑ j, ns j)) ℝ).toBasis idx) k) = 0 := by
        ext k
        simp only [blockProj, PiLp.toLp_apply, OrthonormalBasis.coe_toBasis,
          EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.zero_apply]
        have hne : finSigmaFinEquiv ⟨i, k⟩ ≠ idx := by
          intro heq
          have := congrArg finSigmaFinEquiv.symm heq
          rw [finSigmaFinEquiv.symm_apply_apply] at this
          exact hi (congrArg Sigma.fst this)
        simp [hne]
      rw [harg, map_zero, smul_zero]
  refine ⟨B, span_eq_of_mem_of_exists_coords (scaledOrthDirectSum ns Λs t) B ?_ ?_⟩
  · intro idx i
    rw [hB_apply idx]
    by_cases hi : i = (finSigmaFinEquiv.symm idx).1
    · subst hi
      rw [blockProj_blockSingle_self]
      refine ⟨b _ _, ?_, rfl⟩
      rw [← SetLike.mem_coe, hb]
      exact Submodule.subset_span ⟨_, rfl⟩
    · rw [blockProj_blockSingle_ne ns hi]
      exact ⟨0, (Λs i).zero_mem, by simp⟩
  · intro x hx
    choose v hv hxv using hx
    have hv_coords : ∀ i, ∃ c : Fin (ns i) → ℤ, v i = ∑ k, (c k : ℝ) • b i k := by
      intro i
      have hv_span : v i ∈ Submodule.span ℤ (Set.range (b i)) := by
        have hvi : v i ∈ Λs i := hv i
        rw [← SetLike.mem_coe, hb i] at hvi
        exact hvi
      rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
      rcases hv_span with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← hc]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Int.cast_smul_eq_zsmul ℝ (c k) (b i k)]
    choose c hc using hv_coords
    refine ⟨fun idx => c (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2, ?_⟩
    apply blockProj_ext ns; intro i
    change blockProj ns i x = blockProjLM ns i _
    rw [map_sum, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · rw [hxv i, hc i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change t i • (c i k : ℝ) • b i k =
        blockProj ns i ((c (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, k⟩)).1
          (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, k⟩)).2 : ℝ) •
          B (finSigmaFinEquiv ⟨i, k⟩))
      rw [blockProj_smul, hB_apply, finSigmaFinEquiv.symm_apply_apply,
        blockProj_blockSingle_self, smul_comm]
    · intro j _ hji
      refine Finset.sum_eq_zero fun k _ => ?_
      change blockProj ns i (_ • B (finSigmaFinEquiv ⟨j, k⟩)) = 0
      rw [blockProj_smul, hB_apply, finSigmaFinEquiv.symm_apply_apply,
        blockProj_blockSingle_ne ns (Ne.symm hji), smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma scaledOrthDirectSum_le {s : ℕ} (ns : Fin s → ℕ)
    (Λs Γs : (i : Fin s) → AddSubgroup (EuclideanSpace ℝ (Fin (ns i))))
    (t : Fin s → ℝ) (hle : ∀ i, Γs i ≤ Λs i) :
    scaledOrthDirectSum ns Γs t ≤ scaledOrthDirectSum ns Λs t := by
  intro x hx i
  rcases hx i with ⟨v, hv, hxv⟩
  exact ⟨v, hle i hv, hxv⟩

private lemma scaledOrthDirectSum_relIndex {s : ℕ} (ns : Fin s → ℕ)
    (Λs Γs : (i : Fin s) → AddSubgroup (EuclideanSpace ℝ (Fin (ns i))))
    (t : Fin s → ℝ)
    (hΛ : ∀ i, IsFullLattice (ns i) (Λs i)) (hΓ : ∀ i, IsFullLattice (ns i) (Γs i))
    (hle : ∀ i, Γs i ≤ Λs i) (ht : ∀ i, 0 < t i) :
    (scaledOrthDirectSum ns Γs t).relIndex (scaledOrthDirectSum ns Λs t) =
      ∏ i, (Γs i).relIndex (Λs i) := by
  let Λ := scaledOrthDirectSum ns Λs t
  let Γ := scaledOrthDirectSum ns Γs t
  have hmem_inv : ∀ (x : Λ) (i : Fin s), (t i)⁻¹ • blockProj ns i x.1 ∈ Λs i := by
    intro x i
    rcases x.2 i with ⟨v, hv, hxv⟩
    rw [hxv, smul_smul, inv_mul_cancel₀ (ht i).ne', one_smul]
    exact hv
  let φ : Λ →+ ((i : Fin s) → (Λs i ⧸ (Γs i).addSubgroupOf (Λs i))) :=
    { toFun := fun x i => QuotientAddGroup.mk ⟨(t i)⁻¹ • blockProj ns i x.1, hmem_inv x i⟩
      map_zero' := by
        ext i
        change QuotientAddGroup.mk (s := (Γs i).addSubgroupOf (Λs i)) _ =
          QuotientAddGroup.mk 0
        congr 1; ext1
        simp [blockProj_zero]
      map_add' := fun x y => by
        ext i
        change QuotientAddGroup.mk (s := (Γs i).addSubgroupOf (Λs i)) _ =
          QuotientAddGroup.mk _ + QuotientAddGroup.mk _
        rw [← QuotientAddGroup.mk_add]
        congr 1; ext1
        simp [blockProj_add, smul_add] }
  have hφ_surj : Function.Surjective φ := by
    intro q
    choose v hv using fun i => QuotientAddGroup.mk_surjective (q i)
    let x : EuclideanSpace ℝ (Fin (∑ j, ns j)) := blockAssemble ns (fun i => t i • (v i).1)
    have hxΛ : x ∈ Λ := fun i => ⟨(v i).1, (v i).2, blockProj_blockAssemble ns i _⟩
    refine ⟨⟨x, hxΛ⟩, ?_⟩
    ext i
    change QuotientAddGroup.mk (s := (Γs i).addSubgroupOf (Λs i)) _ = q i
    rw [← hv i]
    congr 1; ext1
    simp [x, blockProj_blockAssemble, smul_smul, inv_mul_cancel₀ (ht i).ne']
  have hφ_ker : φ.ker = Γ.addSubgroupOf Λ := by
    ext ⟨x, hxΛ⟩
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    constructor
    · intro h i
      have hi : QuotientAddGroup.mk (s := (Γs i).addSubgroupOf (Λs i))
          ⟨(t i)⁻¹ • blockProj ns i x, hmem_inv ⟨x, hxΛ⟩ i⟩ = 0 := congrFun h i
      rw [QuotientAddGroup.eq_zero_iff] at hi
      have hmemΓ : (t i)⁻¹ • blockProj ns i x ∈ Γs i := by
        simpa [AddSubgroup.mem_addSubgroupOf] using hi
      exact ⟨(t i)⁻¹ • blockProj ns i x, hmemΓ, by
        rw [smul_smul, mul_inv_cancel₀ (ht i).ne', one_smul]⟩
    · intro h
      ext i
      rcases h i with ⟨w, hw, hxw⟩
      change QuotientAddGroup.mk (s := (Γs i).addSubgroupOf (Λs i)) _ = 0
      rw [QuotientAddGroup.eq_zero_iff]
      have heq : (t i)⁻¹ • blockProj ns i x = w := by
        rw [hxw, smul_smul, inv_mul_cancel₀ (ht i).ne', one_smul]
      simpa [AddSubgroup.mem_addSubgroupOf, heq] using hw
  let e : (Λ ⧸ Γ.addSubgroupOf Λ) ≃+ ((i : Fin s) → (Λs i ⧸ (Γs i).addSubgroupOf (Λs i))) :=
    (QuotientAddGroup.quotientAddEquivOfEq hφ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)
  have hfin : ∀ i, Finite (Λs i ⧸ (Γs i).addSubgroupOf (Λs i)) := fun i =>
    Nat.finite_of_card_ne_zero (isFullLattice_relIndex_pos (hΛ i) (hΓ i) (hle i)).ne'
  calc Γ.relIndex Λ
      = Nat.card (Λ ⧸ Γ.addSubgroupOf Λ) := rfl
    _ = Nat.card ((i : Fin s) → (Λs i ⧸ (Γs i).addSubgroupOf (Λs i))) :=
        Nat.card_congr e.toEquiv
    _ = ∏ i, Nat.card (Λs i ⧸ (Γs i).addSubgroupOf (Λs i)) := Nat.card_pi
    _ = ∏ i, (Γs i).relIndex (Λs i) := rfl

private lemma mem_voronoiCell_scaledOrthDirectSum {s : ℕ} (ns : Fin s → ℕ)
    (Λs : (i : Fin s) → AddSubgroup (EuclideanSpace ℝ (Fin (ns i))))
    (t : Fin s → ℝ) (ht : ∀ i, 0 < t i)
    (x : EuclideanSpace ℝ (Fin (∑ j, ns j))) :
    x ∈ voronoiCell (scaledOrthDirectSum ns Λs t) ↔
      ∀ i, (t i)⁻¹ • blockProj ns i x ∈ voronoiCell (Λs i) := by
  constructor
  · intro hx i b hb
    let B := blockSingle ns i (t i • b)
    have hB : B ∈ scaledOrthDirectSum ns Λs t := by
      intro j
      by_cases hj : j = i
      · subst hj; exact ⟨b, hb, blockProj_blockSingle_self ns j _⟩
      · exact ⟨0, (Λs j).zero_mem, by rw [blockProj_blockSingle_ne ns hj, smul_zero]⟩
    have hle : ‖x‖ ^ 2 ≤ ‖x - B‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) (hx B hB) 2
    rw [norm_sq_eq_sum_blockProj ns x, norm_sq_eq_sum_blockProj ns (x - B)] at hle
    have hsum_eq : ∑ j : Fin s, ‖blockProj ns j (x - B)‖ ^ 2 =
        ‖blockProj ns i x - t i • b‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase i, ‖blockProj ns j x‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · rw [blockProj_sub, blockProj_blockSingle_self]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [blockProj_sub, blockProj_blockSingle_ne ns hji, sub_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hsum_eq] at hle
    have hsq_i : ‖blockProj ns i x‖ ^ 2 ≤ ‖blockProj ns i x - t i • b‖ ^ 2 := by linarith
    have hnorm_i : ‖blockProj ns i x‖ ≤ ‖blockProj ns i x - t i • b‖ :=
      le_of_sq_le_sq hsq_i (norm_nonneg _)
    have hsub_eq : (t i)⁻¹ • blockProj ns i x - b = (t i)⁻¹ • (blockProj ns i x - t i • b) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (ht i).ne', one_smul]
    rw [hsub_eq, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht i).le)]
    exact mul_le_mul_of_nonneg_left hnorm_i (inv_nonneg.mpr (ht i).le)
  · intro hx B hB
    have hsq : ‖x‖ ^ 2 ≤ ‖x - B‖ ^ 2 := by
      rw [norm_sq_eq_sum_blockProj ns x, norm_sq_eq_sum_blockProj ns (x - B)]
      refine Finset.sum_le_sum fun i _ => ?_
      rcases hB i with ⟨b, hb, hBi⟩
      have hi := hx i b hb
      have hscale : ‖blockProj ns i x‖ ≤ ‖blockProj ns i (x - B)‖ := by
        have h1 : blockProj ns i x = t i • ((t i)⁻¹ • blockProj ns i x) := by
          rw [smul_smul, mul_inv_cancel₀ (ht i).ne', one_smul]
        have h2 : blockProj ns i (x - B) = t i • ((t i)⁻¹ • blockProj ns i x - b) := by
          rw [blockProj_sub, hBi, smul_sub, smul_smul, mul_inv_cancel₀ (ht i).ne', one_smul]
        rw [h1, h2, norm_smul (t i), norm_smul (t i), Real.norm_of_nonneg (ht i).le]
        exact mul_le_mul_of_nonneg_left hi (ht i).le
      exact pow_le_pow_left₀ (norm_nonneg _) hscale 2
    exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma exists_norm_eq_coveringRadius {n : ℕ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} (hΛ : IsFullLattice n Λ) :
    ∃ x ∈ voronoiCell Λ, ‖x‖ = coveringRadius Λ := by
  obtain ⟨x, hx, hmax⟩ := (voronoiCell_isCompact hΛ).exists_isMaxOn
    ⟨0, voronoiCell_zero_mem Λ⟩ continuous_norm.continuousOn
  refine ⟨x, hx, le_antisymm (norm_le_coveringRadius hΛ hx) ?_⟩
  exact coveringRadius_le_of_forall hΛ (norm_nonneg x) fun y hy => hmax hy

private lemma coveringRadius_scaledOrthDirectSum_sq {s : ℕ} (ns : Fin s → ℕ)
    (Λs : (i : Fin s) → AddSubgroup (EuclideanSpace ℝ (Fin (ns i))))
    (t : Fin s → ℝ) (hΛ : ∀ i, IsFullLattice (ns i) (Λs i)) (ht : ∀ i, 0 < t i) :
    coveringRadius (scaledOrthDirectSum ns Λs t) ^ 2 =
      ∑ i, (t i * coveringRadius (Λs i)) ^ 2 := by
  let Λ := scaledOrthDirectSum ns Λs t
  have hΛ_prod : IsFullLattice (∑ j, ns j) Λ := scaledOrthDirectSum_isFullLattice ns Λs t hΛ ht
  refine le_antisymm ?_ ?_
  · have hle : coveringRadius Λ ≤ Real.sqrt (∑ i, (t i * coveringRadius (Λs i)) ^ 2) := by
      refine coveringRadius_le_of_forall hΛ_prod (Real.sqrt_nonneg _) fun x hx => ?_
      rw [Real.le_sqrt (norm_nonneg x) (Finset.sum_nonneg fun i _ => sq_nonneg _),
        norm_sq_eq_sum_blockProj ns x]
      refine Finset.sum_le_sum fun i _ => ?_
      have hxi : (t i)⁻¹ • blockProj ns i x ∈ voronoiCell (Λs i) :=
        (mem_voronoiCell_scaledOrthDirectSum ns Λs t ht x).mp hx i
      have hnorm_i : ‖blockProj ns i x‖ ≤ t i * coveringRadius (Λs i) := by
        have h1 : blockProj ns i x = t i • ((t i)⁻¹ • blockProj ns i x) := by
          rw [smul_smul, mul_inv_cancel₀ (ht i).ne', one_smul]
        rw [h1, norm_smul, Real.norm_of_nonneg (ht i).le]
        exact mul_le_mul_of_nonneg_left (norm_le_coveringRadius (hΛ i) hxi) (ht i).le
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_i 2
    have hsq := pow_le_pow_left₀ (coveringRadius_nonneg hΛ_prod) hle 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hsq
  · choose x hx hxn using fun i => exists_norm_eq_coveringRadius (hΛ i)
    let X := blockAssemble ns (fun i => t i • x i)
    have hX : X ∈ voronoiCell Λ := by
      rw [mem_voronoiCell_scaledOrthDirectSum ns Λs t ht]
      intro i
      rw [blockProj_blockAssemble, smul_smul, inv_mul_cancel₀ (ht i).ne', one_smul]
      exact hx i
    have hX_sq : ‖X‖ ^ 2 = ∑ i, (t i * coveringRadius (Λs i)) ^ 2 := by
      rw [norm_sq_eq_sum_blockProj ns X]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [blockProj_blockAssemble, norm_smul, Real.norm_of_nonneg (ht i).le, hxn i]
    rw [← hX_sq]
    exact pow_le_pow_left₀ (norm_nonneg X) (norm_le_coveringRadius hΛ_prod hX) 2

private lemma diam_voronoiCell_scaledOrthDirectSum_sq {s : ℕ} (ns : Fin s → ℕ)
    (Λs : (i : Fin s) → AddSubgroup (EuclideanSpace ℝ (Fin (ns i))))
    (t : Fin s → ℝ) (hΛ : ∀ i, IsFullLattice (ns i) (Λs i)) (ht : ∀ i, 0 < t i) :
    Metric.diam (voronoiCell (scaledOrthDirectSum ns Λs t)) ^ 2 =
      ∑ i, (t i * Metric.diam (voronoiCell (Λs i))) ^ 2 := by
  have hΛ_prod := scaledOrthDirectSum_isFullLattice ns Λs t hΛ ht
  rw [diam_voronoiCell_eq_two_mul_coveringRadius hΛ_prod, mul_pow,
    coveringRadius_scaledOrthDirectSum_sq ns Λs t hΛ ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diam_voronoiCell_eq_two_mul_coveringRadius (hΛ i)]
  ring

private lemma cellDist_zero {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) :
    cellDist Λ 0 = 0 := by
  refine le_antisymm ?_ (cellDist_nonneg Λ 0)
  simpa using cellDist_le_dist Λ 0 (voronoiCell_zero_mem Λ) (voronoiCell_zero_mem Λ)

private lemma exists_dist_eq_infDist_voronoiCell {n : ℕ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} (hΛ : IsFullLattice n Λ)
    (m : EuclideanSpace ℝ (Fin n)) :
    ∃ z ∈ voronoiCell Λ, dist m z = Metric.infDist m (voronoiCell Λ) := by
  obtain ⟨z, hz, hmin⟩ := (voronoiCell_isCompact hΛ).exists_isMinOn
    ⟨0, voronoiCell_zero_mem Λ⟩ (continuous_const.dist continuous_id).continuousOn
  refine ⟨z, hz, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hz)⟩
  exact (Metric.le_infDist ⟨0, voronoiCell_zero_mem Λ⟩).mpr fun y hy => hmin hy

private lemma cellDist_scaledOrthDirectSum_sq {s : ℕ} (ns : Fin s → ℕ)
    (Λs : (i : Fin s) → AddSubgroup (EuclideanSpace ℝ (Fin (ns i))))
    (t : Fin s → ℝ) (hΛ : ∀ i, IsFullLattice (ns i) (Λs i)) (ht : ∀ i, 0 < t i)
    (v : EuclideanSpace ℝ (Fin (∑ j, ns j))) :
    cellDist (scaledOrthDirectSum ns Λs t) v ^ 2 =
      ∑ i, (t i * cellDist (Λs i) ((t i)⁻¹ • blockProj ns i v)) ^ 2 := by
  let Λ := scaledOrthDirectSum ns Λs t
  let m : EuclideanSpace ℝ (Fin (∑ j, ns j)) := (1 / 2 : ℝ) • v
  let mi : (i : Fin s) → EuclideanSpace ℝ (Fin (ns i)) :=
    fun i => (1 / 2 : ℝ) • ((t i)⁻¹ • blockProj ns i v)
  have hmi : ∀ i, blockProj ns i m = t i • mi i := by
    intro i
    dsimp [m, mi]
    rw [blockProj_smul, smul_comm (t i) (1 / 2 : ℝ), smul_smul (t i) (t i)⁻¹,
      mul_inv_cancel₀ (ht i).ne', one_smul]
  have hinf_sq : Metric.infDist m (voronoiCell Λ) ^ 2 =
      ∑ i, (t i * Metric.infDist (mi i) (voronoiCell (Λs i))) ^ 2 := by
    refine le_antisymm ?_ ?_
    · choose z hz hzd using fun i => exists_dist_eq_infDist_voronoiCell (hΛ i) (mi i)
      let Z := blockAssemble ns (fun i => t i • z i)
      have hZ : Z ∈ voronoiCell Λ := by
        rw [mem_voronoiCell_scaledOrthDirectSum ns Λs t ht]
        intro i
        rw [blockProj_blockAssemble, smul_smul, inv_mul_cancel₀ (ht i).ne', one_smul]
        exact hz i
      have hle : Metric.infDist m (voronoiCell Λ) ^ 2 ≤ dist m Z ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hZ) 2
      rw [dist_sq_eq_sum_blockProj ns m Z] at hle
      refine hle.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [hmi i, blockProj_blockAssemble, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (ht i).le, ← dist_eq_norm, hzd i]
    · have hle : Real.sqrt (∑ i, (t i * Metric.infDist (mi i) (voronoiCell (Λs i))) ^ 2) ≤
          Metric.infDist m (voronoiCell Λ) := by
        refine (Metric.le_infDist ⟨0, voronoiCell_zero_mem Λ⟩).mpr fun Z hZ => ?_
        rw [Real.sqrt_le_left dist_nonneg, dist_sq_eq_sum_blockProj ns m Z]
        refine Finset.sum_le_sum fun i _ => ?_
        have hzi : (t i)⁻¹ • blockProj ns i Z ∈ voronoiCell (Λs i) :=
          (mem_voronoiCell_scaledOrthDirectSum ns Λs t ht Z).mp hZ i
        have hdist_i : dist (blockProj ns i m) (blockProj ns i Z) =
            t i * dist (mi i) ((t i)⁻¹ • blockProj ns i Z) := by
          have hZ_eq : blockProj ns i Z = t i • ((t i)⁻¹ • blockProj ns i Z) := by
            rw [smul_smul, mul_inv_cancel₀ (ht i).ne', one_smul]
          nth_rw 1 [hZ_eq]
          rw [hmi i, dist_eq_norm, ← smul_sub, norm_smul,
            Real.norm_of_nonneg (ht i).le, ← dist_eq_norm]
        rw [hdist_i]
        exact pow_le_pow_left₀ (mul_nonneg (ht i).le Metric.infDist_nonneg)
          (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hzi) (ht i).le) 2
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hsq
  rw [lem_midpoint_proof Λ v, mul_pow, hinf_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lem_midpoint_proof (Λs i) ((t i)⁻¹ • blockProj ns i v)]
  ring

private lemma sublatticeDist_scaledOrthDirectSum {s : ℕ} (hs : 0 < s) (ns : Fin s → ℕ)
    (hns : ∀ i, 0 < ns i)
    (Λs Γs : (i : Fin s) → AddSubgroup (EuclideanSpace ℝ (Fin (ns i))))
    (t : Fin s → ℝ)
    (hΛ : ∀ i, IsFullLattice (ns i) (Λs i)) (hΓ : ∀ i, IsFullLattice (ns i) (Γs i))
    (ht : ∀ i, 0 < t i) (hne : (Finset.univ : Finset (Fin s)).Nonempty) :
    sublatticeDist (scaledOrthDirectSum ns Λs t) (scaledOrthDirectSum ns Γs t) =
      Finset.univ.inf' hne (fun i => t i * sublatticeDist (Λs i) (Γs i)) := by
  let Λ := scaledOrthDirectSum ns Λs t
  let Γ := scaledOrthDirectSum ns Γs t
  have hsum_pos : 0 < ∑ j, ns j :=
    lt_of_lt_of_le (hns ⟨0, hs⟩)
      (Finset.single_le_sum (f := ns) (fun j _ => Nat.zero_le (ns j))
        (Finset.mem_univ (⟨0, hs⟩ : Fin s)))
  have hΓ_prod : IsFullLattice (∑ j, ns j) Γ := scaledOrthDirectSum_isFullLattice ns Γs t hΓ ht
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro i _
    suffices h : sublatticeDist Λ Γ / t i ≤ sublatticeDist (Λs i) (Γs i) by
      exact (div_le_iff₀' (ht i)).mp h
    refine le_sublatticeDist_of_forall (hns i) (hΓ i) fun w hwΓ hw0 => ?_
    let v := blockSingle ns i (t i • w)
    have hvΓ : v ∈ Γ := by
      intro j
      by_cases hj : j = i
      · subst hj; exact ⟨w, hwΓ, blockProj_blockSingle_self ns j _⟩
      · exact ⟨0, (Γs j).zero_mem, by rw [blockProj_blockSingle_ne ns hj, smul_zero]⟩
    have hv0 : v ≠ 0 := by
      intro h0
      have hproj : blockProj ns i v = 0 := by rw [h0, blockProj_zero]
      rw [blockProj_blockSingle_self] at hproj
      exact hw0 ((smul_eq_zero.mp hproj).resolve_left (ht i).ne')
    have hcd_sq : cellDist Λ v ^ 2 = (t i * cellDist (Λs i) w) ^ 2 := by
      rw [cellDist_scaledOrthDirectSum_sq ns Λs t hΛ ht v, Finset.sum_eq_single i]
      · rw [blockProj_blockSingle_self, smul_smul, inv_mul_cancel₀ (ht i).ne', one_smul]
      · intro j _ hji
        rw [blockProj_blockSingle_ne ns hji, smul_zero, cellDist_zero, mul_zero,
          zero_pow two_ne_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hcd : cellDist Λ v = t i * cellDist (Λs i) w := by
      have h1 := congrArg Real.sqrt hcd_sq
      rwa [Real.sqrt_sq (cellDist_nonneg Λ v),
        Real.sqrt_sq (mul_nonneg (ht i).le (cellDist_nonneg (Λs i) w))] at h1
    have hsub : sublatticeDist Λ Γ ≤ t i * cellDist (Λs i) w := by
      rw [← hcd]
      exact sublatticeDist_le_cellDist hvΓ hv0
    exact (div_le_iff₀' (ht i)).mpr hsub
  · refine le_sublatticeDist_of_forall hsum_pos hΓ_prod fun v hvΓ hv0 => ?_
    have hex : ∃ i : Fin s, blockProj ns i v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0
      apply blockProj_ext ns
      intro i
      rw [hall i, blockProj_zero]
    rcases hex with ⟨i, hi_ne⟩
    rcases hvΓ i with ⟨w, hwΓ, hvw⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [smul_zero] at hvw
      exact hi_ne hvw
    have hinv_eq : (t i)⁻¹ • blockProj ns i v = w := by
      rw [hvw, smul_smul, inv_mul_cancel₀ (ht i).ne', one_smul]
    have hcd_sq : (t i * cellDist (Λs i) w) ^ 2 ≤ cellDist Λ v ^ 2 := by
      rw [cellDist_scaledOrthDirectSum_sq ns Λs t hΛ ht v]
      calc (t i * cellDist (Λs i) w) ^ 2
          = (t i * cellDist (Λs i) ((t i)⁻¹ • blockProj ns i v)) ^ 2 := by rw [hinv_eq]
        _ ≤ ∑ j : Fin s, (t j * cellDist (Λs j) ((t j)⁻¹ • blockProj ns j v)) ^ 2 :=
            Finset.single_le_sum
              (f := fun j => (t j * cellDist (Λs j) ((t j)⁻¹ • blockProj ns j v)) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hcd_le : t i * cellDist (Λs i) w ≤ cellDist Λ v :=
      le_of_sq_le_sq hcd_sq (cellDist_nonneg Λ v)
    calc Finset.univ.inf' hne (fun j => t j * sublatticeDist (Λs j) (Γs j))
        ≤ t i * sublatticeDist (Λs i) (Γs i) := Finset.inf'_le _ (Finset.mem_univ i)
      _ ≤ t i * cellDist (Λs i) w :=
          mul_le_mul_of_nonneg_left (sublatticeDist_le_cellDist hwΓ hw0) (ht i).le
      _ ≤ cellDist Λ v := hcd_le

theorem prop_product_rule_proof {s : ℕ} (hs : 0 < s) (ns : Fin s → ℕ) (hns : ∀ i, 0 < ns i)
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
      ChromaticIntervalLe (∑ i, ns i) (∏ i, (Γs i).relIndex (Λs i)) ℓ) := by
  intro invSum dMax
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have hdiam_i_pos : ∀ i, 0 < Metric.diam (voronoiCell (Λs i)) := fun i =>
    diam_voronoiCell_pos (hns i) (hΛ i)
  have hsub_i_eq : ∀ i, sublatticeDist (Λs i) (Γs i) =
      coloringWidth (Λs i) (Γs i) * Metric.diam (voronoiCell (Λs i)) := fun i => by
    rw [coloringWidth, div_mul_cancel₀ _ (hdiam_i_pos i).ne']
  have hsub_i_pos : ∀ i, 0 < sublatticeDist (Λs i) (Γs i) := fun i => by
    rw [hsub_i_eq i]; exact mul_pos (hd i) (hdiam_i_pos i)
  have hinv_pos : 0 < invSum :=
    Finset.sum_pos (fun i _ => div_pos one_pos (sq_pos_of_pos (hd i))) hne
  have hdMax_pos : 0 < dMax := Real.sqrt_pos.mpr (div_pos one_pos hinv_pos)
  have hdMax_sq : dMax ^ 2 = 1 / invSum := Real.sq_sqrt (div_nonneg zero_le_one hinv_pos.le)
  have hsum_pos : 0 < ∑ j, ns j :=
    lt_of_lt_of_le (hns ⟨0, hs⟩)
      (Finset.single_le_sum (f := ns) (fun j _ => Nat.zero_le (ns j))
        (Finset.mem_univ (⟨0, hs⟩ : Fin s)))
  have hpart1 : ∀ t : Fin s → ℝ, (∀ i, 0 < t i) →
      coloringWidth (scaledOrthDirectSum ns Λs t) (scaledOrthDirectSum ns Γs t) ≤ dMax := by
    intro t ht
    let Λ := scaledOrthDirectSum ns Λs t
    let Γ := scaledOrthDirectSum ns Γs t
    have hΛ_prod := scaledOrthDirectSum_isFullLattice ns Λs t hΛ ht
    have hdiam_pos : 0 < Metric.diam (voronoiCell Λ) := diam_voronoiCell_pos hsum_pos hΛ_prod
    have hM_eq := sublatticeDist_scaledOrthDirectSum hs ns hns Λs Γs t hΛ hΓ ht hne
    have hM_pos : 0 < sublatticeDist Λ Γ := by
      rw [hM_eq, Finset.lt_inf'_iff]
      intro i _
      exact mul_pos (ht i) (hsub_i_pos i)
    have hterm : ∀ i, sublatticeDist Λ Γ ^ 2 / coloringWidth (Λs i) (Γs i) ^ 2 ≤
        (t i * Metric.diam (voronoiCell (Λs i))) ^ 2 := by
      intro i
      rw [div_le_iff₀ (sq_pos_of_pos (hd i))]
      have h1 : sublatticeDist Λ Γ ≤ t i * sublatticeDist (Λs i) (Γs i) := by
        rw [hM_eq]; exact Finset.inf'_le _ (Finset.mem_univ i)
      have h2 := pow_le_pow_left₀ hM_pos.le h1 2
      rw [hsub_i_eq i] at h2
      linarith
    have hsum_le : sublatticeDist Λ Γ ^ 2 * invSum ≤ Metric.diam (voronoiCell Λ) ^ 2 := by
      rw [diam_voronoiCell_scaledOrthDirectSum_sq ns Λs t hΛ ht, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hterm i
    have hw_sq : coloringWidth Λ Γ ^ 2 ≤ dMax ^ 2 := by
      rw [coloringWidth, div_pow, hdMax_sq, div_le_div_iff₀ (sq_pos_of_pos hdiam_pos) hinv_pos,
        one_mul]
      exact hsum_le
    exact le_of_sq_le_sq hw_sq hdMax_pos.le
  have hpart2 : ∀ t : Fin s → ℝ, (∀ i, 0 < t i) →
      (coloringWidth (scaledOrthDirectSum ns Λs t) (scaledOrthDirectSum ns Γs t) = dMax ↔
        ∃ c : ℝ, 0 < c ∧ ∀ i,
          (t i * Metric.diam (voronoiCell (Λs i))) ^ 2 = c / coloringWidth (Λs i) (Γs i) ^ 2) := by
    intro t ht
    let Λ := scaledOrthDirectSum ns Λs t
    let Γ := scaledOrthDirectSum ns Γs t
    have hΛ_prod := scaledOrthDirectSum_isFullLattice ns Λs t hΛ ht
    have hdiam_pos : 0 < Metric.diam (voronoiCell Λ) := diam_voronoiCell_pos hsum_pos hΛ_prod
    have hM_eq := sublatticeDist_scaledOrthDirectSum hs ns hns Λs Γs t hΛ hΓ ht hne
    have hM_pos : 0 < sublatticeDist Λ Γ := by
      rw [hM_eq, Finset.lt_inf'_iff]
      intro i _
      exact mul_pos (ht i) (hsub_i_pos i)
    constructor
    · intro heq
      have hsq : coloringWidth Λ Γ ^ 2 = dMax ^ 2 := congrArg (· ^ 2) heq
      rw [coloringWidth, div_pow, hdMax_sq, div_eq_div_iff (sq_pos_of_pos hdiam_pos).ne' hinv_pos.ne',
        one_mul] at hsq
      have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin s)),
          0 ≤ (t i * Metric.diam (voronoiCell (Λs i))) ^ 2 -
            sublatticeDist Λ Γ ^ 2 / coloringWidth (Λs i) (Γs i) ^ 2 := by
        intro i _
        rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos (hd i))]
        have h1 : sublatticeDist Λ Γ ≤ t i * sublatticeDist (Λs i) (Γs i) := by
          rw [hM_eq]; exact Finset.inf'_le _ (Finset.mem_univ i)
        have h2 := pow_le_pow_left₀ hM_pos.le h1 2
        rw [hsub_i_eq i] at h2
        linarith
      have hdiff_zero : ∑ i : Fin s,
          ((t i * Metric.diam (voronoiCell (Λs i))) ^ 2 -
            sublatticeDist Λ Γ ^ 2 / coloringWidth (Λs i) (Γs i) ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, ← diam_voronoiCell_scaledOrthDirectSum_sq ns Λs t hΛ ht]
        have hsum_div : ∑ i : Fin s,
            sublatticeDist Λ Γ ^ 2 / coloringWidth (Λs i) (Γs i) ^ 2 =
            sublatticeDist Λ Γ ^ 2 * invSum := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hsum_div, hsq, sub_self]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_zero
      refine ⟨sublatticeDist Λ Γ ^ 2, sq_pos_of_pos hM_pos, fun i => ?_⟩
      exact sub_eq_zero.mp (hall i (Finset.mem_univ i))
    · rintro ⟨c, hc_pos, hc⟩
      have hti_sub : ∀ i, t i * sublatticeDist (Λs i) (Γs i) = Real.sqrt c := by
        intro i
        have hsq : (t i * sublatticeDist (Λs i) (Γs i)) ^ 2 = c := by
          rw [hsub_i_eq i]
          calc (t i * (coloringWidth (Λs i) (Γs i) * Metric.diam (voronoiCell (Λs i)))) ^ 2
              = coloringWidth (Λs i) (Γs i) ^ 2 * (t i * Metric.diam (voronoiCell (Λs i))) ^ 2 := by
                ring
            _ = coloringWidth (Λs i) (Γs i) ^ 2 * (c / coloringWidth (Λs i) (Γs i) ^ 2) := by
                rw [hc i]
            _ = c := mul_div_cancel₀ c (sq_pos_of_pos (hd i)).ne'
        rw [← hsq, Real.sqrt_sq (mul_nonneg (ht i).le (hsub_i_pos i).le)]
      have hM_val : sublatticeDist Λ Γ = Real.sqrt c := by
        rw [hM_eq]
        have hfun : (fun i => t i * sublatticeDist (Λs i) (Γs i)) = fun _ => Real.sqrt c :=
          funext hti_sub
        rw [hfun, Finset.inf'_const]
      have hdiam_sq : Metric.diam (voronoiCell Λ) ^ 2 = c * invSum := by
        rw [diam_voronoiCell_scaledOrthDirectSum_sq ns Λs t hΛ ht, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc i]
        ring
      have hw_nn : 0 ≤ coloringWidth Λ Γ := div_nonneg hM_pos.le hdiam_pos.le
      rw [← sq_eq_sq₀ hw_nn hdMax_pos.le, coloringWidth, div_pow, hM_val, Real.sq_sqrt hc_pos.le,
        hdiam_sq, hdMax_sq, div_eq_div_iff (mul_pos hc_pos hinv_pos).ne' hinv_pos.ne']
      ring
  have hpart3 : ∃ t : Fin s → ℝ, (∀ i, 0 < t i) ∧
      coloringWidth (scaledOrthDirectSum ns Λs t) (scaledOrthDirectSum ns Γs t) = dMax := by
    let t : Fin s → ℝ := fun i => 1 / (coloringWidth (Λs i) (Γs i) * Metric.diam (voronoiCell (Λs i)))
    have ht : ∀ i, 0 < t i := fun i => div_pos one_pos (mul_pos (hd i) (hdiam_i_pos i))
    refine ⟨t, ht, (hpart2 t ht).mpr ⟨1, one_pos, fun i => ?_⟩⟩
    dsimp [t]
    have hdi : Metric.diam (voronoiCell (Λs i)) ≠ 0 := (hdiam_i_pos i).ne'
    have hwi : coloringWidth (Λs i) (Γs i) ≠ 0 := (hd i).ne'
    field_simp
  refine ⟨hpart1, hpart2, hpart3, fun hinv_lt ℓ h1ℓ hℓd => ?_⟩
  rcases hpart3 with ⟨t, ht, hwidth_eq⟩
  let Λ := scaledOrthDirectSum ns Λs t
  let Γ := scaledOrthDirectSum ns Γs t
  have hd_gt1 : 1 < coloringWidth Λ Γ := by
    rw [hwidth_eq]
    have h1_lt : 1 < 1 / invSum := (one_lt_div hinv_pos).mpr hinv_lt
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h1_lt
  have hcrit := prop_width_criterion_proof hsum_pos Λ Γ
    (scaledOrthDirectSum_isFullLattice ns Λs t hΛ ht)
    (scaledOrthDirectSum_isFullLattice ns Γs t hΓ ht)
    (scaledOrthDirectSum_le ns Λs Γs t hle) hd_gt1
  have hidx := scaledOrthDirectSum_relIndex ns Λs Γs t hΛ hΓ hle ht
  rw [← hidx]
  exact hcrit.1 ℓ h1ℓ (by rwa [hwidth_eq])

/-! ### `A₂` Lattice and Theorem 4.7 (`ℝ¹⁰`, `45619` colors) -/

private def A2Lattice : AddSubgroup (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | ∃ a b : ℤ, x 0 = (a : ℝ) - (b : ℝ) / 2 ∧ x 1 = Real.sqrt 3 / 2 * (b : ℝ)}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, hx0, hx1⟩ ⟨c, d, hy0, hy1⟩
    refine ⟨a + c, b + d, ?_, ?_⟩
    · simp only [PiLp.add_apply, hx0, hy0, Int.cast_add]; ring
    · simp only [PiLp.add_apply, hx1, hy1, Int.cast_add]; ring
  neg_mem' := by
    rintro x ⟨a, b, hx0, hx1⟩
    refine ⟨-a, -b, ?_, ?_⟩
    · simp only [PiLp.neg_apply, hx0, Int.cast_neg]; ring
    · simp only [PiLp.neg_apply, hx1, Int.cast_neg]; ring

private noncomputable def phi2A2 :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x.ofLp 0 - x.ofLp 1 / 2, Real.sqrt 3 / 2 * x.ofLp 1]
  invFun y := WithLp.toLp 2 ![y.ofLp 0 + y.ofLp 1 / Real.sqrt 3, 2 / Real.sqrt 3 * y.ofLp 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    ext i; fin_cases i
    · simp; field_simp; ring
    · simp; field_simp
  right_inv y := by
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    ext i; fin_cases i
    · simp; field_simp; ring
    · simp; field_simp

private lemma a2_isFullLattice : IsFullLattice 2 A2Lattice := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map phi2A2
  have hb0 : b 0 = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [b, phi2A2, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2] := by
    ext i; fin_cases i <;> simp [b, phi2A2, EuclideanSpace.basisFun_apply]
  refine ⟨b, span_eq_of_mem_of_exists_coords A2Lattice b ?_ ?_⟩
  · intro j
    fin_cases j
    · exact ⟨1, 0, by simp [hb0], by simp [hb0]⟩
    · exact ⟨0, 1, by simp [hb1], by simp [hb1]⟩
  · rintro x ⟨a, c, hx0, hx1⟩
    refine ⟨![a, c], ?_⟩
    ext i
    fin_cases i
    · simp [Fin.sum_univ_two, hb0, hb1, hx0]; ring
    · simp [Fin.sum_univ_two, hb0, hb1, hx1]; ring

private noncomputable def omega2Fun (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    -(1 / 2 : ℝ) * x.ofLp 0 - (Real.sqrt 3 / 2) * x.ofLp 1,
    (Real.sqrt 3 / 2) * x.ofLp 0 - (1 / 2 : ℝ) * x.ofLp 1
  ]

private lemma omega2Fun_quad (x : EuclideanSpace ℝ (Fin 2)) :
    omega2Fun (omega2Fun x) + omega2Fun x + x = 0 := by
  ext i
  fin_cases i <;> simp [omega2Fun] <;> ring_nf <;> rw [Real.sq_sqrt (by norm_num)] <;> ring

private noncomputable def omega2 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { toFun := omega2Fun
      invFun := fun x => omega2Fun (omega2Fun x)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [omega2Fun] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [omega2Fun] <;> ring
      left_inv := fun x => by
        have h1 := omega2Fun_quad x
        have h2 := omega2Fun_quad (omega2Fun x)
        ext i
        have h1i := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp i) h1
        have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp i) h2
        simp only [PiLp.add_apply, PiLp.zero_apply] at h1i h2i
        linarith
      right_inv := fun x => by
        have h1 := omega2Fun_quad x
        have h2 := omega2Fun_quad (omega2Fun x)
        ext i
        have h1i := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp i) h1
        have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp i) h2
        simp only [PiLp.add_apply, PiLp.zero_apply] at h1i h2i
        linarith }
  norm_map' := fun x => by
    change ‖omega2Fun x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [omega2Fun, Real.norm_eq_abs, sq_abs]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring

private lemma a2_isEisenstein : IsEisensteinLattice A2Lattice omega2 := by
  refine ⟨a2_isFullLattice, fun x => omega2Fun_quad x, fun x hx => ?_⟩
  rcases hx with ⟨a, b, h0, h1⟩
  refine ⟨-b, a - b, ?_, ?_⟩
  · simp [omega2, omega2Fun, h0, h1]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · simp [omega2, omega2Fun, h0, h1]; ring

private lemma a2_minNorm : minNorm A2Lattice = 1 := by
  let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hw0Λ : w0 ∈ A2Lattice := ⟨1, 0, by simp [w0], by simp [w0]⟩
  have hw0_ne : w0 ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) h0
    norm_num [w0] at this
  have hw0_norm : ‖w0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg w0) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [w0]
  refine le_antisymm ?_ ?_
  · exact (minNorm_le_norm a2_isFullLattice hw0Λ hw0_ne).trans_eq hw0_norm
  · refine le_csInf ⟨‖w0‖, w0, hw0Λ, hw0_ne, rfl⟩ ?_
    rintro _ ⟨v, ⟨a, b, h0, h1⟩, hv0, rfl⟩
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hv_sq : ‖v‖ ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change v 0 ^ 2 + v 1 ^ 2 = _
      rw [h0, h1]
      push_cast
      nlinarith [hsq3]
    have hpos : 0 < a ^ 2 - a * b + b ^ 2 := by
      have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
      by_contra hle
      have hz : a ^ 2 - a * b + b ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
      have hb0 : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (2 * a - b)])
      subst hb0
      have ha0 : a = 0 := sq_eq_zero_iff.mp (by linarith)
      apply hv0
      ext i; fin_cases i <;> simp [h0, h1, ha0]
    have hge1 : (1 : ℝ) ≤ ‖v‖ ^ 2 := by
      rw [hv_sq]
      exact_mod_cast hpos
    nlinarith [norm_nonneg v]

private lemma a2_coveringRadius : coveringRadius A2Lattice = 1 / Real.sqrt 3 := by
  let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hw0Λ : w0 ∈ A2Lattice := ⟨1, 0, by simp [w0], by simp [w0]⟩
  have hw0_min : ‖w0‖ = minNorm A2Lattice := by
    rw [a2_minNorm, ← sq_eq_sq₀ (norm_nonneg w0) zero_le_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    norm_num [w0]
  have hup := prop_eisenstein_upper_proof (by norm_num) A2Lattice omega2 a2_isEisenstein w0 hw0Λ hw0_min
  let q : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • ((2 : ℝ) • w0 + omega2 w0)
  have hq_vor : q ∈ voronoiCell A2Lattice := hup.1.1
  have hq_norm : ‖q‖ = 1 / Real.sqrt 3 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [← sq_eq_sq₀ (norm_nonneg q) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      div_pow, one_pow, hsq3]
    simp [q, w0, omega2, omega2Fun]
    ring_nf
    rw [sq_abs, hsq3]
    ring
  refine le_antisymm ?_ ?_
  · refine coveringRadius_le_of_forall a2_isFullLattice (by positivity) fun x hx => ?_
    have htest : ∀ a b : ℤ,
        2 * (x 0 * ((a : ℝ) - (b : ℝ) / 2) + x 1 * (Real.sqrt 3 / 2 * (b : ℝ))) ≤
          ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
      intro a b
      let u : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 ![(a : ℝ) - (b : ℝ) / 2, Real.sqrt 3 / 2 * (b : ℝ)]
      have huΛ : u ∈ A2Lattice := ⟨a, b, by simp [u], by simp [u]⟩
      have hinner := (voronoiCell_mem_iff_inner.mp hx) u huΛ
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two] at hinner
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, u,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hinner
      push_cast
      nlinarith [hsq3]
    have h10 := htest 1 0
    have hn10 := htest (-1) 0
    have h01 := htest 0 1
    have h0n1 := htest 0 (-1)
    have h11 := htest 1 1
    have hn11 := htest (-1) (-1)
    norm_num at h10 hn10 h01 h0n1 h11 hn11
    have hre : |x 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum : |x 0| + Real.sqrt 3 * |x 1| ≤ 1 := by
      rcases le_total 0 (x 0) with h1 | h1 <;> rcases le_total 0 (x 1) with h2 | h2
      · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
      · rw [abs_of_nonneg h1, abs_of_nonpos h2]; linarith
      · rw [abs_of_nonpos h1, abs_of_nonneg h2]; linarith
      · rw [abs_of_nonpos h1, abs_of_nonpos h2]; linarith
    have him : Real.sqrt 3 * |x 1| ≤ 1 - |x 0| := by linarith
    have him_sq : 3 * x 1 ^ 2 ≤ (1 - |x 0|) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) him 2
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [sq_abs (x 1)]
    have h3x : 3 * (x 0 ^ 2 + x 1 ^ 2) ≤ 1 := by
      have hre0 : 0 ≤ |x 0| := abs_nonneg (x 0)
      have : 4 * |x 0| ^ 2 - 2 * |x 0| ≤ 0 := by nlinarith
      nlinarith [sq_abs (x 0)]
    have hx_sq : ‖x‖ ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, div_pow, one_pow,
        Real.sq_sqrt (by norm_num)]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    exact le_of_sq_le_sq hx_sq (by positivity)
  · rw [← hq_norm]
    exact norm_le_coveringRadius a2_isFullLattice hq_vor

private lemma a2_five_add_two_omega_params :
    let Γ := eisensteinSublattice omega2 5 2 A2Lattice
    IsFullLattice 2 Γ ∧ Γ ≤ A2Lattice ∧ Γ.relIndex A2Lattice = 19 ∧
      coloringWidth A2Lattice Γ = Real.sqrt 31 / 2 := by
  intro Γ
  have hΓ_full : IsFullLattice 2 Γ := eisensteinSublattice_isFullLattice a2_isEisenstein 5 2 (by decide)
  have hΓ_le : Γ ≤ A2Lattice := eisensteinSublattice_le a2_isEisenstein 5 2
  have hthm := (thm_eisenstein_identity_proof (by norm_num) A2Lattice omega2 a2_isEisenstein).1
    5 2 (by decide)
  have hidx : Γ.relIndex A2Lattice = 19 := by
    have h1 := hthm.1
    norm_num at h1
    exact h1
  have hsub : sublatticeDist A2Lattice Γ = 2 * Real.sqrt (31 / 12) := by
    have h2 := hthm.2.1
    rw [a2_minNorm, mul_one, show ((5 : ℤ) : ℂ) = 5 by norm_num,
      show ((2 : ℤ) : ℂ) = 2 by norm_num, hexDist_five_add_two_omegaC] at h2
    exact h2
  have hdiam : Metric.diam (voronoiCell A2Lattice) = 2 / Real.sqrt 3 := by
    rw [diam_voronoiCell_eq_two_mul_coveringRadius a2_isFullLattice, a2_coveringRadius]
    ring
  have hwidth : coloringWidth A2Lattice Γ = Real.sqrt 31 / 2 := by
    rw [coloringWidth, hsub, hdiam]
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    have hmul : Real.sqrt (31 / 12) * Real.sqrt 3 = Real.sqrt 31 / 2 := by
      rw [← Real.sqrt_mul (by norm_num), show (31 / 12 : ℝ) * 3 = 31 / 4 by norm_num,
        Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    calc 2 * Real.sqrt (31 / 12) / (2 / Real.sqrt 3)
        = Real.sqrt (31 / 12) * Real.sqrt 3 := by field_simp
      _ = Real.sqrt 31 / 2 := hmul
  exact ⟨hΓ_full, hΓ_le, hidx, hwidth⟩

private def ns10 : Fin 2 → ℕ
  | ⟨0, _⟩ => 8
  | ⟨1, _⟩ => 2

theorem thm_dim10_45619_proof :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (217 / 214) → ChromaticIntervalLe 10 45619 ℓ) ∧
      ChromaticLe 10 45619 := by
  obtain ⟨ω8, hE8, _, hwidth8, hidx8, _⟩ := cor_exact_widths_D4_E6Dual_E8_proof.2.2
  obtain ⟨hΓ2_full, hΓ2_le, hidx2, hwidth2⟩ := a2_five_add_two_omega_params
  let Γ8 := eisensteinSublattice ω8 3 1 E8Lattice
  let Γ2 := eisensteinSublattice omega2 5 2 A2Lattice
  have hΓ8_full : IsFullLattice 8 Γ8 := eisensteinSublattice_isFullLattice hE8 3 1 (by decide)
  have hΓ8_le : Γ8 ≤ E8Lattice := eisensteinSublattice_le hE8 3 1
  let Λs : (i : Fin 2) → AddSubgroup (EuclideanSpace ℝ (Fin (ns10 i))) := fun i =>
    match i with
    | ⟨0, _⟩ => E8Lattice
    | ⟨1, _⟩ => A2Lattice
  let Γs : (i : Fin 2) → AddSubgroup (EuclideanSpace ℝ (Fin (ns10 i))) := fun i =>
    match i with
    | ⟨0, _⟩ => Γ8
    | ⟨1, _⟩ => Γ2
  have hns : ∀ i, 0 < ns10 i := fun i => by fin_cases i <;> decide
  have hΛ : ∀ i, IsFullLattice (ns10 i) (Λs i) := fun i => by
    fin_cases i
    · exact hE8.1
    · exact a2_isFullLattice
  have hΓ : ∀ i, IsFullLattice (ns10 i) (Γs i) := fun i => by
    fin_cases i
    · exact hΓ8_full
    · exact hΓ2_full
  have hle : ∀ i, Γs i ≤ Λs i := fun i => by
    fin_cases i
    · exact hΓ8_le
    · exact hΓ2_le
  have hd : ∀ i, 0 < coloringWidth (Λs i) (Γs i) := fun i => by
    fin_cases i
    · change 0 < coloringWidth E8Lattice Γ8
      rw [hwidth8]; positivity
    · change 0 < coloringWidth A2Lattice Γ2
      rw [hwidth2]; positivity
  have hprod := prop_product_rule_proof (by norm_num : 0 < 2) ns10 hns Λs Γs hΛ hΓ hle hd
  have hinv : (∑ i : Fin 2, 1 / coloringWidth (Λs i) (Γs i) ^ 2) = 214 / 217 := by
    rw [Fin.sum_univ_two]
    change 1 / coloringWidth E8Lattice Γ8 ^ 2 + 1 / coloringWidth A2Lattice Γ2 ^ 2 = 214 / 217
    rw [hwidth8, hwidth2, Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hdMax : Real.sqrt (1 / (∑ i : Fin 2, 1 / coloringWidth (Λs i) (Γs i) ^ 2)) =
      Real.sqrt (217 / 214) := by
    rw [hinv]
    norm_num
  have hdim : ∑ i : Fin 2, ns10 i = 10 := by decide
  have hidx_prod : (∏ i : Fin 2, (Γs i).relIndex (Λs i)) = 45619 := by
    rw [Fin.prod_univ_two]
    change Γ8.relIndex E8Lattice * Γ2.relIndex A2Lattice = 45619
    rw [hidx8, hidx2]
  have hmain : ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (217 / 214) → ChromaticIntervalLe 10 45619 ℓ := by
    intro ℓ h1ℓ hℓ
    have h := hprod.2.2.2 (by rw [hinv]; norm_num) ℓ h1ℓ (by rwa [hdMax])
    rwa [hdim, hidx_prod] at h
  refine ⟨hmain, ?_⟩
  have h1lt : (1 : ℝ) < Real.sqrt (217 / 214) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨c, hc⟩ := hmain 1 le_rfl h1lt
  exact ⟨c, fun x y hxy => hc x y hxy.ge hxy.le⟩

/-! ### `ℤ` Lattice, `4ℤ` Sublattice, and Corollary 4.8 (`ℝ⁹`, `9604` colors) -/

private def Z1Lattice : AddSubgroup (EuclideanSpace ℝ (Fin 1)) where
  carrier := {x | ∃ k : ℤ, x 0 = (k : ℝ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]⟩
  neg_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨-a, by simp [ha]⟩

private def Z4Sublattice : AddSubgroup (EuclideanSpace ℝ (Fin 1)) where
  carrier := {x | ∃ k : ℤ, x 0 = 4 * (k : ℝ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]; ring⟩
  neg_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨-a, by simp [ha]⟩

private lemma z1_isFullLattice : IsFullLattice 1 Z1Lattice := by
  let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  refine ⟨b, span_eq_of_mem_of_exists_coords Z1Lattice b ?_ ?_⟩
  · intro j
    fin_cases j
    exact ⟨1, by simp [b, EuclideanSpace.basisFun_apply]⟩
  · rintro x ⟨k, hk⟩
    refine ⟨![k], ?_⟩
    ext i; fin_cases i
    simp [b, EuclideanSpace.basisFun_apply, hk]

private lemma z4_isFullLattice : IsFullLattice 1 Z4Sublattice := by
  let S : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x => (4 : ℝ) • x
      invFun := fun x => (1 / 4 : ℝ) • x
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun c x => by dsimp; rw [smul_comm]
      left_inv := fun x => by dsimp; rw [smul_smul]; norm_num
      right_inv := fun x => by dsimp; rw [smul_smul]; norm_num }
  let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.map S
  refine ⟨b, span_eq_of_mem_of_exists_coords Z4Sublattice b ?_ ?_⟩
  · intro j
    fin_cases j
    exact ⟨1, by simp [b, S, EuclideanSpace.basisFun_apply]⟩
  · rintro x ⟨k, hk⟩
    refine ⟨![k], ?_⟩
    ext i; fin_cases i
    simp [b, S, EuclideanSpace.basisFun_apply, hk]
    ring

private lemma z4_le_z1 : Z4Sublattice ≤ Z1Lattice := by
  rintro x ⟨k, hk⟩
  exact ⟨4 * k, by push_cast; exact hk⟩

private lemma z4_relIndex_z1 : Z4Sublattice.relIndex Z1Lattice = 4 := by
  let φ : Z1Lattice →+ ZMod 4 :=
    { toFun := fun x => (⌊x.1 0⌋ : ZMod 4)
      map_zero' := by simp
      map_add' := fun x y => by
        rcases x.2 with ⟨a, ha⟩
        rcases y.2 with ⟨b, hb⟩
        have hxy : (x.1 + y.1) 0 = ((a + b : ℤ) : ℝ) := by
          simp [ha, hb]
        change ((⌊(x.1 + y.1) 0⌋ : ℤ) : ZMod 4) = ((⌊x.1 0⌋ : ℤ) : ZMod 4) + ((⌊y.1 0⌋ : ℤ) : ZMod 4)
        rw [hxy, ha, hb, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast, Int.cast_add] }
  have hsurj : Function.Surjective φ := by
    intro m
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(m.val : ℝ)]
    have hx : x ∈ Z1Lattice := ⟨(m.val : ℤ), by simp [x]⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    change ((⌊x 0⌋ : ℤ) : ZMod 4) = m
    have hx0 : x 0 = ((m.val : ℤ) : ℝ) := by simp [x]
    rw [hx0, Int.floor_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hker : φ.ker = Z4Sublattice.addSubgroupOf Z1Lattice := by
    ext ⟨x, hx⟩
    rcases hx with ⟨k, hk⟩
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    change ((⌊x 0⌋ : ℤ) : ZMod 4) = 0 ↔ x ∈ Z4Sublattice
    rw [hk, Int.floor_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, by rw [hk, hq]; push_cast; rfl⟩
    · rintro ⟨q, hq⟩
      have hkq : (k : ℝ) = ((4 * q : ℤ) : ℝ) := by push_cast; linarith
      exact ⟨q, Int.cast_injective hkq⟩
  let e : (Z1Lattice ⧸ Z4Sublattice.addSubgroupOf Z1Lattice) ≃+ ZMod 4 :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
  calc Z4Sublattice.relIndex Z1Lattice
      = Nat.card (Z1Lattice ⧸ Z4Sublattice.addSubgroupOf Z1Lattice) := rfl
    _ = Nat.card (ZMod 4) := Nat.card_congr e.toEquiv
    _ = 4 := by simp

private lemma z1_voronoiCell_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ voronoiCell Z1Lattice ↔ |x 0| ≤ 1 / 2 := by
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ = |y 0| := fun y => by
    rw [← sq_eq_sq₀ (norm_nonneg y) (abs_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Real.norm_eq_abs]
  rw [voronoiCell_mem_iff_inner]
  constructor
  · intro h
    have h1 := h (WithLp.toLp 2 ![1]) ⟨1, by simp⟩
    have hn1 := h (WithLp.toLp 2 ![-1]) ⟨-1, by simp⟩
    rw [PiLp.inner_apply, hnorm, Fin.sum_univ_one] at h1 hn1
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero] at h1 hn1
    norm_num at h1 hn1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro hx b ⟨k, hk⟩
    rw [PiLp.inner_apply, hnorm, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial, hk, sq_abs]
    have h1 : 2 * (x 0 * (k : ℝ)) ≤ |(k : ℝ)| := by
      have h2 : |2 * (x 0 * (k : ℝ))| ≤ |(k : ℝ)| := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        have := mul_le_mul_of_nonneg_right hx (abs_nonneg (k : ℝ))
        linarith
      exact le_trans (le_abs_self _) h2
    have hk_sq : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
      have hk_int : (|k| : ℤ) ≤ k ^ 2 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · have : 1 ≤ |k| := Int.one_le_abs hk0
          nlinarith [sq_abs k]
      exact_mod_cast hk_int
    linarith

private lemma z1_diam : Metric.diam (voronoiCell Z1Lattice) = 1 := by
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ = |y 0| := fun y => by
    rw [← sq_eq_sq₀ (norm_nonneg y) (abs_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Real.norm_eq_abs]
  have hR : coveringRadius Z1Lattice = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine coveringRadius_le_of_forall z1_isFullLattice (by norm_num) fun x hx => ?_
      rw [hnorm]
      exact (z1_voronoiCell_iff x).mp hx
    · let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
      have hx0 : x0 ∈ voronoiCell Z1Lattice := (z1_voronoiCell_iff x0).mpr (by norm_num [x0])
      have hx0_norm : ‖x0‖ = 1 / 2 := by rw [hnorm]; norm_num [x0]
      rw [← hx0_norm]
      exact norm_le_coveringRadius z1_isFullLattice hx0
  rw [diam_voronoiCell_eq_two_mul_coveringRadius z1_isFullLattice, hR]
  norm_num

private lemma z1_z4_coloringWidth : coloringWidth Z1Lattice Z4Sublattice = 3 := by
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin 1), ‖y‖ = |y 0| := fun y => by
    rw [← sq_eq_sq₀ (norm_nonneg y) (abs_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Real.norm_eq_abs]
  have hsub : sublatticeDist Z1Lattice Z4Sublattice = 3 := by
    refine le_antisymm ?_ ?_
    · let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![4]
      let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
      let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(1 / 2)]
      have hv : v ∈ Z4Sublattice := ⟨1, by norm_num [v]⟩
      have hv0 : v ≠ 0 := by
        intro h0
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h0
        norm_num [v] at this
      have hx : x ∈ voronoiCell Z1Lattice := (z1_voronoiCell_iff x).mpr (by norm_num [x])
      have hy : y ∈ voronoiCell Z1Lattice := (z1_voronoiCell_iff y).mpr (by norm_num [y])
      have hdist : dist x (v + y) = 3 := by
        rw [dist_eq_norm, hnorm]
        simp only [PiLp.sub_apply, PiLp.add_apply, v, x, y, Matrix.cons_val_zero]
        norm_num
      exact (sublatticeDist_le_cellDist hv hv0).trans ((cellDist_le_dist Z1Lattice v hx hy).trans_eq hdist)
    · refine le_sublatticeDist_of_forall (by norm_num) z4_isFullLattice fun v hv hv0 => ?_
      rcases hv with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by
        rintro rfl
        apply hv0
        ext i; fin_cases i; simp [hk]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
        exact_mod_cast this
      have hv4 : 4 ≤ ‖v‖ := by
        rw [hnorm, hk, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      have hlb := norm_sub_diam_le_cellDist z1_isFullLattice v
      rw [z1_diam] at hlb
      linarith
  rw [coloringWidth, hsub, z1_diam, div_one]

private def ns9 : Fin 2 → ℕ
  | ⟨0, _⟩ => 8
  | ⟨1, _⟩ => 1

theorem cor_dim9_9604_proof :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (63 / 61) → ChromaticIntervalLe 9 9604 ℓ) ∧
      ChromaticLe 9 9604 := by
  obtain ⟨ω8, hE8, _, hwidth8, hidx8, _⟩ := cor_exact_widths_D4_E6Dual_E8_proof.2.2
  let Γ8 := eisensteinSublattice ω8 3 1 E8Lattice
  have hΓ8_full : IsFullLattice 8 Γ8 := eisensteinSublattice_isFullLattice hE8 3 1 (by decide)
  have hΓ8_le : Γ8 ≤ E8Lattice := eisensteinSublattice_le hE8 3 1
  let Λs : (i : Fin 2) → AddSubgroup (EuclideanSpace ℝ (Fin (ns9 i))) := fun i =>
    match i with
    | ⟨0, _⟩ => E8Lattice
    | ⟨1, _⟩ => Z1Lattice
  let Γs : (i : Fin 2) → AddSubgroup (EuclideanSpace ℝ (Fin (ns9 i))) := fun i =>
    match i with
    | ⟨0, _⟩ => Γ8
    | ⟨1, _⟩ => Z4Sublattice
  have hns : ∀ i, 0 < ns9 i := fun i => by fin_cases i <;> decide
  have hΛ : ∀ i, IsFullLattice (ns9 i) (Λs i) := fun i => by
    fin_cases i
    · exact hE8.1
    · exact z1_isFullLattice
  have hΓ : ∀ i, IsFullLattice (ns9 i) (Γs i) := fun i => by
    fin_cases i
    · exact hΓ8_full
    · exact z4_isFullLattice
  have hle : ∀ i, Γs i ≤ Λs i := fun i => by
    fin_cases i
    · exact hΓ8_le
    · exact z4_le_z1
  have hd : ∀ i, 0 < coloringWidth (Λs i) (Γs i) := fun i => by
    fin_cases i
    · change 0 < coloringWidth E8Lattice Γ8
      rw [hwidth8]; positivity
    · change 0 < coloringWidth Z1Lattice Z4Sublattice
      rw [z1_z4_coloringWidth]; positivity
  have hprod := prop_product_rule_proof (by norm_num : 0 < 2) ns9 hns Λs Γs hΛ hΓ hle hd
  have hinv : (∑ i : Fin 2, 1 / coloringWidth (Λs i) (Γs i) ^ 2) = 61 / 63 := by
    rw [Fin.sum_univ_two]
    change 1 / coloringWidth E8Lattice Γ8 ^ 2 +
      1 / coloringWidth Z1Lattice Z4Sublattice ^ 2 = 61 / 63
    rw [hwidth8, z1_z4_coloringWidth, Real.sq_sqrt (by norm_num)]
    norm_num
  have hdMax : Real.sqrt (1 / (∑ i : Fin 2, 1 / coloringWidth (Λs i) (Γs i) ^ 2)) =
      Real.sqrt (63 / 61) := by
    rw [hinv]
    norm_num
  have hdim : ∑ i : Fin 2, ns9 i = 9 := by decide
  have hidx_prod : (∏ i : Fin 2, (Γs i).relIndex (Λs i)) = 9604 := by
    rw [Fin.prod_univ_two]
    change Γ8.relIndex E8Lattice * Z4Sublattice.relIndex Z1Lattice = 9604
    rw [hidx8, z4_relIndex_z1]
  have hmain : ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ < Real.sqrt (63 / 61) → ChromaticIntervalLe 9 9604 ℓ := by
    intro ℓ h1ℓ hℓ
    have h := hprod.2.2.2 (by rw [hinv]; norm_num) ℓ h1ℓ (by rwa [hdMax])
    rwa [hdim, hidx_prod] at h
  refine ⟨hmain, ?_⟩
  have h1lt : (1 : ℝ) < Real.sqrt (63 / 61) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨c, hc⟩ := hmain 1 le_rfl h1lt
  exact ⟨c, fun x y hxy => hc x y hxy.ge hxy.le⟩

end UpperBoundsChromaticNumbers
