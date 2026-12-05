module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.RepTheory
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.NormNum
import TauCeti.RepresentationTheory.Compact.Finite
import TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition

/-!
# Characterization of mixing groups as Dedekind groups (Section 9)

This module formalizes Lemma `lem:dedekind-mixing` (Section 9) of Chin Ho Lee and Emanuele Viola,
*Pseudorandom bits for non-commutative programs* (`arXiv:2506.01832`), together with structural
examples and source-discrepancy counterexamples:

* `isMixing_iff_isDedekindGroup` (`lem:dedekind-mixing`): a finite group `G` is mixing if and only
  if every subgroup of `G` is normal (Dedekind). The two directions correspond to the two claims
  in Section 9:
  - `isMixing_of_isDedekindGroup`: if every subgroup of `G` is normal, then the `1`-eigenspace of
    `ρ(g)` is a `G`-subrepresentation for any irrep `ρ`, hence trivial or all of `V`.
  - `isDedekindGroup_of_isMixing`: decomposing the unitary permutation representation on
    `G ⧸ ⟨g⟩` into irreducibles shows that `g` acts trivially on every coset `x ⟨g⟩`, so
    `⟨g⟩ ◁ G` for every `g ∈ G`.
* `isDedekindGroup_of_commGroup`, `isDedekindGroup_quaternionGroup_two`,
  `isDedekindGroup_hamiltonian_product`, and `isMixing_dedekind_two_group`: concrete families of
  Dedekind and mixing groups (including all commutative groups, `ℚ₈`, Dedekind `2`-groups
  `ℚ₈ × ℤ₂^t`, and `ℚ₈ × ℤ₂^t × D` for finite abelian `D` of odd order).
* `counterexample_literal_mixing_def` and `counterexample_literal_dedekind_def`: compiling
  counterexamples documenting the two wording discrepancies in Definition `def:mixing` (requiring
  `g ≠ 1` rather than `ρ(g) ≠ 1`, falsified by `ℤ₂ × ℤ₂`) and the Dedekind group definition
  (omitting commutative groups such as `ℤ₂`).
* `not_isDedekindGroup_dihedralGroup_three`: `𝔻₃ ≅ S₃` is neither Dedekind nor mixing.
-/

public section

namespace Papers.arxiv_2506_01832

open scoped InnerProductSpace Matrix

/-! ### Helper: normality via cyclic subgroups -/

/-- A group is Dedekind if and only if every cyclic subgroup `Subgroup.zpowers g` is normal. -/
theorem isDedekindGroup_iff_zpowers_normal {G : Type*} [Group G] :
    IsDedekindGroup G ↔ ∀ g : G, (Subgroup.zpowers g).Normal := by
  constructor
  · intro hG g; exact hG (Subgroup.zpowers g)
  · intro hcyc H
    constructor
    intro h hh x
    have hmem : x * h * x⁻¹ ∈ Subgroup.zpowers h :=
      (hcyc h).conj_mem h (Subgroup.mem_zpowers h) x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [← hk]
    exact H.zpow_mem hh k

/-! ### Section 9, Claim 1: Dedekind implies mixing -/

/-- Section 9, Claim 1: every finite Dedekind group is mixing. -/
theorem isMixing_of_isDedekindGroup {G : Type*} [Group G]
    (hG : IsDedekindGroup G) : IsMixing G := by
  let _ : TopologicalSpace G := ⊥
  intro c g hne v hv
  by_contra hv0
  let ρ := c.model.rep
  let V := EuclideanSpace ℂ (Fin c.model.dim)
  -- Convert `v` to a nonzero vector `u ∈ V` fixed by `ρ g`
  let u : V := (EuclideanSpace.equiv (Fin c.model.dim) ℂ).symm v
  have hu0 : u ≠ 0 := fun h => hv0 <| by
    have := congrArg (EuclideanSpace.equiv (Fin c.model.dim) ℂ) h
    simpa [u] using this
  have hρg_apply : ∀ w : V,
      ((ρ g w : V) : Fin c.model.dim → ℂ) = irrepMatrix c.model g *ᵥ (w : Fin c.model.dim → ℂ) := by
    intro w
    ext i
    have hmat := LinearMap.toMatrix_mulVec_repr c.model.basis.toBasis c.model.basis.toBasis
      (ρ g).toLinearMap w
    have hrepr : ∀ x : V,
        (c.model.basis.toBasis.repr x : Fin c.model.dim → ℂ) = (x : Fin c.model.dim → ℂ) := by
      intro x; ext j
      simp [c.model.basis_def, EuclideanSpace.basisFun_repr]
    have hi := congrFun hmat i
    rw [hrepr, hrepr] at hi
    exact hi.symm
  have hgu : ρ g u = u := by
    apply (EuclideanSpace.equiv (Fin c.model.dim) ℂ).injective
    have h1 := hρg_apply u
    exact h1.trans hv
  -- The 1-eigenspace `K` of `ρ g` is a nonzero subrepresentation of `c.model.rep`
  let K : Submodule ℂ V := LinearMap.ker ((ρ g).toLinearMap - LinearMap.id)
  have huK : u ∈ K := by
    simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
      LinearMap.id_apply, hgu, sub_self]
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at huK
    exact hu0 huK
  have hK_inv : ∀ x : G, ∀ w ∈ K, ρ x w ∈ K := by
    intro x w hw
    simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
      LinearMap.id_apply, sub_eq_zero] at hw ⊢
    have hconj : x⁻¹ * g * x ∈ Subgroup.zpowers g := by
      simpa using (hG (Subgroup.zpowers g)).conj_mem g (Subgroup.mem_zpowers g) x⁻¹
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
    have hpow : ∀ m : ℤ, ρ (g ^ m) w = w := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [zpow_add_one, map_mul]
        change ρ (g ^ (n : ℤ)) (ρ g w) = w
        rw [hw, ih]
      | pred n ih =>
        rw [zpow_sub_one, map_mul]
        have hinv : ρ g⁻¹ w = w := by
          calc ρ g⁻¹ w = ρ g⁻¹ (ρ g w) := by rw [hw]
            _ = ρ (g⁻¹ * g) w := by rw [map_mul]; rfl
            _ = w := by rw [inv_mul_cancel, map_one]; rfl
        change ρ (g ^ (-(n : ℤ))) (ρ g⁻¹ w) = w
        rw [hinv, ih]
    have hgx : g * x = x * (x⁻¹ * g * x) := by group
    calc ρ g (ρ x w) = ρ (g * x) w := by rw [map_mul]; rfl
      _ = ρ (x * (x⁻¹ * g * x)) w := by rw [hgx]
      _ = ρ x (ρ (x⁻¹ * g * x) w) := by rw [map_mul]; rfl
      _ = ρ x (ρ (g ^ k) w) := by rw [← hk]
      _ = ρ x w := by rw [hpow k]
  let subK : Subrepresentation c.model.rep.toRepresentation :=
    { toSubmodule := K
      apply_mem_toSubmodule := fun x _ hw => hK_inv x _ hw }
  have hsub_ne_bot : subK ≠ ⊥ := fun h => hK_ne_bot (congrArg Subrepresentation.toSubmodule h)
  have _ : IsSimpleOrder (Subrepresentation c.model.rep.toRepresentation) := c.model.isIrreducible
  have hsub_top : subK = ⊤ := (eq_bot_or_eq_top subK).resolve_left hsub_ne_bot
  have hK_top : K = ⊤ := congrArg Subrepresentation.toSubmodule hsub_top
  -- Hence `ρ g = 1`, contradicting `irrepMatrix c.model g ≠ 1`
  apply hne
  ext i j
  have hbasis_mem : c.model.basis j ∈ K := by rw [hK_top]; trivial
  simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
    LinearMap.id_apply, sub_eq_zero] at hbasis_mem
  have hcol := hρg_apply (c.model.basis j)
  rw [hbasis_mem] at hcol
  have hi := congrFun hcol i
  have hmul_ei : (irrepMatrix c.model g *ᵥ (c.model.basis j : Fin c.model.dim → ℂ)) i =
      irrepMatrix c.model g i j := by
    simp only [c.model.basis_def, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hmul_ei] at hi
  rw [← hi]
  simp [c.model.basis_def, Matrix.one_apply]

/-! ### Section 9, Claim 2: Mixing implies Dedekind -/

/-- Section 9, Claim 2: every finite mixing group is Dedekind. -/
theorem isDedekindGroup_of_isMixing {G : Type*} [Group G] [Finite G]
    (hG : IsMixing G) : IsDedekindGroup G := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  classical
  rw [isDedekindGroup_iff_zpowers_normal]
  intro g
  let H : Subgroup G := Subgroup.zpowers g
  let Q := G ⧸ H
  let _ : Fintype Q := QuotientGroup.fintype H
  let V := EuclideanSpace ℂ Q
  -- Build the unitary left-translation permutation rep on `V = EuclideanSpace ℂ (G ⧸ ⟨g⟩)`
  let permMap (x : G) : V →L[ℂ] V :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f => (EuclideanSpace.equiv Q ℂ).symm (fun q => (f : Q → ℂ) (x⁻¹ • q))
        map_add' := fun f₁ f₂ => by ext q; rfl
        map_smul' := fun c f => by ext q; rfl }
  have hperm_apply : ∀ (x : G) (f : V) (q : Q), (permMap x f : Q → ℂ) q = (f : Q → ℂ) (x⁻¹ • q) :=
    fun _ _ _ => rfl
  let π : ContRepresentation ℂ G V :=
    ContRepresentation.ofMonoidHom
      { toFun := permMap
        map_one' := by
          ext f q
          simp [hperm_apply]
        map_mul' := fun x y => by
          ext f q
          simp [hperm_apply, mul_inv_rev, mul_smul] }
  have hπ_apply : ∀ (x : G) (f : V) (q : Q), (π x f : Q → ℂ) q = (f : Q → ℂ) (x⁻¹ • q) :=
    fun _ _ _ => rfl
  have hπ_unitary : ContRepresentation.IsUnitary π := by
    rw [ContRepresentation.isUnitary_iff_norm_map]
    intro x f
    have hsq : ‖π x f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [hπ_apply]
      exact Equiv.sum_comp (MulAction.toPerm x⁻¹) (fun q => ‖(f : Q → ℂ) q‖ ^ 2)
    nlinarith [norm_nonneg (π x f), norm_nonneg f]
  -- Decompose `π` into pairwise orthogonal irreducible subrepresentations
  obtain ⟨m, U, hU_irr, hU_orth, hU_int, _⟩ :=
    hπ_unitary.exists_orthogonal_irreducible_decomposition
  -- Indicator vector `e₀` of the trivial coset `1 · H`
  let q₀ : Q := (1 : G)
  let e₀ : V := PiLp.single 2 q₀ (1 : ℂ)
  have hge₀ : π g e₀ = e₀ := by
    ext q
    rw [hπ_apply]
    simp only [e₀, PiLp.ofLp_single, Pi.single_apply]
    congr 1
    rw [eq_iff_iff]
    constructor
    · intro hq
      have h1 : g • (g⁻¹ • q) = g • q₀ := congrArg (g • ·) hq
      rw [smul_inv_smul] at h1
      rw [h1]
      change ((g * 1 : G) : Q) = ((1 : G) : Q)
      rw [mul_one, QuotientGroup.eq, mul_one]
      exact inv_mem (Subgroup.mem_zpowers g)
    · intro hq
      rw [hq]
      change ((g⁻¹ * 1 : G) : Q) = ((1 : G) : Q)
      rw [mul_one, QuotientGroup.eq, mul_one, inv_inv]
      exact Subgroup.mem_zpowers g
  -- Decompose `e₀ = ∑ i, w i` with `w i ∈ U i`
  let wDS : DirectSum (Fin m) (fun i => (U i).toSubmodule) := (Equiv.ofBijective _ hU_int).symm e₀
  let w : ∀ i : Fin m, (U i).toSubmodule := fun i => wDS i
  have he₀_sum : ∑ i : Fin m, (w i : V) = e₀ := by
    have h := (Equiv.ofBijective _ hU_int).apply_symm_apply e₀
    change DirectSum.coeLinearMap (fun i : Fin m => (U i).toSubmodule) wDS = e₀ at h
    rw [DirectSum.coeLinearMap_eq_dfinsuppSum] at h
    rw [← h, DFinsupp.sum]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      have hw0 : wDS i = 0 := DFinsupp.notMem_support_iff.mp hi
      change ((wDS i : (U i).toSubmodule) : V) = 0
      rw [hw0]
      rfl
  -- Since `π g e₀ = e₀` and `U i` are `G`-invariant and independent, `π g (w i) = w i`
  have hgw : ∀ i : Fin m, π g (w i : V) = (w i : V) := by
    intro i
    have hsum_eq : ∑ j : Fin m, (π g (w j : V) - (w j : V)) = 0 := by
      rw [Finset.sum_sub_distrib, ← map_sum, he₀_sum, hge₀, sub_self]
    have hmem : ∀ j : Fin m, π g (w j : V) - (w j : V) ∈ (U j).toSubmodule := fun j =>
      Submodule.sub_mem _ ((U j).contRepresentation_apply_mem_toSubmodule g _ (w j).2) (w j).2
    -- Use pairwise orthogonality of `U j` to project onto `U i`
    have hinner0 :
        ⟪(π g (w i : V) - (w i : V)), ∑ j : Fin m, (π g (w j : V) - (w j : V))⟫_ℂ = 0 := by
      rw [hsum_eq, inner_zero_right]
    rw [inner_sum] at hinner0
    rw [Finset.sum_eq_single i] at hinner0
    · exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner0)
    · intro j _ hji
      exact hU_orth hji.symm ⟨_, hmem i⟩ ⟨_, hmem j⟩
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- For every `i` with `w i ≠ 0`, `π g` acts as the identity on all of `U i` (by `IsMixing G`)
  have hU_fixed : ∀ i : Fin m, (w i : V) ≠ 0 → ∀ u ∈ (U i).toSubmodule, π g u = u := by
    intro i hwi
    -- Transfer the unitary irreducible subrepresentation `U i` to a standard Euclidean space
    let Wi := (U i).toSubmodule
    let d := Module.finrank ℂ Wi
    let b := stdOrthonormalBasis ℂ Wi
    let iso : Wi ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) := b.repr
    let subRep : ContRepresentation ℂ G Wi :=
      π.subrepresentation Wi (fun x v hv => (U i).contRepresentation_apply_mem_toSubmodule x v hv)
    have hsub_unitary : ContRepresentation.IsUnitary subRep := by
      rw [ContRepresentation.isUnitary_iff_norm_map]
      intro x u
      change ‖((subRep x u : Wi) : V)‖ = ‖(u : V)‖
      rw [ContRepresentation.coe_subrepresentation_apply]
      exact (ContRepresentation.isUnitary_iff_norm_map π).mp hπ_unitary x (u : V)
    let stdRep : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin d)) :=
      ContinuousLinearEquiv.congr iso.toContinuousLinearEquiv subRep
    have hstd_unitary : ContRepresentation.IsUnitary stdRep := hsub_unitary.congr iso
    have hsub_irr : subRep.toRepresentation.IsIrreducible := by
      have heq := (U i).toRepresentation_subrepresentation_toSubmodule
      simpa [subRep, Wi, heq] using hU_irr i
    have hstd_irr : stdRep.toRepresentation.IsIrreducible :=
      ContinuousLinearEquiv.isIrreducible_congr _ hsub_irr
    obtain ⟨c, e, he⟩ := (TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq d stdRep
      continuous_of_discreteTopology hstd_unitary hstd_irr
    -- `e (iso (w i))` is a nonzero 1-eigenvector of `c.model.rep g`
    let v_eucl : EuclideanSpace ℂ (Fin c.model.dim) := e (iso (w i))
    have hv_ne : (v_eucl : Fin c.model.dim → ℂ) ≠ 0 := by
      intro h0
      have hv0 : v_eucl = 0 := (EuclideanSpace.equiv _ ℂ).injective h0
      have hwi0 : w i = 0 := iso.injective (e.injective (by simpa [v_eucl] using hv0))
      exact hwi (congrArg Subtype.val hwi0)
    have hcg_v : c.model.rep g v_eucl = v_eucl := by
      have h1 : c.model.rep g v_eucl = e (stdRep g (iso (w i))) := by
        rw [← he]
        simp [v_eucl]
      rw [h1]
      have h2 : stdRep g (iso (w i)) = iso (subRep g (w i)) := by
        simp [stdRep]
      rw [h2]
      have h3 : subRep g (w i) = w i := by
        apply Subtype.ext
        rw [ContRepresentation.coe_subrepresentation_apply]
        exact hgw i
      rw [h3]
    have hrepr : ∀ x : EuclideanSpace ℂ (Fin c.model.dim),
        (c.model.basis.toBasis.repr x : Fin c.model.dim → ℂ) = (x : Fin c.model.dim → ℂ) := by
      intro x; ext j
      simp [c.model.basis_def, EuclideanSpace.basisFun_repr]
    have hmat_v : irrepMatrix c.model g *ᵥ (v_eucl : Fin c.model.dim → ℂ) =
        (v_eucl : Fin c.model.dim → ℂ) := by
      ext k
      have hmat := LinearMap.toMatrix_mulVec_repr c.model.basis.toBasis c.model.basis.toBasis
        (c.model.rep g).toLinearMap v_eucl
      have hk := congrFun hmat k
      rw [hrepr, hrepr] at hk
      change (irrepMatrix c.model g *ᵥ (v_eucl : Fin c.model.dim → ℂ)) k =
        ((c.model.rep g v_eucl : EuclideanSpace ℂ (Fin c.model.dim)) : Fin c.model.dim → ℂ) k at hk
      rw [hk, hcg_v]
    -- By `IsMixing G`, `irrepMatrix c.model g = 1`
    have hmat_one : irrepMatrix c.model g = 1 := by
      by_contra hne
      exact hv_ne (hG c g hne (v_eucl : Fin c.model.dim → ℂ) hmat_v)
    -- Hence `c.model.rep g = 1`, and transporting back along `e ∘ iso`, `π g u = u` on `U i`
    have hc_one : ∀ y : EuclideanSpace ℂ (Fin c.model.dim), c.model.rep g y = y := by
      intro y
      apply (EuclideanSpace.equiv (Fin c.model.dim) ℂ).injective
      ext k
      have hmat := LinearMap.toMatrix_mulVec_repr c.model.basis.toBasis c.model.basis.toBasis
        (c.model.rep g).toLinearMap y
      have hk := congrFun hmat k
      rw [hrepr, hrepr] at hk
      rw [show LinearMap.toMatrix c.model.basis.toBasis c.model.basis.toBasis
          (c.model.rep g).toLinearMap = irrepMatrix c.model g from rfl,
        hmat_one, Matrix.one_mulVec] at hk
      exact hk.symm
    intro u hu
    have hsub_u : subRep g ⟨u, hu⟩ = ⟨u, hu⟩ := by
      apply iso.injective
      apply e.injective
      have h1 : e (iso (subRep g ⟨u, hu⟩)) = c.model.rep g (e (iso ⟨u, hu⟩)) := by
        rw [← he]
        simp [stdRep]
      rw [h1, hc_one]
    have hval := congrArg Subtype.val hsub_u
    rwa [ContRepresentation.coe_subrepresentation_apply] at hval
  -- Therefore `π g (π x e₀) = π x e₀` for every `x : G`!
  have hgx : ∀ x : G, π g (π x e₀) = π x e₀ := by
    intro x
    rw [← he₀_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hwi : (w i : V) = 0
    · simp [hwi]
    · exact hU_fixed i hwi (π x (w i : V))
        ((U i).contRepresentation_apply_mem_toSubmodule x _ (w i).2)
  -- Evaluate `π g (π x⁻¹ e₀) = π x⁻¹ e₀` at `x⁻¹` to deduce `x * g * x⁻¹ ∈ ⟨g⟩`
  constructor
  intro h hh x
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  suffices hconj : x * g * x⁻¹ ∈ H by
    have hpow : (x * g * x⁻¹) ^ k = x * g ^ k * x⁻¹ := by
      rw [conj_zpow]
    rw [← hpow]
    exact H.zpow_mem hconj k
  have heval' := congrArg (fun f : V => (f : Q → ℂ) ((x⁻¹ : G) : Q)) (hgx x⁻¹)
  have hrhs' : (π x⁻¹ e₀ : Q → ℂ) ((x⁻¹ : G) : Q) = 1 := by
    rw [hπ_apply, inv_inv]
    have hx : x • ((x⁻¹ : G) : Q) = q₀ := by
      change ((x * x⁻¹ : G) : Q) = (1 : G)
      simp
    rw [hx]; simp [e₀]
  have hlhs' : (π g (π x⁻¹ e₀) : Q → ℂ) ((x⁻¹ : G) : Q) =
      (e₀ : Q → ℂ) (((x * g⁻¹ * x⁻¹ : G) : Q)) := by
    rw [hπ_apply, hπ_apply, inv_inv, ← mul_smul]
    rfl
  rw [hlhs', hrhs'] at heval'
  have hcoset' : ((x * g⁻¹ * x⁻¹ : G) : Q) = q₀ := by
    by_contra hne
    have h0 : (e₀ : Q → ℂ) (((x * g⁻¹ * x⁻¹ : G) : Q)) = 0 := by
      simp [e₀, hne]
    rw [h0] at heval'
    exact zero_ne_one heval'
  have hq' : ((x * g⁻¹ * x⁻¹ : G) : Q) = ((1 : G) : Q) := hcoset'
  rw [QuotientGroup.eq, mul_one] at hq'
  have hinv' : (x * g⁻¹ * x⁻¹)⁻¹ = x * g * x⁻¹ := by group
  rwa [hinv'] at hq'

/-- **Lemma `lem:dedekind-mixing`**: a finite group `G` is mixing if and only if it is Dedekind
(every subgroup of `G` is normal). -/
theorem isMixing_iff_isDedekindGroup (G : Type*) [Group G] [Finite G] :
    IsMixing G ↔ IsDedekindGroup G :=
  ⟨isDedekindGroup_of_isMixing, isMixing_of_isDedekindGroup⟩

/-! ### Concrete Dedekind and mixing group families -/

/-- Every commutative group is Dedekind. -/
theorem isDedekindGroup_of_commGroup (G : Type*) [CommGroup G] : IsDedekindGroup G :=
  fun _ => ⟨fun _ hn g => by simpa [mul_comm, mul_left_comm] using hn⟩

/-- Every commutative group is mixing. -/
theorem isMixing_of_commGroup (G : Type*) [CommGroup G] : IsMixing G :=
  isMixing_of_isDedekindGroup (isDedekindGroup_of_commGroup G)

/-- Every conjugate of `q` in `ℚ₈ = QuaternionGroup 2` equals `q` or `q ^ 3`. -/
private theorem quaternionGroup_two_conj_eq (x q : QuaternionGroup 2) :
    x * q * x⁻¹ = q ∨ x * q * x⁻¹ = q ^ (3 : ℕ) := by
  revert x q
  decide

/-- Every element `q` of `ℚ₈ = QuaternionGroup 2` satisfies `q ^ 4 = 1`. -/
private theorem quaternionGroup_two_pow_four (q : QuaternionGroup 2) :
    q ^ (4 : ℕ) = 1 := by
  revert q
  decide

/-- The quaternion group `ℚ₈ = QuaternionGroup 2` is a Hamiltonian (non-commutative Dedekind)
group. -/
theorem isDedekindGroup_quaternionGroup_two : IsDedekindGroup (QuaternionGroup 2) := by
  rw [isDedekindGroup_iff_zpowers_normal]
  intro q
  constructor
  intro h hh x
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  rcases quaternionGroup_two_conj_eq x q with h1 | h3
  · rw [← conj_zpow, h1]; exact Subgroup.zpow_mem_zpowers q k
  · rw [← conj_zpow, h3, ← zpow_natCast, ← zpow_mul]
    exact Subgroup.zpow_mem_zpowers q ((3 : ℤ) * k)

/-- `ℚ₈ = QuaternionGroup 2` is Hamiltonian and mixing. -/
theorem isHamiltonianGroup_quaternionGroup_two : IsHamiltonianGroup (QuaternionGroup 2) :=
  ⟨isDedekindGroup_quaternionGroup_two, fun h => by
    obtain ⟨a, b, hab⟩ := not_comm_quaternionGroup_two
    exact hab (h a b)⟩

/-- Any product `ℚ₈ × ℤ₂^t × D` with `D` a finite commutative group of odd order is Dedekind. -/
theorem isDedekindGroup_hamiltonian_product (t : ℕ) (D : Type*) [CommGroup D] [Fintype D]
    (hodd : Odd (Fintype.card D)) :
    IsDedekindGroup (QuaternionGroup 2 × (Fin t → Multiplicative (ZMod 2)) × D) := by
  rw [isDedekindGroup_iff_zpowers_normal]
  rintro ⟨q, v, d⟩
  constructor
  intro h hh ⟨qx, vx, dx⟩
  obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  rw [← conj_zpow]
  suffices h1 : (qx, vx, dx) * (q, v, d) * (qx, vx, dx)⁻¹ ∈ Subgroup.zpowers (q, v, d) from
    Subgroup.zpow_mem _ h1 r
  have hmul : (qx, vx, dx) * (q, v, d) * (qx, vx, dx)⁻¹ = (qx * q * qx⁻¹, v, d) := by
    ext
    · rfl
    · simp [mul_comm]
    · simp [mul_comm]
  rw [hmul]
  rcases quaternionGroup_two_conj_eq qx q with hq1 | hq3
  · rw [hq1]
    exact Subgroup.mem_zpowers (q, v, d)
  · -- Find `k : ℕ` with `k ≡ 3 (mod 4)` and `k ≡ 1 (mod |D|)` by CRT (since `|D|` is odd)
    have hcop : Nat.Coprime 4 (Fintype.card D) := by
      have h2 : Nat.Coprime 2 (Fintype.card D) := hodd.coprime_two_left
      simpa [show (4 : ℕ) = 2 * 2 by rfl] using h2.mul_left h2
    let k : ℕ := (Nat.chineseRemainder hcop 3 1).val
    have hk4 : k ≡ 3 [MOD 4] := (Nat.chineseRemainder hcop 3 1).property.1
    have hkD : k ≡ 1 [MOD Fintype.card D] := (Nat.chineseRemainder hcop 3 1).property.2
    have hkq : q ^ k = q ^ (3 : ℕ) := by
      have hmod : k % 4 = 3 := hk4
      have hdiv := (Nat.div_add_mod k 4).symm
      rw [hdiv, hmod, pow_add, pow_mul, quaternionGroup_two_pow_four, one_pow, one_mul]
    have hkv : v ^ k = v := by
      funext i
      have hk2 : k % 2 = 1 := by
        have hmod : k % 4 = 3 := hk4
        omega
      have hdiv := (Nat.div_add_mod k 2).symm
      have hv2 : (v i) ^ 2 = 1 := by
        change Multiplicative.ofAdd (2 • Multiplicative.toAdd (v i)) = 1
        have : (2 : ℕ) • Multiplicative.toAdd (v i) = 0 := by
          have h2 : ∀ z : ZMod 2, (2 : ℕ) • z = 0 := by decide
          exact h2 _
        rw [this]; rfl
      change (v i) ^ k = v i
      rw [hdiv, hk2, pow_add, pow_mul, hv2, one_pow, one_mul, pow_one]
    have hkd : d ^ k = d := by
      have hmod : k % Fintype.card D = 1 % Fintype.card D := hkD
      have hdiv := (Nat.div_add_mod k (Fintype.card D)).symm
      rw [hdiv, hmod, pow_add, pow_mul, pow_card_eq_one, one_pow, one_mul]
      by_cases hD1 : Fintype.card D = 1
      · exact Fintype.card_le_one_iff.mp hD1.le _ _
      · have hlt : 1 < Fintype.card D := by have := Fintype.card_pos (α := D); omega
        rw [Nat.mod_eq_of_lt hlt, pow_one]
    rw [hq3]
    refine Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast]
    ext
    · exact hkq
    · exact congrFun hkv _
    · exact hkd

/-- Every Dedekind `2`-group `ℚ₈ × ℤ₂^t` is mixing. -/
theorem isMixing_dedekind_two_group (t : ℕ) :
    IsMixing (QuaternionGroup 2 × (Fin t → Multiplicative (ZMod 2))) := by
  let e : (QuaternionGroup 2 × (Fin t → Multiplicative (ZMod 2))) ≃*
      (QuaternionGroup 2 × (Fin t → Multiplicative (ZMod 2)) × PUnit.{1}) :=
    { toFun := fun p => (p.1, p.2, PUnit.unit)
      invFun := fun p => (p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, PUnit.unit⟩ => rfl
      map_mul' := fun _ _ => rfl }
  have hD : IsDedekindGroup (QuaternionGroup 2 × (Fin t → Multiplicative (ZMod 2)) × PUnit.{1}) :=
    isDedekindGroup_hamiltonian_product t PUnit.{1} (by simp)
  apply isMixing_of_isDedekindGroup
  rw [isDedekindGroup_iff_zpowers_normal]
  intro g
  constructor
  intro h hh x
  have h1 : e (x * h * x⁻¹) ∈ Subgroup.zpowers (e g) := by
    rw [map_mul, map_mul, map_inv]
    exact (hD (Subgroup.zpowers (e g))).conj_mem (e h)
      (by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [map_zpow]⟩)
      (e x)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h1
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, e.injective ?_⟩
  rw [map_zpow, hk]

/-- The dihedral group `𝔻₃ ≅ S₃` is neither Dedekind nor mixing. -/
theorem not_isDedekindGroup_dihedralGroup_three :
    ¬ IsDedekindGroup (DihedralGroup 3) ∧ ¬ IsMixing (DihedralGroup 3) := by
  have hnotD : ¬ IsDedekindGroup (DihedralGroup 3) := by
    intro hD
    have hnorm := hD (Subgroup.zpowers (DihedralGroup.sr 0))
    have hmem : DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ ∈
        Subgroup.zpowers (DihedralGroup.sr 0) :=
      hnorm.conj_mem _ (Subgroup.mem_zpowers _) (DihedralGroup.r 1)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hsr2 : (DihedralGroup.sr (0 : ZMod 3)) ^ (2 : ℕ) = 1 := by decide
    have hpow : (DihedralGroup.sr (0 : ZMod 3)) ^ k = 1 ∨
        (DihedralGroup.sr (0 : ZMod 3)) ^ k = DihedralGroup.sr 0 := by
      have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
      rw [hdiv, zpow_add, zpow_mul, zpow_ofNat, hsr2, one_zpow, one_mul]
      have hmod0 : 0 ≤ k % 2 := Int.emod_nonneg k (by norm_num)
      have hmod2 : k % 2 < 2 := Int.emod_lt_of_pos k (by norm_num)
      interval_cases (k % 2)
      · left; simp
      · right; simp
    rcases hpow with h1 | h2
    · rw [h1] at hk
      exact (by decide : (1 : DihedralGroup 3) ≠
        DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹) hk
    · rw [h2] at hk
      exact (by decide : DihedralGroup.sr (0 : ZMod 3) ≠
        DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹) hk
  exact ⟨hnotD, fun hM => hnotD (isDedekindGroup_of_isMixing hM)⟩

/-! ### Source-discrepancy counterexamples for Definition `def:mixing` and Dedekind groups -/

/-- Counterexample to the literal wording of Definition `def:mixing` (requiring that for every
nontrivial irrep `ρ` and every non-identity `g ≠ 1`, `ρ(g)` has no eigenvalue `1`):
on the commutative Dedekind group `G = ℤ₂ × ℤ₂`, the nontrivial 1-dimensional unitary irrep
`ρ(a, b) = (-1)^a` satisfies `ρ(0, 1) = 1` for the non-identity element `(0, 1) ≠ 1`. -/
theorem counterexample_literal_mixing_def :
    let G := Multiplicative (ZMod 2 × ZMod 2)
    IsDedekindGroup G ∧ IsMixing G ∧
      ∃ (ρ : G →* Matrix (Fin 1) (Fin 1) ℂ) (g : G),
        (∀ x, ρ x ∈ Matrix.unitaryGroup (Fin 1) ℂ) ∧
        (∃ x, ρ x ≠ 1) ∧
        g ≠ 1 ∧
        ρ g *ᵥ (fun _ => (1 : ℂ)) = (fun _ => (1 : ℂ)) := by
  let G := Multiplicative (ZMod 2 × ZMod 2)
  refine ⟨isDedekindGroup_of_commGroup G, isMixing_of_commGroup G, ?_⟩
  let ρ : G →* Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun x =>
        if (Multiplicative.toAdd x).1 = 0 then 1 else -1
      map_one' := by simp
      map_mul' := fun x y => by
        rcases x with ⟨a₁, b₁⟩
        rcases y with ⟨a₂, b₂⟩
        change (if (a₁ + a₂ : ZMod 2) = 0 then (1 : Matrix (Fin 1) (Fin 1) ℂ) else -1) =
          (if a₁ = 0 then 1 else -1) * (if a₂ = 0 then 1 else -1)
        have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases h01 a₁ with rfl | rfl <;> rcases h01 a₂ with rfl | rfl
        · simp
        · simp [h10]
        · simp [h10]
        · simp [h11, h10] }
  refine ⟨ρ, Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)), ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs
    · exact one_mem _
    · rw [Matrix.mem_unitaryGroup_iff']; simp
  · refine ⟨Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)), ?_⟩
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [ρ] at h0
    norm_num at h0
  · intro h
    have h2 := congrArg (fun z => (Multiplicative.toAdd z).2) h
    simp at h2
  · simp [ρ]

/-- Counterexample to the literal wording of the Dedekind group definition in Section 1.1
(which lists only `ℚ₈ × ℤ₂^t × D`, the Hamiltonian groups, omitting commutative Dedekind groups):
`G = ℤ₂` is Dedekind and mixing, yet cannot be isomorphic to `ℚ₈ × ℤ₂^t × D` for any `t` and `D`
because `|ℚ₈| = 8` divides the cardinality of any such product. -/
theorem counterexample_literal_dedekind_def :
    IsDedekindGroup (Multiplicative (ZMod 2)) ∧ IsMixing (Multiplicative (ZMod 2)) ∧
      ∀ (t : ℕ) (D : Type) [CommGroup D] [Fintype D],
        IsEmpty (Multiplicative (ZMod 2) ≃*
          (QuaternionGroup 2 × (Fin t → Multiplicative (ZMod 2)) × D)) := by
  refine ⟨isDedekindGroup_of_commGroup _, isMixing_of_commGroup _, fun t D _ _ => ⟨fun e => ?_⟩⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_multiplicative, ZMod.card, Fintype.card_prod, QuaternionGroup.card,
    Fintype.card_fun, Fintype.card_fin] at hcard
  have hpos : 0 < 2 ^ t * Fintype.card D := Nat.mul_pos (by positivity) Fintype.card_pos
  have hge : 8 ≤ 8 * (2 ^ t * Fintype.card D) := Nat.le_mul_of_pos_right 8 hpos
  omega

end Papers.arxiv_2506_01832
