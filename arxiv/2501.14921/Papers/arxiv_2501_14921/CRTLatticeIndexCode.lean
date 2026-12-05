module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana G. F. Souza, Sueli I. R. Costa,
   "Achieving uniform side information gain with multilevel lattice codes over the ring of
   integers", arXiv:2501.14921 (v1), https://arxiv.org/abs/2501.14921. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Papers.arxiv_2501_14921.Preliminaries

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Chinese Remainder Theorem Lattice Index Coding and Side Information Gain Bounds

This module formalizes under standard Lean axioms Section IV of Juliana G. F. Souza and
Sueli I. R. Costa, *"Achieving uniform side information gain with multilevel lattice codes over the
ring of integers"* (`arXiv:2501.14921v1`):
1. **Quotient-lattice formulation of Construction $\pi_A$, cardinality, rank, and freeness**:
   the additive equivalences `constructionAQuotientEquiv` and `constructionPiAQuotientEquiv`
   identifying each quotient lattice $\Lambda_A(\mathcal{C}) / q\mathbb{Z}^n$ with the linear code
   $\mathcal{C} \le \mathbb{Z}_q^n$, the Chinese Remainder Theorem quotient-lattice isomorphism
   `crtQuotientEquiv` ($\Psi : \prod_{j=1}^r \Lambda_j / p_j\mathbb{Z}^n \simeq_+
   \Lambda / q\mathbb{Z}^n$, eq. (5)), the prime-modulus cardinality
   formulas $|\mathcal{C}_j| = p_j^{k_j}$ and $|\mathcal{C}| = \prod_{j=1}^r p_j^{k_j}$, the minimum
   generator count `codeMinGenRank` satisfying $\mathrm{rank}(\mathcal{C}) = \max_j k_j$, and
   freeness over $\mathbb{Z}_q$ (`crtCodeBasisOfSameFinrank`, `free_crtCode_of_same_finrank`,
   `free_crtCode_iff_same_finrank`, `nonempty_basis_crtCode_iff_same_finrank`,
   `card_crtCode_eq_pow_iff_same_finrank`).
2. **Message rates, subcode lattices, covolume ratio, and minimum distance bounds**:
   the $j$-th message rate `crtMessageRate` ($R_j = \frac{1}{n}\log_2 |\mathcal{C}_j| =
   \log_2(p_j^{k_j / n})$), the partial product modulus `subProdMod` ($p_S = \prod_{j \in S} p_j$),
   the CRT-weighted sum characterization
   $\Lambda_{S^c} = (\sum_{j \in S^c} x_j m_j \Lambda_j) + q\mathbb{Z}^n$
   (`crtSubcodeLattice_eq_weighted_sum_sup_smul`), the subcode identity
   $p_S \cdot \mathcal{C} = \mathcal{C}_{S, 0}$ (`smul_subProdMod_crtCode_eq_crtSubcodeZero`), the
   sublattice sandwich $p_S \Lambda \le \Lambda_{S^c} \le \Lambda$, the covolume identity
   $\mathrm{vol}(\Lambda_{S^c}) = (\prod_{j \in S} p_j^{k_j}) \mathrm{vol}(\Lambda)$ and minimum
   distance bounds $d_0 \le d_S \le (\prod_{j \in S} p_j) d_0$, and the full-rank
   $k = n$ specialization $\Lambda = \mathbb{Z}^n$ and $\Lambda_{S^c} = p_S \mathbb{Z}^n$.
   (See `Papers.arxiv_2501_14921.SourceErrata` for formal counterexamples to three intermediate
   notational/proof slips in Section IV of `arXiv:2501.14921v1` repaired here.)
3. **Side-information rate and upper bounds on side-information gain**:
   the CRT side-information rate `crtSideInfoRate` ($R_S = R - \sum_{j \in S^c} R_j =
   \frac{1}{n}\log_2(\mathrm{vol}(\Lambda_{S^c}) / \mathrm{vol}(\Lambda))$) and total rate
   `crtTotalRate` ($R = \frac{1}{n}\log_2 |\Lambda / q\mathbb{Z}^n|$), the side-information gains
   `crtSideInfoGain` and `crtOverallSideInfoGain`, the centre-density upper bound
   $\Gamma(\mathcal{C}) \le 20 \log_{10} 2$ when $\delta(\Lambda) \ge \delta(\Lambda_{S^c})$, and
   the same-rank upper bound $\Gamma(\mathcal{C}) \le \frac{n}{k} \cdot 20 \log_{10} 2$
   (eq. (6)).

## Main declarations
- Section IV.A (quotient isomorphism, cardinality, rank, freeness):
  `constructionAQuotientEquiv`, `constructionPiAQuotientEquiv`,
  `card_quotient_constructionALattice`, `crtQuotientEquiv`,
  `crtQuotientEquiv_mk`, `sum_crtBezoutCoeff_mul_crtMultiplier_coe_mem_constructionPiALattice`,
  `crtQuotientEquiv_mk_coe`, `pairwise_coprime_of_prime_injective`,
  `card_component_code_eq_pow_finrank`, `card_crtCode_eq_prod_pow_finrank`,
  `codeMinGenRank`, `codeMinGenRank_crtCode`, `crtCodeBasisOfSameFinrank`,
  `free_crtCode_of_same_finrank`, `card_crtCode_eq_pow_iff_same_finrank`,
  `nonempty_basis_crtCode_iff_same_finrank`, `free_crtCode_iff_same_finrank`.
- Section IV.A (message rates, subcodes, covolume and distance bounds):
  `crtMessageRate`, `crtMessageRate_eq_logb_quotient`, `crtMessageRate_eq_logb_rpow`,
  `subProdMod`, `crtSubcodeLatticeQuotientEquiv`, `crtSubcodeLattice_eq_weighted_sum_sup_smul`,
  `smul_subProdMod_crtCode_eq_crtSubcodeZero`,
  `smul_subProdMod_constructionPiALattice_le_crtSubcodeLattice`,
  `covolume_crtSubcodeLattice`, `covolume_crtSubcodeLattice_eq_prod_mul_covolume`,
  `covolume_crtSubcodeLattice_prime`, `covolume_crtSubcodeLattice_div_covolume_prime`,
  `crtMinDist`, `crtSubcodeMinDist`, `crtSubcodeMinDist_eq_min_codeMinDist`,
  `crtMinDist_le_crtSubcodeMinDist`, `crtSubcodeMinDist_le_subProdMod_mul_crtMinDist`,
  `crtMinDist_le_and_crtSubcodeMinDist_le`, `crtCode_top`, `constructionPiALattice_top`,
  `crtSubcodeLattice_top_eq_smul_stdEuclideanLattice`.
- Section IV.B (side-information rate and gain bounds):
  `crtSideInfoRate`, `crtTotalRate`, `crtTotalRate_eq_logb_card_crtCode`,
  `crtTotalRate_eq_logb_card_quotient`, `crtSideInfoRate_eq_sub_compl`,
  `crtSideInfoRate_eq_logb_covolume_div`, `crtSideInfoGain`, `crtOverallSideInfoGain`,
  `crtSubcodeMinDist_div_crtMinDist_pow_le_covolume_div`,
  `logb_two_crtSubcodeMinDist_div_le_crtSideInfoRate`,
  `crtSideInfoGain_le_of_centerDensity_le`, `crtOverallSideInfoGain_le_of_centerDensity_le`,
  `crtSideInfoRate_same_rank`, `logb_ten_crtSubcodeMinDist_div_le`,
  `crtSideInfoGain_le_same_rank`, `crtOverallSideInfoGain_le_same_rank`,
  `nonvacuity_crtOverallSideInfoGain_same_rank`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2501.14921v1`), Section IV
(lines 308–406): equation (5), Proposition 1,
Remark 1, and equation (6).

## Source discrepancy notes
None in the main statements of this module; three minor intermediate Section IV notational/proof
slips repaired here are recorded in `Papers/arxiv_2501_14921/README.md` (`## Formalization Notes`)
and witnessed in `Papers.arxiv_2501_14921.SourceErrata`.
-/

public section
noncomputable section

namespace Papers.arxiv_2501_14921
open EuclideanGeometry Function MeasureTheory Metric Module Set Submodule
open scoped BigOperators Pointwise RealInnerProductSpace Topology

private theorem nontrivial_euclideanSpace_of_pos' {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h; simp at h0⟩

/-- Discrete topology on `constructionPiALattice p C`. -/
instance instDiscreteTopologyConstructionPiALattice {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    DiscreteTopology (constructionPiALattice p C) := by
  rw [constructionPiALattice_def]; infer_instance
/-- For nonzero moduli $p_j$, `constructionPiALattice p C` is a full-rank $\mathbb{Z}$-lattice. -/
instance instIsZLatticeConstructionPiALattice {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    IsZLattice ℝ (constructionPiALattice p C) := by
  refine ⟨?_⟩; rw [constructionPiALattice_def]; exact IsZLattice.span_top
/-- Discrete topology on `crtSubcodeLattice p C S`. -/
instance instDiscreteTopologyCrtSubcodeLattice {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    DiscreteTopology (crtSubcodeLattice p C S) := by
  rw [crtSubcodeLattice_def]; infer_instance
/-- For nonzero moduli $p_j$, `crtSubcodeLattice p C S` is a full-rank $\mathbb{Z}$-lattice. -/
instance instIsZLatticeCrtSubcodeLattice {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    IsZLattice ℝ (crtSubcodeLattice p C S) := by
  refine ⟨?_⟩; rw [crtSubcodeLattice_def]; exact IsZLattice.span_top

/-! ### Section IV.A: Quotient-lattice formulation of $\Psi$, cardinality, rank, and freeness -/
section QuotientAndRank
/-- Taking the coordinatewise floor of `intToEuclidean z` recovers $z \in \mathbb{Z}^n$. -/
private theorem floor_intToEuclidean {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    ⌊intToEuclidean z i⌋ = z i := by rw [intToEuclidean_apply, Int.floor_intCast]
/-- Every point $x \in \Lambda$ with $\Lambda = \Lambda_A(\mathcal{C})$ has coordinatewise integer
floors reducing modulo $q$ to a codeword in $\mathcal{C}$. -/
private theorem floor_mod_mem_of_mem_lattice {q n : ℕ} {C : Submodule (ZMod q) (Fin n → ZMod q)}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hΛ : Λ = constructionALattice C)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Λ) : (fun i : Fin n ↦ (⌊x i⌋ : ZMod q)) ∈ C := by
  rw [hΛ] at hx; obtain ⟨z, hzC, rfl⟩ := mem_constructionALattice_iff.mp hx
  simpa only [floor_intToEuclidean] using hzC
/-- Additive homomorphism reducing a lattice point in $\Lambda = \Lambda_A(\mathcal{C})$ modulo $q$
into $\mathcal{C}$. -/
private def latticeToCodeOfEq {q n : ℕ} (C : Submodule (ZMod q) (Fin n → ZMod q))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hΛ : Λ = constructionALattice C) : Λ →+ C where
  toFun x := ⟨fun i ↦ (⌊x.1 i⌋ : ZMod q), floor_mod_mem_of_mem_lattice hΛ x.2⟩
  map_zero' := by ext i; simp
  map_add' x y := by
    have hx' : x.1 ∈ constructionALattice C := hΛ ▸ x.2
    have hy' : y.1 ∈ constructionALattice C := hΛ ▸ y.2
    obtain ⟨zx, _, hzx⟩ := mem_constructionALattice_iff.mp hx'
    obtain ⟨zy, _, hzy⟩ := mem_constructionALattice_iff.mp hy'; ext i
    have hxy : (x + y).1 = intToEuclidean (zx + zy) := by
      change x.1 + y.1 = intToEuclidean (zx + zy); rw [map_add, hzx, hzy]
    change (⌊(x + y).1 i⌋ : ZMod q) = (⌊x.1 i⌋ : ZMod q) + (⌊y.1 i⌋ : ZMod q)
    rw [hxy, ← hzx, ← hzy, floor_intToEuclidean, floor_intToEuclidean, floor_intToEuclidean,
      Pi.add_apply, Int.cast_add]
/-- Additive homomorphism reducing a Construction A lattice point modulo $q$ into $\mathcal{C}$. -/
def constructionALatticeToCode {q n : ℕ} (C : Submodule (ZMod q) (Fin n → ZMod q)) :
    constructionALattice C →+ C := latticeToCodeOfEq C (constructionALattice C) rfl
/-- Evaluating `constructionALatticeToCode C` on `intToEuclidean z` reduces $z$ modulo $q$. -/
@[simp, grind =] theorem constructionALatticeToCode_intToEuclidean {q n : ℕ}
    (C : Submodule (ZMod q) (Fin n → ZMod q)) (z : Fin n → ℤ)
    (hz : intToEuclidean z ∈ constructionALattice C) :
    (constructionALatticeToCode C ⟨intToEuclidean z, hz⟩ : Fin n → ZMod q) =
      fun i ↦ (z i : ZMod q) := by
  ext i; change (⌊intToEuclidean z i⌋ : ZMod q) = (z i : ZMod q); rw [floor_intToEuclidean]
/-- The scaled integer lattice $q\mathbb{Z}^n$ lies in the kernel of `latticeToCodeOfEq`. -/
private theorem smul_stdEuclideanLattice_le_ker_latticeToCodeOfEq {q n : ℕ}
    (C : Submodule (ZMod q) (Fin n → ZMod q))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hΛ : Λ = constructionALattice C) :
    ((q : ℝ) • stdEuclideanLattice n).submoduleOf Λ ≤
      LinearMap.ker (latticeToCodeOfEq C Λ hΛ).toIntLinearMap := by
  intro x hx; obtain ⟨w, hw⟩ := mem_smul_stdEuclideanLattice_iff.mp (hx : x.1 ∈ _)
  change latticeToCodeOfEq C Λ hΛ x = 0; ext i; change (⌊x.1 i⌋ : ZMod q) = 0
  rw [hw, floor_intToEuclidean, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
/-- Helper quotient equivalence $\Lambda / q\mathbb{Z}^n \simeq_+ \mathcal{C}$ for any lattice
$\Lambda = \Lambda_A(\mathcal{C})$. -/
private noncomputable def latticeQuotientEquivOfEq {q n : ℕ} [NeZero q]
    (C : Submodule (ZMod q) (Fin n → ZMod q))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hΛ : Λ = constructionALattice C) :
    (Λ ⧸ ((q : ℝ) • stdEuclideanLattice n).submoduleOf Λ) ≃+ C where
  toFun := Submodule.liftQ (((q : ℝ) • stdEuclideanLattice n).submoduleOf Λ)
    (latticeToCodeOfEq C Λ hΛ).toIntLinearMap
    (smul_stdEuclideanLattice_le_ker_latticeToCodeOfEq C Λ hΛ)
  invFun c := Submodule.Quotient.mk ⟨intToEuclidean (stdInclusion c.1), by
    rw [hΛ, intToEuclidean_mem_constructionALattice_iff]
    have hmem : (fun i : Fin n ↦ (stdInclusion c.1 i : ZMod q)) = c.1 := by
      ext i; simp [stdInclusion_apply]
    rw [hmem]; exact c.2⟩
  left_inv qx := by
    refine Submodule.Quotient.induction_on _ qx fun ⟨x, hx⟩ ↦ ?_
    rw [Submodule.liftQ_apply, Submodule.Quotient.eq]
    have hx' : x ∈ constructionALattice C := hΛ ▸ hx
    obtain ⟨z, _, hzx⟩ := mem_constructionALattice_iff.mp hx'
    change intToEuclidean (stdInclusion (latticeToCodeOfEq C Λ hΛ ⟨x, hx⟩).1) - x ∈
      (q : ℝ) • stdEuclideanLattice n
    subst hzx
    have hcode : (latticeToCodeOfEq C Λ hΛ ⟨intToEuclidean z, hx⟩).1 = fun i ↦ (z i : ZMod q) := by
      ext i; change (⌊intToEuclidean z i⌋ : ZMod q) = (z i : ZMod q); rw [floor_intToEuclidean]
    rw [hcode, ← map_sub, mem_smul_stdEuclideanLattice_iff]
    refine ⟨fun i ↦ -(z i / (q : ℤ)), ?_⟩; congr 1; ext i
    have hval : (((z i : ZMod q).val : ℕ) : ℤ) = z i % (q : ℤ) := ZMod.val_intCast (z i)
    have hdiv := Int.emod_add_mul_ediv (z i) (q : ℤ)
    rw [Pi.sub_apply, stdInclusion_apply]; dsimp; linarith
  right_inv c := by
    ext i; change (⌊intToEuclidean (stdInclusion c.1) i⌋ : ZMod q) = c.1 i
    rw [floor_intToEuclidean, stdInclusion_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  map_add' x y := map_add _ x y
/-- Canonical additive isomorphism $\Lambda_A(\mathcal{C}) / q\mathbb{Z}^n \simeq_+ \mathcal{C}$
between the Construction A quotient lattice and the underlying linear code $\mathcal{C}$. -/
noncomputable def constructionAQuotientEquiv {q n : ℕ} [NeZero q]
    (C : Submodule (ZMod q) (Fin n → ZMod q)) :
    (constructionALattice C ⧸
      ((q : ℝ) • stdEuclideanLattice n).submoduleOf (constructionALattice C)) ≃+ C :=
  latticeQuotientEquivOfEq C (constructionALattice C) rfl
/-- Action of `constructionAQuotientEquiv` on a quotient class represented by `intToEuclidean z`. -/
@[simp, grind =] theorem constructionAQuotientEquiv_mk_intToEuclidean {q n : ℕ} [NeZero q]
    (C : Submodule (ZMod q) (Fin n → ZMod q)) (z : Fin n → ℤ)
    (hz : intToEuclidean z ∈ constructionALattice C) :
    (constructionAQuotientEquiv C (Submodule.Quotient.mk ⟨intToEuclidean z, hz⟩) :
      Fin n → ZMod q) = fun i ↦ (z i : ZMod q) := by
  ext i; change (⌊intToEuclidean z i⌋ : ZMod q) = (z i : ZMod q); rw [floor_intToEuclidean]
/-- Canonical additive isomorphism $\Lambda_{\pi_A}(\mathcal{C}) / q\mathbb{Z}^n \simeq_+
\mathcal{C}$ between the Construction $\pi_A$ quotient lattice and `crtCode p C`. -/
noncomputable def constructionPiAQuotientEquiv {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    (constructionPiALattice p C ⧸
      ((prodMod p : ℝ) • stdEuclideanLattice n).submoduleOf
        (constructionPiALattice p C)) ≃+ crtCode p C :=
  latticeQuotientEquivOfEq (crtCode p C) (constructionPiALattice p C)
    (constructionPiALattice_def p C)
/-- Action of `constructionPiAQuotientEquiv` on a class represented by `intToEuclidean z`. -/
@[simp, grind =] theorem constructionPiAQuotientEquiv_mk_intToEuclidean {r n : ℕ}
    (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (z : Fin n → ℤ)
    (hz : intToEuclidean z ∈ constructionPiALattice p C) :
    (constructionPiAQuotientEquiv p C (Submodule.Quotient.mk ⟨intToEuclidean z, hz⟩) :
      Fin n → ZMod (prodMod p)) = fun i ↦ (z i : ZMod (prodMod p)) := by
  ext i; change (⌊intToEuclidean z i⌋ : ZMod (prodMod p)) = (z i : ZMod (prodMod p))
  rw [floor_intToEuclidean]
/-- Cardinality of the Construction A quotient lattice:
$|\Lambda_A(\mathcal{C}) / q\mathbb{Z}^n| = |\mathcal{C}|$. -/
theorem card_quotient_constructionALattice {q n : ℕ} [NeZero q]
    (C : Submodule (ZMod q) (Fin n → ZMod q)) :
    Nat.card (constructionALattice C ⧸
      ((q : ℝ) • stdEuclideanLattice n).submoduleOf (constructionALattice C)) =
      Nat.card C := Nat.card_congr (constructionAQuotientEquiv C).toEquiv
/-- Cardinality of the Construction $\pi_A$ quotient lattice:
$|\Lambda_{\pi_A}(\mathcal{C}) / q\mathbb{Z}^n| = |\mathcal{C}| = \prod_{j=1}^r |\mathcal{C}_j|$. -/
theorem card_quotient_constructionPiALattice {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    Nat.card (constructionPiALattice p C ⧸
      ((prodMod p : ℝ) • stdEuclideanLattice n).submoduleOf
        (constructionPiALattice p C)) = ∏ j : Fin r, Nat.card (C j) := by
  rw [Nat.card_congr (constructionPiAQuotientEquiv p C).toEquiv, card_crtCode hp C]
/-- Internal exposed copy of `crtCodeEquiv` with transparent `toFun` for quotient-map proofs. -/
private def crtCodeAddEquiv {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    (∀ j : Fin r, C j) ≃+ crtCode p C where
  toFun w := ⟨crtReconstruct p (fun j ↦ (w j : Fin n → ZMod (p j))),
    (crtReconstruct_mem_crtCode_iff hp).mpr fun j ↦ (w j).2⟩
  invFun x j := ⟨crtProj p n x.1 j, mem_crtCode_iff.mp x.2 j⟩
  left_inv w := by
    ext j i
    exact congrFun (congrFun (crtProj_crtReconstruct hp (fun j ↦ (w j : Fin n → ZMod (p j)))) j) i
  right_inv x := Subtype.ext (crtReconstruct_crtProj hp x.1)
  map_add' _ _ := Subtype.ext (crtReconstruct_add hp _ _)
/-- Quotient-lattice Chinese Remainder Theorem isomorphism
$\Psi : \prod_{j=1}^r (\Lambda_j / p_j\mathbb{Z}^n) \simeq_+ \Lambda / q\mathbb{Z}^n$. -/
noncomputable def crtQuotientEquiv {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    (∀ j : Fin r,
      constructionALattice (C j) ⧸
        ((p j : ℝ) • stdEuclideanLattice n).submoduleOf (constructionALattice (C j))) ≃+
    (constructionPiALattice p C ⧸
      ((prodMod p : ℝ) • stdEuclideanLattice n).submoduleOf
        (constructionPiALattice p C)) :=
  (AddEquiv.piCongrRight fun j ↦ constructionAQuotientEquiv (C j)).trans
    ((crtCodeAddEquiv hp C).trans (constructionPiAQuotientEquiv p C).symm)
/-- In $\mathbb{Z}_q$, multiplying the $j$-th CRT cofactor $m_j = q / p_j$ by the canonical rest
$((a \bmod p_j).\mathrm{val} : \mathbb{Z}_q)$ agrees with multiplying $m_j$ by $(a : \mathbb{Z}_q)$.
-/
theorem crtMultiplier_mul_val_intCast_eq {r : ℕ} (p : Fin r → ℕ) (j : Fin r)
    [NeZero (p j)] (a : ℤ) :
    (crtMultiplier p j : ZMod (prodMod p)) * (((a : ZMod (p j)).val : ℕ) : ZMod (prodMod p)) =
      (crtMultiplier p j : ZMod (prodMod p)) * (a : ZMod (prodMod p)) := by
  have hval : (((a : ZMod (p j)).val : ℕ) : ℤ) = a % (p j : ℤ) := ZMod.val_intCast a
  have hdiv : a % (p j : ℤ) + (p j : ℤ) * (a / (p j : ℤ)) = a := Int.emod_add_mul_ediv a (p j : ℤ)
  have hcast := congrArg (Int.cast : ℤ → ZMod (prodMod p)) hdiv
  rw [← hval, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hcast
  calc (crtMultiplier p j : ZMod (prodMod p)) * (((a : ZMod (p j)).val : ℕ) : ZMod (prodMod p))
      = (crtMultiplier p j : ZMod (prodMod p)) * (((a : ZMod (p j)).val : ℕ) : ZMod (prodMod p)) +
          ((p j * crtMultiplier p j : ℕ) : ZMod (prodMod p)) *
            ((a / (p j : ℤ) : ℤ) : ZMod (prodMod p)) := by
        rw [mul_crtMultiplier, ZMod.natCast_self, zero_mul, add_zero]
    _ = (crtMultiplier p j : ZMod (prodMod p)) *
          ((((a : ZMod (p j)).val : ℕ) : ZMod (prodMod p)) +
            (p j : ZMod (prodMod p)) * ((a / (p j : ℤ) : ℤ) : ZMod (prodMod p))) := by
        push_cast; ring
    _ = (crtMultiplier p j : ZMod (prodMod p)) * (a : ZMod (prodMod p)) := by rw [hcast]
/-- For integer lifts $z_j \in \mathbb{Z}^n$ of lattice points in $\Lambda_j$, the Bézout-CRT
combination $\sum_{j=1}^r x_j m_j z_j$ belongs to $\Lambda = \Lambda_{\pi_A}(\mathcal{C})$. -/
theorem sum_crtBezoutCoeff_mul_crtMultiplier_mem_constructionPiALattice {r n : ℕ}
    {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)] (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (z : Fin r → Fin n → ℤ)
    (hz : ∀ j : Fin r, intToEuclidean (z j) ∈ constructionALattice (C j)) :
    intToEuclidean (fun i ↦ ∑ j : Fin r, crtBezoutCoeff p j * (crtMultiplier p j : ℤ) * z j i) ∈
      constructionPiALattice p C := by
  rw [constructionPiALattice_def, intToEuclidean_mem_constructionALattice_iff]
  have heq : (fun i : Fin n ↦
      ((∑ j : Fin r, crtBezoutCoeff p j * (crtMultiplier p j : ℤ) * z j i : ℤ) :
        ZMod (prodMod p))) = crtReconstruct p (fun j i ↦ (z j i : ZMod (p j))) := by
    ext i; simp only [crtReconstruct_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      mul_assoc, crtMultiplier_mul_val_intCast_eq]
  rw [heq, crtReconstruct_mem_crtCode_iff hp]
  exact fun j ↦ (intToEuclidean_mem_constructionALattice_iff (z j)).mp (hz j)
/-- Explicit formula for the quotient-lattice CRT isomorphism $\Psi$: on classes represented by
$w_j = \mathrm{intToEuclidean}(z_j) \in \Lambda_j$, $\Psi(w_1, \dots, w_r)$ is the class of
$\sum_{j=1}^r x_j m_j w_j \bmod q\mathbb{Z}^n$. -/
theorem crtQuotientEquiv_mk {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (z : Fin r → Fin n → ℤ)
    (hz : ∀ j : Fin r, intToEuclidean (z j) ∈ constructionALattice (C j)) :
    crtQuotientEquiv hp C (fun j ↦ Submodule.Quotient.mk ⟨intToEuclidean (z j), hz j⟩) =
      Submodule.Quotient.mk
        ⟨intToEuclidean
          (fun i ↦ ∑ j : Fin r, crtBezoutCoeff p j * (crtMultiplier p j : ℤ) * z j i),
          sum_crtBezoutCoeff_mul_crtMultiplier_mem_constructionPiALattice hp C z hz⟩ := by
  apply (constructionPiAQuotientEquiv p C).injective; ext i
  rw [crtQuotientEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply, constructionPiAQuotientEquiv_mk_intToEuclidean]
  change crtReconstruct p
    (fun j ↦ (constructionAQuotientEquiv (C j)
      (Submodule.Quotient.mk ⟨intToEuclidean (z j), hz j⟩) : Fin n → ZMod (p j))) i =
    ((∑ j : Fin r, crtBezoutCoeff p j * (crtMultiplier p j : ℤ) * z j i : ℤ) : ZMod (prodMod p))
  have hfun : (fun j : Fin r ↦
      (constructionAQuotientEquiv (C j)
        (Submodule.Quotient.mk ⟨intToEuclidean (z j), hz j⟩) : Fin n → ZMod (p j))) =
      fun j i ↦ (z j i : ZMod (p j)) := by
    ext j m; exact congrFun (constructionAQuotientEquiv_mk_intToEuclidean (C j) (z j) (hz j)) m
  rw [hfun]; simp only [crtReconstruct_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    mul_assoc, crtMultiplier_mul_val_intCast_eq]
private theorem exists_crtLift_sum_eq {r n : ℕ} {p : Fin r → ℕ}
    {C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))}
    (w : ∀ j : Fin r, constructionALattice (C j)) : ∃ z : Fin r → Fin n → ℤ,
    (∀ j : Fin r, intToEuclidean (z j) ∈ constructionALattice (C j)) ∧
    (∀ j : Fin r, intToEuclidean (z j) = (w j : EuclideanSpace ℝ (Fin n))) ∧
    (∑ j : Fin r, ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) •
      (w j : EuclideanSpace ℝ (Fin n))) = intToEuclidean
        (fun i ↦ ∑ j : Fin r, crtBezoutCoeff p j * (crtMultiplier p j : ℤ) * z j i) := by
  have hz_ex : ∀ j : Fin r, ∃ z : Fin n → ℤ,
      intToEuclidean z ∈ constructionALattice (C j) ∧
        intToEuclidean z = (w j : EuclideanSpace ℝ (Fin n)) := fun j ↦ by
    obtain ⟨z, _, hzw⟩ := mem_constructionALattice_iff.mp (w j).2
    exact ⟨z, hzw.symm ▸ (w j).2, hzw⟩
  choose z hz hzw using hz_ex
  refine ⟨z, hz, hzw, ?_⟩
  ext i; simp only [← hzw, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, intToEuclidean_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_assoc]
/-- For lattice points $w_j \in \Lambda_j$, $\sum_j x_j m_j w_j \in \Lambda_{\pi_A}(\mathcal{C})$.
-/
theorem sum_crtBezoutCoeff_mul_crtMultiplier_coe_mem_constructionPiALattice {r n : ℕ}
    {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)] (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (w : ∀ j : Fin r, constructionALattice (C j)) :
    (∑ j : Fin r, ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) •
      (w j : EuclideanSpace ℝ (Fin n))) ∈ constructionPiALattice p C := by
  obtain ⟨z, hz, _, hsum⟩ := exists_crtLift_sum_eq w
  rw [hsum]; exact sum_crtBezoutCoeff_mul_crtMultiplier_mem_constructionPiALattice hp C z hz
/-- Direct quotient formula for `crtQuotientEquiv` on arbitrary elements $w_j \in \Lambda_j$:
$\Psi((w_j \bmod p_j\mathbb{Z}^n)_j) = (\sum_j x_j m_j w_j) \bmod q\mathbb{Z}^n$. -/
theorem crtQuotientEquiv_mk_coe {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (w : ∀ j : Fin r, constructionALattice (C j)) :
    crtQuotientEquiv hp C (fun j ↦ Submodule.Quotient.mk (w j)) =
      Submodule.Quotient.mk
        ⟨∑ j : Fin r, ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) •
          (w j : EuclideanSpace ℝ (Fin n)),
          sum_crtBezoutCoeff_mul_crtMultiplier_coe_mem_constructionPiALattice hp C w⟩ := by
  obtain ⟨z, hz, hzw, hsum⟩ := exists_crtLift_sum_eq w
  have hw_eq : (fun j : Fin r ↦ Submodule.Quotient.mk (w j)) = fun j : Fin r ↦
      (Submodule.Quotient.mk ⟨intToEuclidean (z j), hz j⟩ : constructionALattice (C j) ⧸
        ((p j : ℝ) • stdEuclideanLattice n).submoduleOf (constructionALattice (C j))) := by
    funext j; congr 1; exact Subtype.ext (hzw j).symm
  rw [hw_eq, crtQuotientEquiv_mk hp C z hz]; congr 1; exact Subtype.ext hsum.symm
/-- Distinct prime moduli $p_1, \dots, p_r$ are pairwise coprime. -/
theorem pairwise_coprime_of_prime_injective {r : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) (hinj : Function.Injective p) :
    Pairwise (Nat.Coprime on p) :=
  fun _ _ hij ↦ (Nat.coprime_primes (hp _) (hp _)).mpr fun h ↦ hij (hinj h)
/-- Every prime modulus $p_j$ is nonzero. -/
theorem neZero_of_prime {r : ℕ} {p : Fin r → ℕ} (hp : ∀ j : Fin r, Nat.Prime (p j))
    (j : Fin r) : NeZero (p j) := ⟨(hp j).ne_zero⟩
/-- For a prime modulus $p_j$, the cardinality of a linear code
$\mathcal{C}_j \le \mathbb{Z}_{p_j}^n$ is $p_j^{k_j}$, where
$k_j = \mathrm{finrank}_{\mathbb{Z}_{p_j}}(\mathcal{C}_j)$. -/
theorem card_component_code_eq_pow_finrank {q n : ℕ} (hq : Nat.Prime q)
    (D : Submodule (ZMod q) (Fin n → ZMod q)) :
    Nat.card D = q ^ Module.finrank (ZMod q) D := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  simpa [ZMod.card q] using (Module.natCard_eq_pow_finrank (K := ZMod q) (V := D))
/-- For distinct primes $p_1, \dots, p_r$, the cardinality of the CRT combined code $\mathcal{C}$
is $\prod_{j=1}^r p_j^{k_j}$, where $k_j = \mathrm{finrank}_{\mathbb{Z}_{p_j}}(\mathcal{C}_j)$. -/
theorem card_crtCode_eq_prod_pow_finrank {r n : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) (hinj : Function.Injective p)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    Nat.card (crtCode p C) = ∏ j : Fin r, (p j) ^ Module.finrank (ZMod (p j)) (C j) := by
  have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
  rw [card_crtCode (pairwise_coprime_of_prime_injective hp hinj) C]
  exact Finset.prod_congr rfl fun j _ ↦ card_component_code_eq_pow_finrank (hp j) (C j)
/-- The minimum number of generators $\mathrm{rank}(\mathcal{D})$ of a linear code
$\mathcal{D} \le \mathbb{Z}_q^n$ as a $\mathbb{Z}_q$-submodule. -/
noncomputable def codeMinGenRank {q n : ℕ} (D : Submodule (ZMod q) (Fin n → ZMod q)) : ℕ :=
  sInf {k : ℕ | ∃ f : Fin k → Fin n → ZMod q, Submodule.span (ZMod q) (Set.range f) = D}
/-- Definitional unfolding of `codeMinGenRank`. -/
theorem codeMinGenRank_def {q n : ℕ} (D : Submodule (ZMod q) (Fin n → ZMod q)) :
    codeMinGenRank D =
      sInf {k : ℕ | ∃ f : Fin k → Fin n → ZMod q, Submodule.span (ZMod q) (Set.range f) = D} := by
  rfl
/-- If $k$ vectors span $\mathcal{D}$ over $\mathbb{Z}_q$, then
$\mathrm{codeMinGenRank}(\mathcal{D}) \le k$. -/
theorem codeMinGenRank_le_of_span_eq {q n k : ℕ} {D : Submodule (ZMod q) (Fin n → ZMod q)}
    (f : Fin k → Fin n → ZMod q) (hf : Submodule.span (ZMod q) (Set.range f) = D) :
    codeMinGenRank D ≤ k := Nat.sInf_le ⟨f, hf⟩
/-- Projecting a $\mathbb{Z}_q$-linear combination modulo $p_j$ gives the corresponding
$\mathbb{Z}_{p_j}$-linear combination. -/
private theorem crtProj_sum_smul {r n k : ℕ} (p : Fin r → ℕ)
    (a : Fin k → ZMod (prodMod p)) (f : Fin k → Fin n → ZMod (prodMod p)) (j : Fin r) :
    crtProj p n (∑ t : Fin k, a t • f t) j =
      ∑ t : Fin k, (ZMod.castHom (dvd_prodMod p j) (ZMod (p j)) (a t)) • crtProj p n (f t) j := by
  ext i; simp only [crtProj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
/-- Scalar CRT reconstruction: given $c_j \in \mathbb{Z}_{p_j}$ for each $j$, there exists
$a \in \mathbb{Z}_q$ reducing to $c_j$ modulo $p_j$ for every $j$. -/
private theorem exists_zmod_castHom_eq {r : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p)) (c : ∀ j : Fin r, ZMod (p j)) :
    ∃ a : ZMod (prodMod p),
      ∀ j : Fin r, ZMod.castHom (dvd_prodMod p j) (ZMod (p j)) a = c j := by
  refine ⟨crtReconstruct p (fun j (_ : Fin 1) ↦ c j) 0, fun j ↦ ?_⟩
  have h := congrFun (congrFun (crtProj_crtReconstruct (n := 1) hp (fun j _ ↦ c j)) j) 0
  simpa [crtProj_apply] using h
/-- Sum of a zero-padded family over `Fin K` ($m \le K$) equals the sum over `Fin m`. -/
private theorem sum_dite_lt_eq_sum_fin {M : Type*} [AddCommMonoid M] {m K : ℕ} (hmK : m ≤ K)
    (F : Fin m → M) :
    (∑ t : Fin K, if ht : t.1 < m then F ⟨t.1, ht⟩ else 0) = ∑ s : Fin m, F s := by
  classical
  let e : Fin m ↪ Fin K := ⟨fun s ↦ ⟨s.1, s.2.trans_le hmK⟩,
    fun s₁ s₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsub : (∑ t : Fin K, if ht : t.1 < m then F ⟨t.1, ht⟩ else 0) =
      ∑ t ∈ Finset.univ.map e, (if ht : t.1 < m then F ⟨t.1, ht⟩ else 0) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ ?_).symm
    exact dite_eq_right fun ht ↦ hnot (Finset.mem_map.mpr ⟨⟨t.1, ht⟩, Finset.mem_univ _, rfl⟩)
  rw [hsub, Finset.sum_map]; exact Finset.sum_congr rfl fun s _ ↦ dite_eq_left s.2
/-- For distinct prime moduli $p_1, \dots, p_r$, the minimum generator rank of the CRT combined code
$\mathcal{C}$ equals $\max_j \mathrm{finrank}_{\mathbb{Z}_{p_j}}(\mathcal{C}_j)$. -/
theorem codeMinGenRank_crtCode {r n : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) (hinj : Function.Injective p)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    codeMinGenRank (crtCode p C) =
      Finset.univ.sup (fun j : Fin r ↦ Module.finrank (ZMod (p j)) (C j)) := by
  classical
  have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
  have hcop : Pairwise (Nat.Coprime on p) := pairwise_coprime_of_prime_injective hp hinj
  have hfact : ∀ j : Fin r, Fact (Nat.Prime (p j)) := fun j ↦ ⟨hp j⟩
  let K := Finset.univ.sup (fun j : Fin r ↦ Module.finrank (ZMod (p j)) (C j))
  have hK_ge : ∀ j : Fin r, Module.finrank (ZMod (p j)) (C j) ≤ K :=
    fun j ↦ Finset.le_sup (f := fun j : Fin r ↦ Module.finrank (ZMod (p j)) (C j))
      (Finset.mem_univ j)
  let b : ∀ j : Fin r, Module.Basis (Fin (Module.finrank (ZMod (p j)) (C j))) (ZMod (p j)) (C j) :=
    fun j ↦ Module.finBasis (ZMod (p j)) (C j)
  let g : ∀ j : Fin r, Fin K → Fin n → ZMod (p j) := fun j t ↦
    if ht : t.1 < Module.finrank (ZMod (p j)) (C j) then (b j ⟨t.1, ht⟩).1 else 0
  have hg_mem : ∀ (j : Fin r) (t : Fin K), g j t ∈ C j := by
    intro j t; dsimp [g]; split_ifs with ht; · exact (b j ⟨t.1, ht⟩).2
    · exact (C j).zero_mem
  let f : Fin K → Fin n → ZMod (prodMod p) := fun t ↦ crtReconstruct p (fun j ↦ g j t)
  have hf_span : Submodule.span (ZMod (prodMod p)) (Set.range f) = crtCode p C := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
      exact (crtReconstruct_mem_crtCode_iff hcop).mpr fun j ↦ hg_mem j t
    · intro x hx
      have hrepr : ∀ j : Fin r, ∃ c : Fin K → ZMod (p j),
          ∑ t : Fin K, c t • g j t = crtProj p n x j := by
        intro j; let v : C j := ⟨crtProj p n x j, mem_crtCode_iff.mp hx j⟩
        refine ⟨fun t ↦ if ht : t.1 < Module.finrank (ZMod (p j)) (C j) then
            (b j).repr v ⟨t.1, ht⟩ else 0, ?_⟩
        have hterm : ∀ t : Fin K,
            (if ht : t.1 < Module.finrank (ZMod (p j)) (C j) then
              (b j).repr v ⟨t.1, ht⟩ else 0) • g j t =
            if ht : t.1 < Module.finrank (ZMod (p j)) (C j) then
              ((b j).repr v ⟨t.1, ht⟩) • (b j ⟨t.1, ht⟩).1 else 0 := by
          intro t; dsimp [g]; split_ifs <;> simp
        simp_rw [hterm]
        rw [sum_dite_lt_eq_sum_fin (hK_ge j) (fun s ↦ ((b j).repr v s) • (b j s).1)]
        have hsum := congrArg Subtype.val ((b j).sum_repr v)
        rw [Submodule.coe_sum] at hsum; exact hsum
      choose c hc using hrepr
      have ha : ∀ t : Fin K, ∃ a : ZMod (prodMod p),
          ∀ j : Fin r, ZMod.castHom (dvd_prodMod p j) (ZMod (p j)) a = c j t :=
        fun t ↦ exists_zmod_castHom_eq hcop (fun j ↦ c j t)
      choose a ha using ha
      have hxeq : x = ∑ t : Fin K, a t • f t := by
        rw [← crtReconstruct_crtProj hcop x, ← crtReconstruct_crtProj hcop (∑ t, a t • f t)]
        congr 1; ext j i; rw [crtProj_sum_smul]
        have hproj : ∀ t : Fin K, crtProj p n (f t) j = g j t :=
          fun t ↦ congrFun (crtProj_crtReconstruct hcop (fun l ↦ g l t)) j
        simp_rw [ha _ j, hproj]; exact congrFun (hc j).symm i
      rw [hxeq]; exact Submodule.sum_mem _ fun t _ ↦
        Submodule.smul_mem _ (a t) (Submodule.subset_span ⟨t, rfl⟩)
  refine le_antisymm (codeMinGenRank_le_of_span_eq f hf_span) ?_
  rw [codeMinGenRank_def]; refine le_csInf ⟨K, f, hf_span⟩ ?_
  rintro k ⟨fk, hfk⟩; rw [Finset.sup_le_iff]; intro j _
  let fkj : Fin k → C j := fun t ↦ ⟨crtProj p n (fk t) j,
    mem_crtCode_iff.mp (hfk ▸ Submodule.subset_span ⟨t, rfl⟩) j⟩
  have hspan_j : Submodule.span (ZMod (p j)) (Set.range fkj) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨w, hw⟩ _
    let w_all : ∀ l : Fin r, Fin n → ZMod (p l) := Pi.single j w
    have hw_mem : crtReconstruct p w_all ∈ Submodule.span (ZMod (prodMod p)) (Set.range fk) := by
      rw [hfk, crtReconstruct_mem_crtCode_iff hcop]; intro l; dsimp [w_all]
      by_cases hlj : l = j
      · subst hlj; rw [Pi.single_eq_same]; exact hw
      · rw [Pi.single_eq_of_ne hlj]; exact (C l).zero_mem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw_mem ⊢
    obtain ⟨c, hc⟩ := hw_mem
    refine ⟨c.mapRange (ZMod.castHom (dvd_prodMod p j) (ZMod (p j))) (map_zero _), ?_⟩
    ext i; rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hc_sum : (c.sum fun t a ↦ a • fk t) = ∑ t : Fin k, c t • fk t :=
      Finsupp.sum_fintype c _ (fun _ ↦ zero_smul _ _)
    rw [hc_sum] at hc
    have hproj := congrArg (fun u ↦ crtProj p n u j i) hc
    rw [crtProj_sum_smul, crtProj_crtReconstruct hcop] at hproj
    dsimp [w_all, fkj] at hproj ⊢; rw [Pi.single_eq_same] at hproj
    simpa [Submodule.coe_sum, Finset.sum_apply] using hproj
  have hle := finrank_span_le_card (R := ZMod (p j)) (Set.range fkj)
  rw [hspan_j, finrank_top, Set.toFinset_range] at hle
  exact hle.trans (Finset.card_image_le.trans (by simp))
/-- Explicit $\mathbb{Z}_q$-basis of size $k$ for `crtCode p C` when all component codes
$\mathcal{C}_j$ over prime moduli $p_j$ have the same dimension
$\mathrm{finrank}_{\mathbb{Z}_{p_j}}(\mathcal{C}_j) = k$. -/
noncomputable def crtCodeBasisOfSameFinrank {r n k : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) (hinj : Function.Injective p)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (hk : ∀ j : Fin r, Module.finrank (ZMod (p j)) (C j) = k) :
    Module.Basis (Fin k) (ZMod (prodMod p)) (crtCode p C) := by
  have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
  have hcop : Pairwise (Nat.Coprime on p) := pairwise_coprime_of_prime_injective hp hinj
  have hfact : ∀ j : Fin r, Fact (Nat.Prime (p j)) := fun j ↦ ⟨hp j⟩
  let b : ∀ j : Fin r, Module.Basis (Fin k) (ZMod (p j)) (C j) := fun j ↦
    (Module.finBasis (ZMod (p j)) (C j)).reindex (finCongr (hk j))
  let v : Fin k → crtCode p C := fun t ↦
    ⟨crtReconstruct p (fun j ↦ (b j t).1),
      (crtReconstruct_mem_crtCode_iff hcop).mpr fun j ↦ (b j t).2⟩
  refine Module.Basis.mk (v := v) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro a ha
    have ha_val : ∑ t : Fin k, a t • (v t).1 = 0 := by
      simpa [Submodule.coe_sum] using congrArg Subtype.val ha
    have hproj_zero : ∀ (t : Fin k) (j : Fin r),
        ZMod.castHom (dvd_prodMod p j) (ZMod (p j)) (a t) = 0 := by
      intro t j
      have hj := congrFun (congrArg (crtProj p n) ha_val) j
      rw [crtProj_sum_smul, map_zero, Pi.zero_apply] at hj
      have hj_sub : ∑ s : Fin k,
          (ZMod.castHom (dvd_prodMod p j) (ZMod (p j)) (a s)) • (b j s) = 0 := by
        ext i
        have hproj : ∀ s : Fin k, crtProj p n (v s).1 j = (b j s).1 :=
          fun s ↦ congrFun (crtProj_crtReconstruct hcop (fun l ↦ (b l s).1)) j
        simpa [Submodule.coe_sum, hproj, Finset.sum_apply] using congrFun hj i
      exact Fintype.linearIndependent_iff.mp (b j).linearIndependent _ hj_sub t
    intro t
    have ht : crtProj p 1 (fun _ : Fin 1 ↦ a t) = 0 := by
      ext j _; rw [crtProj_apply, Pi.zero_apply, Pi.zero_apply]; exact hproj_zero t j
    have ht' := congrFun (crtReconstruct_crtProj (n := 1) hcop (fun _ : Fin 1 ↦ a t)) 0
    rw [ht, crtReconstruct_zero, Pi.zero_apply] at ht'; exact ht'.symm
  · rintro ⟨x, hx⟩ _
    have hrepr : ∀ j : Fin r, ∃ c : Fin k → ZMod (p j),
        ∑ t : Fin k, c t • (b j t).1 = crtProj p n x j := by
      intro j
      refine ⟨fun t ↦ (b j).repr ⟨crtProj p n x j, mem_crtCode_iff.mp hx j⟩ t, ?_⟩
      have hsum := congrArg Subtype.val
        ((b j).sum_repr ⟨crtProj p n x j, mem_crtCode_iff.mp hx j⟩)
      rw [Submodule.coe_sum] at hsum; exact hsum
    choose c hc using hrepr
    have ha : ∀ t : Fin k, ∃ a : ZMod (prodMod p),
        ∀ j : Fin r, ZMod.castHom (dvd_prodMod p j) (ZMod (p j)) a = c j t :=
      fun t ↦ exists_zmod_castHom_eq hcop (fun j ↦ c j t)
    choose a ha using ha
    have hxeq : (⟨x, hx⟩ : crtCode p C) = ∑ t : Fin k, a t • v t := by
      apply Subtype.ext; rw [Submodule.coe_sum]; change x = ∑ t : Fin k, a t • (v t).1
      rw [← crtReconstruct_crtProj hcop x, ← crtReconstruct_crtProj hcop (∑ t, a t • (v t).1)]
      congr 1; ext j m; rw [crtProj_sum_smul]
      have hproj : ∀ t : Fin k, crtProj p n (v t).1 j = (b j t).1 :=
        fun t ↦ congrFun (crtProj_crtReconstruct hcop (fun l ↦ (b l t).1)) j
      simp_rw [ha _ j, hproj]; exact congrFun (hc j).symm m
    rw [hxeq]
    exact Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ (a t) (Submodule.subset_span ⟨t, rfl⟩)
/-- When all component codes $\mathcal{C}_j$ over distinct prime moduli $p_j$ have the same rank
$k$, the CRT combined code $\mathcal{C}$ is a free $\mathbb{Z}_q$-module. -/
theorem free_crtCode_of_same_finrank {r n k : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) (hinj : Function.Injective p)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (hk : ∀ j : Fin r, Module.finrank (ZMod (p j)) (C j) = k) :
    Module.Free (ZMod (prodMod p)) (crtCode p C) :=
  Module.Free.of_basis (crtCodeBasisOfSameFinrank hp hinj C hk)
/-- Uniqueness of prime-power products for distinct primes $p_1, \dots, p_r$. -/
private theorem eq_of_prod_prime_pow_eq {r : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) (hinj : Function.Injective p)
    {a b : Fin r → ℕ} (hab : ∏ j : Fin r, (p j) ^ (a j) = ∏ j : Fin r, (p j) ^ (b j))
    (j : Fin r) : a j = b j := by
  have hcop : Pairwise (Nat.Coprime on p) := pairwise_coprime_of_prime_injective hp hinj
  have hle : ∀ (u v : Fin r → ℕ),
      ∏ l : Fin r, (p l) ^ (u l) = ∏ l : Fin r, (p l) ^ (v l) → u j ≤ v j := by
    intro u v huv; by_contra! hlt
    have hcop_erase : Nat.Coprime (p j) (∏ l ∈ Finset.univ.erase j, (p l) ^ (v l)) :=
      Nat.Coprime.prod_right fun l hl ↦ (hcop (Finset.mem_erase.mp hl).1.symm).pow_right (v l)
    have hdvd_lhs : (p j) ^ (v j + 1) ∣ ∏ l : Fin r, (p l) ^ (u l) :=
      (Nat.pow_dvd_pow (p j) hlt).trans
        (Finset.dvd_prod_of_mem (fun l ↦ (p l) ^ (u l)) (Finset.mem_univ j))
    rw [huv, ← Finset.mul_prod_erase Finset.univ (fun l ↦ (p l) ^ (v l)) (Finset.mem_univ j),
      pow_succ] at hdvd_lhs
    have hp_pos : 0 < (p j) ^ (v j) := Nat.pos_of_ne_zero (pow_ne_zero _ (hp j).ne_zero)
    have hdvd_erase : p j ∣ ∏ l ∈ Finset.univ.erase j, (p l) ^ (v l) :=
      (Nat.mul_dvd_mul_iff_left hp_pos).mp hdvd_lhs
    exact (hp j).not_dvd_one (hcop_erase.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl (p j)) hdvd_erase)
  exact le_antisymm (hle a b hab) (hle b a hab.symm)
/-- For distinct prime moduli $p_1, \dots, p_r$, the CRT combined code $\mathcal{C}$ has cardinality
$q^k$ if and only if every component code $\mathcal{C}_j$ has rank $k$ over $\mathbb{Z}_{p_j}$. -/
theorem card_crtCode_eq_pow_iff_same_finrank {r n k : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) (hinj : Function.Injective p)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    Nat.card (crtCode p C) = (prodMod p) ^ k ↔
      ∀ j : Fin r, Module.finrank (ZMod (p j)) (C j) = k := by
  rw [card_crtCode_eq_prod_pow_finrank hp hinj C, prodMod_def, ← Finset.prod_pow]
  refine ⟨fun h j ↦ eq_of_prod_prime_pow_eq hp hinj h j, fun h ↦ ?_⟩
  exact Finset.prod_congr rfl fun j _ ↦ by rw [h j]
/-- For distinct prime moduli $p_1, \dots, p_r$, the CRT combined code $\mathcal{C}$ admits a free
$\mathbb{Z}_q$-basis of size $k$ if and only if every component code $\mathcal{C}_j$ has rank $k$
over $\mathbb{Z}_{p_j}$. -/
theorem nonempty_basis_crtCode_iff_same_finrank {r n k : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) (hinj : Function.Injective p)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    Nonempty (Module.Basis (Fin k) (ZMod (prodMod p)) (crtCode p C)) ↔
      ∀ j : Fin r, Module.finrank (ZMod (p j)) (C j) = k := by
  have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
  refine ⟨fun ⟨B⟩ ↦ (card_crtCode_eq_pow_iff_same_finrank hp hinj C).mp ?_,
    fun hk ↦ ⟨crtCodeBasisOfSameFinrank hp hinj C hk⟩⟩
  rw [Nat.card_congr B.equivFun.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.card_zmod]
/-- Full characterization of freeness for CRT combined codes (`main.tex:321`, Dougherty et al.,
Theorem 2.4): for distinct prime moduli $p_1, \dots, p_r$, `crtCode p C` is a free
$\mathbb{Z}_q$-module iff all component codes $\mathcal{C}_j$ share a common rank $k$. -/
theorem free_crtCode_iff_same_finrank {r n : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) (hinj : Function.Injective p)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    Module.Free (ZMod (prodMod p)) (crtCode p C) ↔
      ∃ k : ℕ, ∀ j : Fin r, Module.finrank (ZMod (p j)) (C j) = k := by
  refine ⟨fun hfree ↦ ?_, fun ⟨_, hk⟩ ↦ free_crtCode_of_same_finrank hp hinj C hk⟩
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨0, fun j ↦ Fin.elim0 j⟩
  · have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
    have hprod_gt : 1 < prodMod p := by
      let j₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
      have h1 : 1 < p j₀ := (hp j₀).one_lt
      have h2 : 0 < crtMultiplier p j₀ := by
        rw [crtMultiplier_def]; exact Finset.prod_pos fun j _ ↦ (hp j).pos
      rw [← mul_crtMultiplier p j₀]; nlinarith
    have : Fact (1 < prodMod p) := ⟨hprod_gt⟩
    have : Nontrivial (ZMod (prodMod p)) := ZMod.nontrivial (prodMod p)
    let b := Module.Free.chooseBasis (ZMod (prodMod p)) (crtCode p C)
    have hfin : Finite (Module.Free.ChooseBasisIndex (ZMod (prodMod p)) (crtCode p C)) :=
      Finite.of_injective b b.linearIndependent.injective
    let k := Nat.card (Module.Free.ChooseBasisIndex (ZMod (prodMod p)) (crtCode p C))
    exact ⟨k, (nonempty_basis_crtCode_iff_same_finrank hp hinj C).mp
      ⟨b.reindex (Finite.equivFin _)⟩⟩

end QuotientAndRank

/-! ### Section IV.A: Message rates, subcode translation, covolume and minimum distance bounds -/
section SubcodesAndProp1
/-- The $j$-th message rate $R_j = \frac{1}{n} \log_2 |\mathcal{C}_j|$ of a CRT lattice index code.
-/
noncomputable def crtMessageRate {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (j : Fin r) : ℝ :=
  messageRate n (Nat.card (C j))
/-- Definitional unfolding of `crtMessageRate`. -/
theorem crtMessageRate_def {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (j : Fin r) :
    crtMessageRate p C j = messageRate n (Nat.card (C j)) := by rfl
/-- Quotient-lattice expression for the $j$-th message rate:
$R_j = \frac{1}{n} \log_2 |\Lambda_j / p_j\mathbb{Z}^n|$. -/
theorem crtMessageRate_eq_logb_quotient {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (j : Fin r) [NeZero (p j)] :
    crtMessageRate p C j =
      (1 / (n : ℝ)) * Real.logb 2
        (Nat.card (constructionALattice (C j) ⧸
          ((p j : ℝ) • stdEuclideanLattice n).submoduleOf
            (constructionALattice (C j))) : ℝ) := by
  rw [crtMessageRate_def, messageRate_def, card_quotient_constructionALattice]
/-- For a prime modulus $p_j$ and $n > 0$,
$R_j = \log_2(p_j^{k_j / n})$ where $k_j = \mathrm{finrank}_{\mathbb{Z}_{p_j}}(\mathcal{C}_j)$. -/
theorem crtMessageRate_eq_logb_rpow {r n : ℕ} {p : Fin r → ℕ}
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) {j : Fin r}
    (hpj : Nat.Prime (p j)) (hn : 0 < n) :
    crtMessageRate p C j =
      Real.logb 2 ((p j : ℝ) ^ ((Module.finrank (ZMod (p j)) (C j) : ℝ) / (n : ℝ))) := by
  rw [crtMessageRate_def, card_component_code_eq_pow_finrank hpj (C j), messageRate_prime_pow hn]
/-- For a prime modulus $p_j$ and $n > 0$,
$R_j = \frac{k_j}{n} \log_2 p_j$ where $k_j = \mathrm{finrank}_{\mathbb{Z}_{p_j}}(\mathcal{C}_j)$.
-/
theorem crtMessageRate_eq_div_mul_logb {r n : ℕ} {p : Fin r → ℕ}
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) {j : Fin r}
    (hpj : Nat.Prime (p j)) (hn : 0 < n) :
    crtMessageRate p C j =
      ((Module.finrank (ZMod (p j)) (C j) : ℝ) / (n : ℝ)) * Real.logb 2 (p j : ℝ) := by
  have hpj_pos : (0 : ℝ) < (p j : ℝ) := Nat.cast_pos.mpr hpj.pos
  rw [crtMessageRate_eq_logb_rpow C hpj hn, Real.logb_rpow_eq_mul_logb_of_pos hpj_pos]
/-- Partial product of moduli $p_S = \prod_{j \in S} p_j$ over a side-information index set $S$. -/
def subProdMod {r : ℕ} (p : Fin r → ℕ) (S : Finset (Fin r)) : ℕ := ∏ j ∈ S, p j
/-- Definitional unfolding of `subProdMod`. -/
theorem subProdMod_def {r : ℕ} (p : Fin r → ℕ) (S : Finset (Fin r)) :
    subProdMod p S = ∏ j ∈ S, p j := by rfl
/-- Over the empty set, `subProdMod p ∅ = 1`. -/
@[simp, grind =] theorem subProdMod_empty {r : ℕ} (p : Fin r → ℕ) : subProdMod p ∅ = 1 := by rfl
/-- Over the full index set, `subProdMod p Finset.univ = prodMod p`. -/
@[simp, grind =] theorem subProdMod_univ {r : ℕ} (p : Fin r → ℕ) :
    subProdMod p Finset.univ = prodMod p := by rw [subProdMod_def, prodMod_def]
/-- Product decomposition $p_S \cdot p_{S^c} = q$. -/
theorem subProdMod_mul_compl {r : ℕ} (p : Fin r → ℕ) (S : Finset (Fin r)) :
    subProdMod p S * subProdMod p Sᶜ = prodMod p := by
  rw [subProdMod_def, subProdMod_def, prodMod_def, Finset.prod_mul_prod_compl]
/-- Every modulus $p_j$ with $j \in S$ divides `subProdMod p S`. -/
theorem dvd_subProdMod_of_mem {r : ℕ} (p : Fin r → ℕ) {S : Finset (Fin r)} {j : Fin r}
    (hj : j ∈ S) : p j ∣ subProdMod p S := Finset.dvd_prod_of_mem p hj
/-- For every subset $S$, `subProdMod p S` divides `prodMod p`. -/
theorem subProdMod_dvd_prodMod {r : ℕ} (p : Fin r → ℕ) (S : Finset (Fin r)) :
    subProdMod p S ∣ prodMod p := ⟨subProdMod p Sᶜ, (subProdMod_mul_compl p S).symm⟩
/-- If every factor $p_j$ is nonzero, `subProdMod p S` is strictly positive. -/
theorem subProdMod_pos {r : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (S : Finset (Fin r)) : 0 < subProdMod p S := Finset.prod_pos fun j _ ↦ NeZero.pos (p j)
/-- If $p$ is pairwise coprime and $j \notin S$, then `subProdMod p S` is coprime to $p_j$. -/
theorem coprime_subProdMod_of_notMem {r : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) {S : Finset (Fin r)} {j : Fin r} (hj : j ∉ S) :
    Nat.Coprime (subProdMod p S) (p j) :=
  Nat.Coprime.prod_left fun _ hk ↦ hp fun hkj ↦ hj (hkj ▸ hk)
/-- For pairwise coprime nonzero moduli $p_1, \dots, p_r$, scaling the CRT combined code
$\mathcal{C}$ by $\prod_{j \in S} p_j$ in $\mathbb{Z}_q^n$ yields the zero-side-information subcode
$\mathcal{C}_{S, 0}$ (`crtSubcodeZero p C S`). -/
theorem smul_subProdMod_crtCode_eq_crtSubcodeZero {r n : ℕ} {p : Fin r → ℕ}
    [∀ j : Fin r, NeZero (p j)] (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    (subProdMod p S : ZMod (prodMod p)) • crtCode p C = crtSubcodeZero p C S := by
  have hproj_smul : ∀ (x : Fin n → ZMod (prodMod p)) (j : Fin r),
      crtProj p n ((subProdMod p S : ZMod (prodMod p)) • x) j =
        (subProdMod p S : ZMod (p j)) • crtProj p n x j := by
    intro x j; ext i; simp [crtProj_apply, map_mul, map_natCast]
  ext y; rw [Submodule.mem_smul_pointwise_iff_exists]; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_crtSubcodeZero_iff]; refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hproj_smul]
      have h0 : (subProdMod p S : ZMod (p j)) = 0 :=
        (ZMod.natCast_eq_zero_iff (subProdMod p S) (p j)).mpr (dvd_subProdMod_of_mem p hj)
      rw [h0, zero_smul]
    · rw [hproj_smul]; exact (C j).smul_mem _ (mem_crtCode_iff.mp hx j)
  · intro hy; rw [mem_crtSubcodeZero_iff] at hy
    let w : ∀ j : Fin r, Fin n → ZMod (p j) := fun j ↦
      if hj : j ∈ S then 0
      else (((ZMod.unitOfCoprime (subProdMod p S)
        (coprime_subProdMod_of_notMem hp hj))⁻¹ : (ZMod (p j))ˣ) : ZMod (p j)) • crtProj p n y j
    have hwC : ∀ j : Fin r, w j ∈ C j := by
      intro j; dsimp [w]; split_ifs with hj; · exact (C j).zero_mem
      · exact (C j).smul_mem _ (hy.2 j hj)
    refine ⟨crtReconstruct p w, (crtReconstruct_mem_crtCode_iff hp).mpr hwC, ?_⟩
    rw [← crtReconstruct_crtProj hp y,
      ← crtReconstruct_crtProj hp ((subProdMod p S : ZMod (prodMod p)) • crtReconstruct p w)]
    congr 1; ext j i; rw [hproj_smul, crtProj_crtReconstruct hp]; dsimp [w]; split_ifs with hj
    · rw [Pi.zero_apply, mul_zero, hy.1 j hj, Pi.zero_apply]
    · have hunit : (subProdMod p S : ZMod (p j)) *
          (((ZMod.unitOfCoprime (subProdMod p S)
            (coprime_subProdMod_of_notMem hp hj))⁻¹ : (ZMod (p j))ˣ) : ZMod (p j)) = 1 :=
        Units.mul_inv (ZMod.unitOfCoprime (subProdMod p S) (coprime_subProdMod_of_notMem hp hj))
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, hunit, one_mul]
/-- Scaling the Construction $\pi_A$ lattice $\Lambda$ by $\prod_{j \in S} p_j$ produces a
sublattice of the subcode lattice $\Lambda_{S^c} = \mathrm{crtSubcodeLattice}\ p\ C\ S$. -/
theorem smul_subProdMod_constructionPiALattice_le_crtSubcodeLattice {r n : ℕ}
    (p : Fin r → ℕ) (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (S : Finset (Fin r)) :
    (subProdMod p S : ℝ) • constructionPiALattice p C ≤ crtSubcodeLattice p C S := by
  intro v hv; rw [Submodule.mem_smul_pointwise_iff_exists] at hv; obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨z, hzC, rfl⟩ := mem_constructionPiALattice_iff.mp hx
  have hsmul : (subProdMod p S : ℝ) • intToEuclidean z =
      intToEuclidean (fun i ↦ (subProdMod p S : ℤ) * z i) := by ext i; simp
  rw [hsmul, crtSubcodeLattice_def, intToEuclidean_mem_constructionALattice_iff,
    mem_crtSubcodeZero_iff]
  have hproj : ∀ j : Fin r,
      crtProj p n (fun i ↦ (((subProdMod p S : ℤ) * z i : ℤ) : ZMod (prodMod p))) j =
        (subProdMod p S : ZMod (p j)) • (fun i ↦ (z i : ZMod (p j))) := by
    intro j; ext i; simp [crtProj_apply, map_mul, map_natCast, map_intCast]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hproj]
    have h0 : (subProdMod p S : ZMod (p j)) = 0 :=
      (ZMod.natCast_eq_zero_iff (subProdMod p S) (p j)).mpr (dvd_subProdMod_of_mem p hj)
    rw [h0, zero_smul]
  · rw [hproj]; exact (C j).smul_mem _ (hzC j)
/-- Canonical additive quotient-lattice isomorphism
$\Lambda_{S^c} / q\mathbb{Z}^n \simeq_+ \mathcal{C}_{S, 0}$ identifying the subcode quotient
lattice with the zero-side-information linear subcode (`main.tex:346`). -/
noncomputable def crtSubcodeLatticeQuotientEquiv {r n : ℕ} (p : Fin r → ℕ)
    [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    (crtSubcodeLattice p C S ⧸
      ((prodMod p : ℝ) • stdEuclideanLattice n).submoduleOf
        (crtSubcodeLattice p C S)) ≃+ crtSubcodeZero p C S :=
  latticeQuotientEquivOfEq (crtSubcodeZero p C S) (crtSubcodeLattice p C S)
    (crtSubcodeLattice_def p C S)
/-- Weighted-sum characterization of the subcode lattice $\Lambda_{S^c}$:
$\Lambda_{S^c} = \left(\sum_{j \in S^c} x_j m_j \Lambda_j\right) + q\mathbb{Z}^n$, where
$x_j$ is the Bézout coefficient and $m_j = q / p_j$. This is the sharp CRT-weighted formulation
of the subcode lattice underlying Section IV.A (`main.tex:335–346`) and Proposition 1. -/
theorem crtSubcodeLattice_eq_weighted_sum_sup_smul {r n : ℕ} {p : Fin r → ℕ}
    [∀ j : Fin r, NeZero (p j)] (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    crtSubcodeLattice p C S =
      (⨆ j ∈ Sᶜ, ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) •
        constructionALattice (C j)) ⊔ ((prodMod p : ℝ) • stdEuclideanLattice n) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [crtSubcodeLattice_def, mem_constructionALattice_iff] at hx
    obtain ⟨z, hz, rfl⟩ := hx; rw [mem_crtSubcodeZero_iff] at hz
    let w : Fin n → ℤ := fun i ↦ ∑ j ∈ Sᶜ, crtBezoutCoeff p j * (crtMultiplier p j : ℤ) * z i
    have hw_mem : intToEuclidean w ∈ ⨆ j ∈ Sᶜ,
        ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • constructionALattice (C j) := by
      have hsum : intToEuclidean w = ∑ j ∈ Sᶜ,
          ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • intToEuclidean z := by
        have h1 : w = ∑ j ∈ Sᶜ, (crtBezoutCoeff p j * (crtMultiplier p j : ℤ)) • z := by
          ext i; simp [w, Finset.sum_apply]
        rw [h1, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Int.cast_smul_eq_zsmul ℝ]
      rw [hsum]; refine Submodule.sum_mem _ fun j hj ↦ ?_
      refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)
      rw [Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨intToEuclidean z, (intToEuclidean_mem_constructionALattice_iff z).mpr
        (by simpa [crtProj_intCast] using hz.2 j (Finset.mem_compl.mp hj)), rfl⟩
    have hdiff_mod : (fun i : Fin n ↦ ((z - w) i : ZMod (prodMod p))) = 0 := by
      rw [← crtReconstruct_crtProj hp (fun i : Fin n ↦ ((z - w) i : ZMod (prodMod p)))]
      have hproj0 : crtProj p n (fun i : Fin n ↦ ((z - w) i : ZMod (prodMod p))) = 0 := by
        ext k i; rw [crtProj_intCast]; simp only [Pi.sub_apply, Pi.zero_apply, Int.cast_sub,
          sub_eq_zero, w, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
        by_cases hk : k ∈ S
        · have hzk : (z i : ZMod (p k)) = 0 := by
            simpa [crtProj_intCast] using congrFun (hz.1 k hk) i
          rw [hzk]; symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hkj : k ≠ j := fun h ↦ (Finset.mem_compl.mp hj) (h ▸ hk)
          rw [crtBezoutCoeff_mul_crtMultiplier_of_ne p hkj, zero_mul]
        · have hk' : k ∈ Sᶜ := Finset.mem_compl.mpr hk
          rw [Finset.sum_eq_single k]
          · rw [crtBezoutCoeff_mul_crtMultiplier_self hp k, one_mul]
          · intro j _ hjk; rw [crtBezoutCoeff_mul_crtMultiplier_of_ne p hjk.symm, zero_mul]
          · intro hk''; exact (hk'' hk').elim
      rw [hproj0, crtReconstruct_zero]
    have hdiff_mem : intToEuclidean (z - w) ∈ (prodMod p : ℝ) • stdEuclideanLattice n := by
      have hdvd : ∀ i : Fin n, (prodMod p : ℤ) ∣ (z - w) i := fun i ↦
        (ZMod.intCast_zmod_eq_zero_iff_dvd ((z - w) i) (prodMod p)).mp (congrFun hdiff_mod i)
      choose u hu using hdvd
      exact mem_smul_stdEuclideanLattice_iff.mpr
        ⟨u, by ext i; simp only [intToEuclidean_apply]; exact_mod_cast hu i⟩
    have hsplit : intToEuclidean z = intToEuclidean w + intToEuclidean (z - w) := by
      rw [← map_add]; congr 1; ext i; simp
    rw [hsplit]; exact Submodule.add_mem_sup hw_mem hdiff_mem
  · refine sup_le (iSup₂_le fun j hj v hv ↦ ?_)
      (by rw [crtSubcodeLattice_def]; exact smul_stdEuclideanLattice_le_constructionALattice _)
    rw [Submodule.mem_smul_pointwise_iff_exists] at hv; obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨z, hzC, rfl⟩ := mem_constructionALattice_iff.mp hy
    have hsmul : ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • intToEuclidean z =
        intToEuclidean (fun i ↦ crtBezoutCoeff p j * (crtMultiplier p j : ℤ) * z i) := by
      ext i; simp
    rw [hsmul, crtSubcodeLattice_def, intToEuclidean_mem_constructionALattice_iff,
      mem_crtSubcodeZero_iff]
    refine ⟨fun k hk ↦ ?_, fun k _ ↦ ?_⟩
    · rw [crtProj_intCast]; ext i; simp only [Int.cast_mul, Int.cast_natCast, Pi.zero_apply]
      have hkj : k ≠ j := fun h ↦ (Finset.mem_compl.mp hj) (h ▸ hk)
      rw [crtBezoutCoeff_mul_crtMultiplier_of_ne p hkj, zero_mul]
    · rw [crtProj_intCast]; by_cases hkj : k = j
      · subst hkj; convert hzC using 1; ext i; simp only [Int.cast_mul, Int.cast_natCast]
        rw [crtBezoutCoeff_mul_crtMultiplier_self hp k, one_mul]
      · convert (C k).zero_mem using 1; ext i
        simp only [Int.cast_mul, Int.cast_natCast, Pi.zero_apply]
        rw [crtBezoutCoeff_mul_crtMultiplier_of_ne p hkj, zero_mul]
/-- Covolume of the subcode lattice $\Lambda_{S^c}$:
$\mathrm{vol}(\Lambda_{S^c}) = q^n / \prod_{j \in S^c} |\mathcal{C}_j|$. -/
theorem covolume_crtSubcodeLattice {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    ZLattice.covolume (crtSubcodeLattice p C S) =
      (prodMod p : ℝ) ^ n / ∏ j ∈ Sᶜ, (Nat.card (C j) : ℝ) := by
  rw [crtSubcodeLattice_def, covolume_constructionALattice, card_crtSubcodeZero hp C S,
    Nat.cast_prod]
/-- Covolume product relation:
$\mathrm{vol}(\Lambda_{S^c}) = \left(\prod_{j \in S} |\mathcal{C}_j|\right) \mathrm{vol}(\Lambda)$.
-/
theorem covolume_crtSubcodeLattice_eq_prod_mul_covolume {r n : ℕ} {p : Fin r → ℕ}
    [∀ j : Fin r, NeZero (p j)] (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    ZLattice.covolume (crtSubcodeLattice p C S) =
      (∏ j ∈ S, (Nat.card (C j) : ℝ)) * ZLattice.covolume (constructionPiALattice p C) := by
  rw [covolume_crtSubcodeLattice hp C S, covolume_constructionPiALattice hp C,
    ← Finset.prod_mul_prod_compl S (fun j ↦ (Nat.card (C j) : ℝ))]
  have hS_ne : (∏ j ∈ S, (Nat.card (C j) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hSc_ne : (∏ j ∈ Sᶜ, (Nat.card (C j) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp
/-- Covolume ratio formula:
$\mathrm{vol}(\Lambda_{S^c}) / \mathrm{vol}(\Lambda) = \prod_{j \in S} |\mathcal{C}_j|$. -/
theorem covolume_crtSubcodeLattice_div_covolume {r n : ℕ} {p : Fin r → ℕ}
    [∀ j : Fin r, NeZero (p j)] (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    ZLattice.covolume (crtSubcodeLattice p C S) /
        ZLattice.covolume (constructionPiALattice p C) =
      ∏ j ∈ S, (Nat.card (C j) : ℝ) := by
  have hcov_ne : ZLattice.covolume (constructionPiALattice p C) ≠ 0 :=
    (ZLattice.covolume_pos (constructionPiALattice p C) volume).ne'
  rw [covolume_crtSubcodeLattice_eq_prod_mul_covolume hp C S, mul_div_cancel_right₀ _ hcov_ne]
/-- For distinct prime moduli $p_1, \dots, p_r$, the covolume of $\Lambda_{S^c}$ satisfies
$\mathrm{vol}(\Lambda_{S^c}) = \left(\prod_{j \in S} p_j^{k_j}\right) \mathrm{vol}(\Lambda)$. -/
theorem covolume_crtSubcodeLattice_prime {r n : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) (hinj : Function.Injective p)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    ZLattice.covolume (crtSubcodeLattice p C S) =
      (∏ j ∈ S, (p j : ℝ) ^ Module.finrank (ZMod (p j)) (C j)) *
        ZLattice.covolume (constructionPiALattice p C) := by
  have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
  rw [covolume_crtSubcodeLattice_eq_prod_mul_covolume
    (pairwise_coprime_of_prime_injective hp hinj) C S]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [card_component_code_eq_pow_finrank (hp j) (C j), Nat.cast_pow]
/-- For distinct prime moduli $p_1, \dots, p_r$, the covolume ratio satisfies
$\mathrm{vol}(\Lambda_{S^c}) / \mathrm{vol}(\Lambda) = \prod_{j \in S} p_j^{k_j}$. -/
theorem covolume_crtSubcodeLattice_div_covolume_prime {r n : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) (hinj : Function.Injective p)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    ZLattice.covolume (crtSubcodeLattice p C S) /
        ZLattice.covolume (constructionPiALattice p C) =
      ∏ j ∈ S, (p j : ℝ) ^ Module.finrank (ZMod (p j)) (C j) := by
  have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
  rw [covolume_crtSubcodeLattice_div_covolume (pairwise_coprime_of_prime_injective hp hinj) C S]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [card_component_code_eq_pow_finrank (hp j) (C j), Nat.cast_pow]
/-- Minimum Euclidean distance $d_0 = d_{\min}(\Lambda)$ of the Construction $\pi_A$ lattice
$\Lambda = \Lambda_{\pi_A}(\mathcal{C})$. -/
noncomputable def crtMinDist {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) : ℝ :=
  ZLattice.minNorm (constructionPiALattice p C)
/-- Definitional unfolding of `crtMinDist`. -/
theorem crtMinDist_def {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    crtMinDist p C = ZLattice.minNorm (constructionPiALattice p C) := by rfl
/-- Minimum Euclidean distance $d_S = d_{\min}(\Lambda_{S^c})$ of the subcode lattice
$\Lambda_{S^c}$. -/
noncomputable def crtSubcodeMinDist {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) : ℝ :=
  ZLattice.minNorm (crtSubcodeLattice p C S)
/-- Definitional unfolding of `crtSubcodeMinDist`. -/
theorem crtSubcodeMinDist_def {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    crtSubcodeMinDist p C S = ZLattice.minNorm (crtSubcodeLattice p C S) := by rfl
/-- Minimum Euclidean distance formula for the subcode lattice $\Lambda_{S^c}$ when
$\mathcal{C}_{S, 0} \ne \bot$: $d_S = \min\{d_{\min}(\mathcal{C}_{S, 0}), q\}$. -/
theorem crtSubcodeMinDist_eq_min_codeMinDist {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r))
    (hC : crtSubcodeZero p C S ≠ ⊥) :
    crtSubcodeMinDist p C S = min (codeMinDist (crtSubcodeZero p C S)) (prodMod p : ℝ) := by
  rw [crtSubcodeMinDist_def, crtSubcodeLattice_def]
  exact minNorm_constructionALattice hC
/-- At $S = \emptyset$, $d_\emptyset = d_0$. -/
@[simp, grind =] theorem crtSubcodeMinDist_empty {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    crtSubcodeMinDist p C ∅ = crtMinDist p C := by
  rw [crtSubcodeMinDist_def, crtSubcodeLattice_def, crtSubcodeZero_empty, crtMinDist_def,
    constructionPiALattice_def]
/-- For $n > 0$ and nonzero moduli $p_j$, $d_0 > 0$. -/
theorem crtMinDist_pos {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (hn : 0 < n) :
    0 < crtMinDist p C := by
  have := nontrivial_euclideanSpace_of_pos' hn
  rw [crtMinDist_def]; exact ZLattice.minNorm_pos (constructionPiALattice p C)
/-- For $n > 0$ and nonzero moduli $p_j$, $d_S > 0$. -/
theorem crtSubcodeMinDist_pos {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (S : Finset (Fin r)) (hn : 0 < n) : 0 < crtSubcodeMinDist p C S := by
  have := nontrivial_euclideanSpace_of_pos' hn
  rw [crtSubcodeMinDist_def]; exact ZLattice.minNorm_pos (crtSubcodeLattice p C S)
/-- Antitonicity of `ZLattice.minNorm` under sublattice inclusion $L_2 \le L_1$. -/
private theorem minNorm_anti_of_le {n : ℕ} (hn : 0 < n)
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hle : L₂ ≤ L₁) : ZLattice.minNorm L₁ ≤ ZLattice.minNorm L₂ := by
  have := nontrivial_euclideanSpace_of_pos' hn
  obtain ⟨v, hvL₂, hv0, hnorm⟩ := ZLattice.exists_mem_ne_zero_norm_eq_minNorm L₂
  exact (ZLattice.minNorm_le_norm (hle hvL₂) hv0).trans_eq hnorm
/-- Lower bound on the subcode lattice minimum distance: $d_0 \le d_S$. -/
theorem crtMinDist_le_crtSubcodeMinDist {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (S : Finset (Fin r)) (hn : 0 < n) : crtMinDist p C ≤ crtSubcodeMinDist p C S := by
  rw [crtMinDist_def, crtSubcodeMinDist_def]
  exact minNorm_anti_of_le hn (crtSubcodeLattice_le_constructionPiALattice p C S)
/-- Upper bound on the subcode lattice minimum distance:
$d_S \le \left(\prod_{j \in S} p_j\right) d_0$. -/
theorem crtSubcodeMinDist_le_subProdMod_mul_crtMinDist {r n : ℕ} (p : Fin r → ℕ)
    [∀ j : Fin r, NeZero (p j)] (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (S : Finset (Fin r)) (hn : 0 < n) :
    crtSubcodeMinDist p C S ≤ (subProdMod p S : ℝ) * crtMinDist p C := by
  have := nontrivial_euclideanSpace_of_pos' hn
  have hc_pos : (0 : ℝ) < (subProdMod p S : ℝ) := Nat.cast_pos.mpr (subProdMod_pos p S)
  have : NeZero (subProdMod p S : ℝ) := ⟨hc_pos.ne'⟩
  let Λ := constructionPiALattice p C; let ΛS := crtSubcodeLattice p C S
  have hle : (subProdMod p S : ℝ) • Λ ≤ ΛS :=
    smul_subProdMod_constructionPiALattice_le_crtSubcodeLattice p C S
  have hsim : (((subProdMod p S : ℝ) • Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) =
      (subProdMod p S : ℝ) • ((LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) ''
        (Λ : Set (EuclideanSpace ℝ (Fin n)))) := by simp
  have hmin := ZLattice.minNorm_eq_mul_of_similarity
    (L₁ := (subProdMod p S : ℝ) • Λ) (L₂ := Λ) hc_pos hsim
  rw [crtSubcodeMinDist_def, crtMinDist_def]
  change ZLattice.minNorm ΛS ≤ (subProdMod p S : ℝ) * ZLattice.minNorm Λ
  rw [← hmin]; exact minNorm_anti_of_le hn hle
/-- Two-sided minimum distance sandwich:
$d_0 \le d_S \le \left(\prod_{j \in S} p_j\right) d_0$. -/
theorem crtMinDist_le_and_crtSubcodeMinDist_le {r n : ℕ} (p : Fin r → ℕ)
    [∀ j : Fin r, NeZero (p j)] (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (S : Finset (Fin r)) (hn : 0 < n) :
    crtMinDist p C ≤ crtSubcodeMinDist p C S ∧
      crtSubcodeMinDist p C S ≤ (subProdMod p S : ℝ) * crtMinDist p C :=
  ⟨crtMinDist_le_crtSubcodeMinDist p C S hn,
    crtSubcodeMinDist_le_subProdMod_mul_crtMinDist p C S hn⟩
/-- When every component code $\mathcal{C}_j$ is the full space $\top = \mathbb{Z}_{p_j}^n$
($k_j = n$), the CRT combined code is $\top = \mathbb{Z}_q^n$. -/
@[simp, grind =] theorem crtCode_top {r n : ℕ} (p : Fin r → ℕ) :
    crtCode p (fun _ ↦ (⊤ : Submodule (ZMod _) (Fin n → ZMod _))) = ⊤ := by ext x; simp
/-- When every component code $\mathcal{C}_j$ is $\top = \mathbb{Z}_{p_j}^n$ ($k_j = n$),
the Construction $\pi_A$ lattice $\Lambda$ equals the standard integer lattice $\mathbb{Z}^n$,
recovering the Natarajan et al. lattice index code on $\mathbb{Z}^n$. -/
@[simp, grind =] theorem constructionPiALattice_top {r n : ℕ} (p : Fin r → ℕ) :
    constructionPiALattice p (fun _ ↦ (⊤ : Submodule (ZMod _) (Fin n → ZMod _))) =
      stdEuclideanLattice n := by
  rw [constructionPiALattice_def, crtCode_top, constructionALattice_top]
/-- If pairwise coprime moduli $p_j$ ($j \in S$) all divide an integer $a$, then their product
`subProdMod p S` divides $a$. -/
private theorem subProdMod_intCast_dvd_of_forall_dvd {r : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (S : Finset (Fin r)) {a : ℤ}
    (ha : ∀ j ∈ S, (p j : ℤ) ∣ a) : (subProdMod p S : ℤ) ∣ a := by
  classical
  rw [subProdMod_def]
  induction S using Finset.induction_on with
  | empty => simp
  | insert j T hjT ih =>
    rw [Finset.prod_insert hjT, Nat.cast_mul]
    have hcop : Nat.Coprime (p j) (∏ k ∈ T, p k) :=
      Nat.Coprime.prod_right fun k hk ↦ hp fun hjk ↦ hjT (hjk ▸ hk)
    have h1 : p j ∣ a.natAbs := Int.natCast_dvd.mp (ha j (Finset.mem_insert_self j T))
    have h2 : (∏ k ∈ T, p k) ∣ a.natAbs :=
      Int.natCast_dvd.mp (ih fun k hk ↦ ha k (Finset.mem_insert_of_mem hk))
    exact Int.natCast_dvd.mpr (by simpa [Nat.cast_mul] using hcop.mul_dvd_of_dvd_of_dvd h1 h2)
/-- When every component code $\mathcal{C}_j$ is $\top = \mathbb{Z}_{p_j}^n$ and $p_1, \dots, p_r$
are pairwise coprime, the subcode lattice $\Lambda_{S^c}$ equals
$\left(\prod_{j \in S} p_j\right)\mathbb{Z}^n$. -/
theorem crtSubcodeLattice_top_eq_smul_stdEuclideanLattice {r n : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (S : Finset (Fin r)) :
    crtSubcodeLattice p (fun _ ↦ (⊤ : Submodule (ZMod _) (Fin n → ZMod _))) S =
      (subProdMod p S : ℝ) • stdEuclideanLattice n := by
  refine le_antisymm ?_ ?_
  · intro x hx; rw [crtSubcodeLattice_def, mem_constructionALattice_iff] at hx
    obtain ⟨z, hz, rfl⟩ := hx; rw [mem_crtSubcodeZero_iff] at hz
    have hdvd : ∀ i : Fin n, (subProdMod p S : ℤ) ∣ z i := fun i ↦
      subProdMod_intCast_dvd_of_forall_dvd hp S fun j hj ↦ by
        have hzi : (z i : ZMod (p j)) = 0 := by
          have h0 := congrFun (hz.1 j hj) i; rwa [crtProj_intCast, Pi.zero_apply] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) (p j)).mp hzi
    choose w hw using hdvd
    exact mem_smul_stdEuclideanLattice_iff.mpr ⟨w, by ext i; simp [hw i]⟩
  · simpa only [constructionPiALattice_top] using
      smul_subProdMod_constructionPiALattice_le_crtSubcodeLattice p
        (fun _ ↦ (⊤ : Submodule (ZMod _) (Fin n → ZMod _))) S

end SubcodesAndProp1

/-! ### Section IV.B: Side-information rate and upper bounds on side-information gain -/
section SideInfoGainBounds
/-- Side-information rate $R_S = \sum_{j \in S} R_j$ of a CRT lattice index code for receiver
side-information index set $S$. -/
noncomputable def crtSideInfoRate {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) : ℝ :=
  sideInfoRate n (fun j ↦ Nat.card (C j)) S
/-- Definitional unfolding of `crtSideInfoRate`. -/
theorem crtSideInfoRate_def {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    crtSideInfoRate p C S = sideInfoRate n (fun j ↦ Nat.card (C j)) S := by rfl
/-- Total transmission rate $R = \sum_{j=1}^r R_j$ of a CRT lattice index code. -/
noncomputable def crtTotalRate {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) : ℝ :=
  totalTransmissionRate n (fun j ↦ Nat.card (C j))
/-- Definitional unfolding of `crtTotalRate`. -/
theorem crtTotalRate_def {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    crtTotalRate p C = totalTransmissionRate n (fun j ↦ Nat.card (C j)) := by rfl
/-- Expansion of `crtSideInfoRate` as the sum of `crtMessageRate` over $S$. -/
theorem crtSideInfoRate_eq_sum_crtMessageRate {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    crtSideInfoRate p C S = ∑ j ∈ S, crtMessageRate p C j := by
  rw [crtSideInfoRate_def, sideInfoRate_def]; rfl
/-- Expansion of `crtTotalRate` as the sum of `crtMessageRate` over all $j : \mathrm{Fin}\ r$. -/
theorem crtTotalRate_eq_sum_crtMessageRate {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    crtTotalRate p C = ∑ j : Fin r, crtMessageRate p C j := by
  rw [crtTotalRate_def, totalTransmissionRate_def]; rfl
/-- At $S = \emptyset$, the CRT side-information rate vanishes. -/
@[simp, grind =] theorem crtSideInfoRate_empty {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    crtSideInfoRate p C ∅ = 0 := sideInfoRate_empty n (fun j ↦ Nat.card (C j))
/-- At $S = \mathrm{univ}$, the CRT side-information rate equals the total transmission rate. -/
@[simp, grind =] theorem crtSideInfoRate_univ {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    crtSideInfoRate p C Finset.univ = crtTotalRate p C := by
  rw [crtSideInfoRate_def, crtTotalRate_def, sideInfoRate_univ]
/-- For nonzero moduli $p_j$, the CRT side-information rate is nonnegative. -/
theorem crtSideInfoRate_nonneg {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    0 ≤ crtSideInfoRate p C S := by
  rw [crtSideInfoRate_eq_sum_crtMessageRate]; refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [crtMessageRate_def, messageRate_def]
  exact mul_nonneg (by positivity)
    (Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.card_pos (α := C j)))
/-- Product-of-cardinalities formula for the CRT side-information rate:
$R_S = \frac{1}{n} \log_2 \left(\prod_{j \in S} |\mathcal{C}_j|\right)$. -/
theorem crtSideInfoRate_eq_logb_prod {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    crtSideInfoRate p C S = (1 / (n : ℝ)) * Real.logb 2 (∏ j ∈ S, (Nat.card (C j) : ℝ)) := by
  rw [crtSideInfoRate_def, sideInfoRate_def]; simp only [messageRate_def, ← Finset.mul_sum]
  congr 1; rw [Real.logb_prod _ _ fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.card_pos (α := C j)).ne']
/-- Total transmission rate in terms of the combined code cardinality:
$R = \frac{1}{n} \log_2 |\mathcal{C}|$. -/
theorem crtTotalRate_eq_logb_card_crtCode {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    crtTotalRate p C = (1 / (n : ℝ)) * Real.logb 2 (Nat.card (crtCode p C) : ℝ) := by
  rw [← crtSideInfoRate_univ, crtSideInfoRate_eq_logb_prod, card_crtCode hp C, Nat.cast_prod]
/-- Total transmission rate in terms of the quotient lattice cardinality:
$R = \frac{1}{n} \log_2 |\Lambda / q\mathbb{Z}^n|$. -/
theorem crtTotalRate_eq_logb_card_quotient {r n : ℕ} {p : Fin r → ℕ} [∀ j : Fin r, NeZero (p j)]
    (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) :
    crtTotalRate p C = (1 / (n : ℝ)) * Real.logb 2 (Nat.card (constructionPiALattice p C ⧸
      ((prodMod p : ℝ) • stdEuclideanLattice n).submoduleOf
        (constructionPiALattice p C)) : ℝ) := by
  rw [crtTotalRate_eq_logb_card_crtCode hp C, card_quotient_constructionPiALattice hp C,
    card_crtCode hp C]
/-- Complement subtraction identity for the CRT side-information rate:
$R_S = R - \sum_{j \in S^c} R_j$. -/
theorem crtSideInfoRate_eq_sub_compl {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    crtSideInfoRate p C S = crtTotalRate p C - ∑ j ∈ Sᶜ, crtMessageRate p C j := by
  rw [crtSideInfoRate_def, crtTotalRate_def, sideInfoRate_eq_sub_compl, sideInfoRate_def]; rfl
/-- Covolume ratio formula for the CRT side-information rate:
$R_S = \frac{1}{n} \log_2\left(\mathrm{vol}(\Lambda_{S^c}) / \mathrm{vol}(\Lambda)\right)$. -/
theorem crtSideInfoRate_eq_logb_covolume_div {r n : ℕ} {p : Fin r → ℕ}
    [∀ j : Fin r, NeZero (p j)] (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    crtSideInfoRate p C S = (1 / (n : ℝ)) * Real.logb 2
      (ZLattice.covolume (crtSubcodeLattice p C S) /
        ZLattice.covolume (constructionPiALattice p C)) := by
  rw [crtSideInfoRate_eq_logb_prod, covolume_crtSubcodeLattice_div_covolume hp C S]
/-- Side-information gain $\Gamma(\mathcal{C}, S) = 10 \log_{10}(d_S^2 / d_0^2) / R_S$ of a CRT
lattice index code for receiver side-information set $S$. -/
noncomputable def crtSideInfoGain {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) : ℝ :=
  sideInfoGain (crtMinDist p C) (crtSubcodeMinDist p C S) (crtSideInfoRate p C S)
/-- Definitional unfolding of `crtSideInfoGain`. -/
theorem crtSideInfoGain_def {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    crtSideInfoGain p C S =
      sideInfoGain (crtMinDist p C) (crtSubcodeMinDist p C S) (crtSideInfoRate p C S) := by rfl
/-- Overall side-information gain $\Gamma(\mathcal{C}) = \min_{S \in \mathcal{S}}
\Gamma(\mathcal{C}, S)$ of a CRT lattice index code across a family of receivers $\mathcal{S}$. -/
noncomputable def crtOverallSideInfoGain {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (receivers : Set (Finset (Fin r))) : ℝ :=
  overallSideInfoGain (crtSideInfoGain p C) receivers
/-- Definitional unfolding of `crtOverallSideInfoGain`. -/
theorem crtOverallSideInfoGain_def {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (receivers : Set (Finset (Fin r))) :
    crtOverallSideInfoGain p C receivers =
      overallSideInfoGain (crtSideInfoGain p C) receivers := by rfl
/-- Algebraic expression for `crtSideInfoGain`:
$\Gamma(\mathcal{C}, S) = (20 \log_{10}(d_S / d_0)) / R_S$. -/
theorem crtSideInfoGain_eq {r n : ℕ} (p : Fin r → ℕ)
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)) :
    crtSideInfoGain p C S = (20 * Real.logb 10 (crtSubcodeMinDist p C S / crtMinDist p C)) /
      crtSideInfoRate p C S :=
  sideInfoGain_eq (crtMinDist p C) (crtSubcodeMinDist p C S) (crtSideInfoRate p C S)
/-- For $n > 0$ and nonzero moduli $p_j$, the CRT side-information gain is nonnegative. -/
theorem crtSideInfoGain_nonneg {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (S : Finset (Fin r)) (hn : 0 < n) : 0 ≤ crtSideInfoGain p C S := by
  rw [crtSideInfoGain_eq p C S]
  have hdiv : 1 ≤ crtSubcodeMinDist p C S / crtMinDist p C :=
    (one_le_div (crtMinDist_pos p C hn)).mpr (crtMinDist_le_crtSubcodeMinDist p C S hn)
  exact div_nonneg (mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hdiv))
    (crtSideInfoRate_nonneg p C S)
/-- Base-change identity $\log_{10} x = \log_{10} 2 \cdot \log_2 x$. -/
private theorem logb_ten_eq_logb_ten_two_mul_logb_two (x : ℝ) :
    Real.logb 10 x = Real.logb 10 2 * Real.logb 2 x := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [Real.logb]; field_simp
/-- If the centre density of $\Lambda$ is at least that of $\Lambda_{S^c}$
($\delta(\Lambda_{S^c}) \le \delta(\Lambda)$), then
$(d_S / d_0)^n \le \mathrm{vol}(\Lambda_{S^c}) / \mathrm{vol}(\Lambda)$. -/
theorem crtSubcodeMinDist_div_crtMinDist_pow_le_covolume_div {r n : ℕ} (p : Fin r → ℕ)
    [∀ j : Fin r, NeZero (p j)] (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (S : Finset (Fin r)) (hn : 0 < n)
    (hδ : centerDensity (crtSubcodeLattice p C S) ≤
      centerDensity (constructionPiALattice p C)) :
    (crtSubcodeMinDist p C S / crtMinDist p C) ^ n ≤
      ZLattice.covolume (crtSubcodeLattice p C S) /
        ZLattice.covolume (constructionPiALattice p C) := by
  rw [centerDensity_def, centerDensity_def, ← crtSubcodeMinDist_def, ← crtMinDist_def] at hδ
  have hd0 : 0 < crtMinDist p C := crtMinDist_pos p C hn
  have hcov0 : 0 < ZLattice.covolume (constructionPiALattice p C) :=
    ZLattice.covolume_pos (constructionPiALattice p C) volume
  have hcovS : 0 < ZLattice.covolume (crtSubcodeLattice p C S) :=
    ZLattice.covolume_pos (crtSubcodeLattice p C S) volume
  have hpow0 : 0 < (crtMinDist p C / 2) ^ n := pow_pos (half_pos hd0) n
  have hratio : (crtSubcodeMinDist p C S / crtMinDist p C) ^ n =
      (crtSubcodeMinDist p C S / 2) ^ n / (crtMinDist p C / 2) ^ n := by
    rw [← div_pow, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hratio]; rw [div_le_div_iff₀ hcovS hcov0] at hδ
  rw [div_le_div_iff₀ hpow0 hcov0]; linarith
/-- If $\delta(\Lambda_{S^c}) \le \delta(\Lambda)$ and $p_1, \dots, p_r$ are pairwise coprime, then
$\log_2(d_S / d_0) \le R_S$. -/
theorem logb_two_crtSubcodeMinDist_div_le_crtSideInfoRate {r n : ℕ} {p : Fin r → ℕ}
    [∀ j : Fin r, NeZero (p j)] (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (S : Finset (Fin r)) (hn : 0 < n)
    (hδ : centerDensity (crtSubcodeLattice p C S) ≤
      centerDensity (constructionPiALattice p C)) :
    Real.logb 2 (crtSubcodeMinDist p C S / crtMinDist p C) ≤ crtSideInfoRate p C S := by
  have hd0 : 0 < crtMinDist p C := crtMinDist_pos p C hn
  have hdS : 0 < crtSubcodeMinDist p C S := crtSubcodeMinDist_pos p C S hn
  have hdiv_pos : 0 < crtSubcodeMinDist p C S / crtMinDist p C := div_pos hdS hd0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow := crtSubcodeMinDist_div_crtMinDist_pow_le_covolume_div p C S hn hδ
  have hlog := Real.logb_le_logb_of_le one_lt_two (pow_pos hdiv_pos n) hpow
  rw [Real.logb_pow] at hlog
  rw [crtSideInfoRate_eq_logb_covolume_div hp C S, one_div_mul_eq_div, le_div_iff₀' hn_pos]
  exact hlog
/-- Centre-density upper bound on the receiver side-information gain: if
$\delta(\Lambda_{S^c}) \le \delta(\Lambda)$ and $R_S > 0$, then
$\Gamma(\mathcal{C}, S) \le 20 \log_{10} 2 \approx 6.02\ \mathrm{dB/bit/dim}$. -/
theorem crtSideInfoGain_le_of_centerDensity_le {r n : ℕ} {p : Fin r → ℕ}
    [∀ j : Fin r, NeZero (p j)] (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (S : Finset (Fin r)) (hn : 0 < n)
    (hδ : centerDensity (crtSubcodeLattice p C S) ≤
      centerDensity (constructionPiALattice p C)) (hRS : 0 < crtSideInfoRate p C S) :
    crtSideInfoGain p C S ≤ 20 * Real.logb 10 2 := by
  rw [crtSideInfoGain_eq p C S, logb_ten_eq_logb_ten_two_mul_logb_two, ← mul_assoc,
    div_le_iff₀ hRS]
  have h20 : 0 ≤ 20 * Real.logb 10 2 :=
    mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by norm_num))
  exact mul_le_mul_of_nonneg_left
    (logb_two_crtSubcodeMinDist_div_le_crtSideInfoRate hp C S hn hδ) h20
/-- Centre-density upper bound on the overall side-information gain: if any receiver
$S \in \mathcal{S}$ satisfies $\delta(\Lambda_{S^c}) \le \delta(\Lambda)$ and $R_S > 0$, then
$\Gamma(\mathcal{C}) \le 20 \log_{10} 2$. -/
theorem crtOverallSideInfoGain_le_of_centerDensity_le {r n : ℕ} {p : Fin r → ℕ}
    [∀ j : Fin r, NeZero (p j)] (hp : Pairwise (Nat.Coprime on p))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    {receivers : Set (Finset (Fin r))} {S : Finset (Fin r)} (hS : S ∈ receivers) (hn : 0 < n)
    (hδ : centerDensity (crtSubcodeLattice p C S) ≤
      centerDensity (constructionPiALattice p C)) (hRS : 0 < crtSideInfoRate p C S) :
    crtOverallSideInfoGain p C receivers ≤ 20 * Real.logb 10 2 := by
  have hbdd : BddBelow (crtSideInfoGain p C '' receivers) :=
    ⟨0, by rintro _ ⟨T, -, rfl⟩; exact crtSideInfoGain_nonneg p C T hn⟩
  rw [crtOverallSideInfoGain_def, overallSideInfoGain_def]
  exact (csInf_le hbdd ⟨S, hS, rfl⟩).trans (crtSideInfoGain_le_of_centerDensity_le hp C S hn hδ hRS)
/-- When all component codes $\mathcal{C}_j$ for $j \in S$ have the same rank $k$ over prime moduli
$p_j$, the side-information rate satisfies
$R_S = \log_2\left(\left(\prod_{j \in S} p_j\right)^{k / n}\right)$. -/
theorem crtSideInfoRate_same_rank {r n k : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r))
    (hk : ∀ j ∈ S, Module.finrank (ZMod (p j)) (C j) = k) :
    crtSideInfoRate p C S = Real.logb 2 ((subProdMod p S : ℝ) ^ ((k : ℝ) / (n : ℝ))) := by
  have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
  have hpS_pos : (0 : ℝ) < (subProdMod p S : ℝ) := Nat.cast_pos.mpr (subProdMod_pos p S)
  rw [crtSideInfoRate_eq_logb_prod, Real.logb_rpow_eq_mul_logb_of_pos hpS_pos]
  have hprod : (∏ j ∈ S, (Nat.card (C j) : ℝ)) = (subProdMod p S : ℝ) ^ k := by
    rw [subProdMod_def, Nat.cast_prod,
      ← Finset.prod_pow]; refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [card_component_code_eq_pow_finrank (hp j) (C j), hk j hj, Nat.cast_pow]
  rw [hprod, Real.logb_pow]; ring
/-- Multiplicative form of the same-rank side-information rate:
$R_S = \frac{k}{n} \log_2\left(\prod_{j \in S} p_j\right)$. -/
theorem crtSideInfoRate_same_rank_eq_mul_logb {r n k : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r))
    (hk : ∀ j ∈ S, Module.finrank (ZMod (p j)) (C j) = k) :
    crtSideInfoRate p C S = ((k : ℝ) / (n : ℝ)) * Real.logb 2 (subProdMod p S : ℝ) := by
  have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
  rw [crtSideInfoRate_same_rank hp C S hk,
    Real.logb_rpow_eq_mul_logb_of_pos (Nat.cast_pos.mpr (subProdMod_pos p S))]
/-- For prime moduli $p_j$ and a nonempty subset $S$, $\prod_{j \in S} p_j > 1$. -/
theorem one_lt_subProdMod_of_prime {r : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) {S : Finset (Fin r)} (hS : S.Nonempty) :
    1 < subProdMod p S := by
  obtain ⟨j₀, hj₀⟩ := hS; rw [subProdMod_def, ← Finset.mul_prod_erase S p hj₀]
  have hj₀_gt : 1 < p j₀ := (hp j₀).one_lt
  have herase_pos : 0 < ∏ j ∈ S.erase j₀, p j := Finset.prod_pos fun j _ ↦ (hp j).pos
  nlinarith
/-- When all component codes $\mathcal{C}_j$ ($j \in S$) have positive rank $k > 0$ over prime
moduli $p_j$, $n > 0$, and $S$ is nonempty, the side-information rate $R_S$ is strictly positive. -/
theorem crtSideInfoRate_same_rank_pos {r n k : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    {S : Finset (Fin r)} (hS : S.Nonempty) (hn : 0 < n) (hk_pos : 0 < k)
    (hk : ∀ j ∈ S, Module.finrank (ZMod (p j)) (C j) = k) :
    0 < crtSideInfoRate p C S := by
  rw [crtSideInfoRate_same_rank_eq_mul_logb hp C S hk]
  have hpS_gt : (1 : ℝ) < (subProdMod p S : ℝ) := by exact_mod_cast one_lt_subProdMod_of_prime hp hS
  exact mul_pos (div_pos (Nat.cast_pos.mpr hk_pos) (Nat.cast_pos.mpr hn))
    (Real.logb_pos one_lt_two hpS_gt)
/-- Logarithmic upper bound on the minimum distance ratio:
$\log_{10}(d_S / d_0) \le \log_{10}\left(\prod_{j \in S} p_j\right)$. -/
theorem logb_ten_crtSubcodeMinDist_div_le {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    (S : Finset (Fin r)) (hn : 0 < n) :
    Real.logb 10 (crtSubcodeMinDist p C S / crtMinDist p C) ≤
      Real.logb 10 (subProdMod p S : ℝ) := by
  have hd0 : 0 < crtMinDist p C := crtMinDist_pos p C hn
  have hdiv_le : crtSubcodeMinDist p C S / crtMinDist p C ≤ (subProdMod p S : ℝ) :=
    (div_le_iff₀ hd0).mpr (crtSubcodeMinDist_le_subProdMod_mul_crtMinDist p C S hn)
  exact Real.logb_le_logb_of_le (by norm_num) (div_pos (crtSubcodeMinDist_pos p C S hn) hd0) hdiv_le
/-- Simplification of the logarithmic ratio in the same-rank side-information gain upper bound:
$20 \log_{10} 2 \cdot \frac{\log_{10}\left(\prod_{j \in S} p_j\right)}
{\log_{10}\left(\left(\prod_{j \in S} p_j\right)^{k / n}\right)} =
\frac{n}{k} \cdot 20 \log_{10} 2$. -/
theorem twenty_logb_two_mul_logb_div_logb_rpow_eq {r n k : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) {S : Finset (Fin r)} (hS : S.Nonempty)
    (hn : 0 < n) (hk_pos : 0 < k) :
    (20 * Real.logb 10 2) * (Real.logb 10 (subProdMod p S : ℝ) /
        Real.logb 10 ((subProdMod p S : ℝ) ^ ((k : ℝ) / (n : ℝ)))) =
      ((n : ℝ) / (k : ℝ)) * (20 * Real.logb 10 2) := by
  have hpS_gt : (1 : ℝ) < (subProdMod p S : ℝ) := by exact_mod_cast one_lt_subProdMod_of_prime hp hS
  have hpS_pos : (0 : ℝ) < (subProdMod p S : ℝ) := zero_lt_one.trans hpS_gt
  have hlog_ne : Real.logb 10 (subProdMod p S : ℝ) ≠ 0 := (Real.logb_pos (by norm_num) hpS_gt).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  rw [Real.logb_rpow_eq_mul_logb_of_pos hpS_pos]; field_simp
/-- Ratio-of-logarithms upper bound on the side-information gain for same-rank codes:
$\Gamma(\mathcal{C}, S) \le 20 \log_{10} 2 \cdot \frac{\log_{10}\left(\prod_{j \in S} p_j\right)}
{\log_{10}\left(\left(\prod_{j \in S} p_j\right)^{k / n}\right)}$. -/
theorem crtSideInfoGain_le_ratio_same_rank {r n k : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    {S : Finset (Fin r)} (hS : S.Nonempty) (hn : 0 < n) (hk_pos : 0 < k)
    (hk : ∀ j ∈ S, Module.finrank (ZMod (p j)) (C j) = k) :
    crtSideInfoGain p C S ≤ (20 * Real.logb 10 2) * (Real.logb 10 (subProdMod p S : ℝ) /
        Real.logb 10 ((subProdMod p S : ℝ) ^ ((k : ℝ) / (n : ℝ)))) := by
  have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
  have hRS_pos : 0 < crtSideInfoRate p C S := crtSideInfoRate_same_rank_pos hp C hS hn hk_pos hk
  have hlog2_pos : 0 < Real.logb 10 2 := Real.logb_pos (by norm_num) one_lt_two
  have hdenom : Real.logb 10 ((subProdMod p S : ℝ) ^ ((k : ℝ) / (n : ℝ))) =
      Real.logb 10 2 * crtSideInfoRate p C S := by
    rw [logb_ten_eq_logb_ten_two_mul_logb_two, crtSideInfoRate_same_rank hp C S hk]
  rw [crtSideInfoGain_eq p C S, hdenom]
  have hrew : (20 * Real.logb 10 2) *
      (Real.logb 10 (subProdMod p S : ℝ) / (Real.logb 10 2 * crtSideInfoRate p C S)) =
      (20 * Real.logb 10 (subProdMod p S : ℝ)) / crtSideInfoRate p C S := by
    have hlog2_ne : Real.logb 10 2 ≠ 0 := hlog2_pos.ne'
    have hRS_ne : crtSideInfoRate p C S ≠ 0 := hRS_pos.ne'; field_simp
  rw [hrew]; exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (logb_ten_crtSubcodeMinDist_div_le p C S hn) (by positivity))
    hRS_pos.le
/-- Same-rank upper bound on the receiver side-information gain: when every component code
$\mathcal{C}_j$ ($j \in S$) has rank $k > 0$ over prime modulus $p_j$,
$\Gamma(\mathcal{C}, S) \le \frac{n}{k} \cdot 20 \log_{10} 2$. -/
theorem crtSideInfoGain_le_same_rank {r n k : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    {S : Finset (Fin r)} (hS : S.Nonempty) (hn : 0 < n) (hk_pos : 0 < k)
    (hk : ∀ j ∈ S, Module.finrank (ZMod (p j)) (C j) = k) :
    crtSideInfoGain p C S ≤ ((n : ℝ) / (k : ℝ)) * (20 * Real.logb 10 2) :=
  (crtSideInfoGain_le_ratio_same_rank hp C hS hn hk_pos hk).trans_eq
    (twenty_logb_two_mul_logb_div_logb_rpow_eq hp hS hn hk_pos)
/-- Same-rank upper bound on the overall side-information gain: when every component code
$\mathcal{C}_j$ ($j \in S$) for some nonempty receiver set $S \in \mathcal{S}$ has rank $k > 0$
over prime modulus $p_j$,
$\Gamma(\mathcal{C}) \le \frac{n}{k} \cdot 20 \log_{10} 2$. -/
theorem crtOverallSideInfoGain_le_same_rank {r n k : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j))
    (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
    {receivers : Set (Finset (Fin r))} {S : Finset (Fin r)}
    (hS_mem : S ∈ receivers) (hS : S.Nonempty) (hn : 0 < n) (hk_pos : 0 < k)
    (hk : ∀ j ∈ S, Module.finrank (ZMod (p j)) (C j) = k) :
    crtOverallSideInfoGain p C receivers ≤ ((n : ℝ) / (k : ℝ)) * (20 * Real.logb 10 2) := by
  have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
  have hbdd : BddBelow (crtSideInfoGain p C '' receivers) :=
    ⟨0, by rintro _ ⟨T, -, rfl⟩; exact crtSideInfoGain_nonneg p C T hn⟩
  rw [crtOverallSideInfoGain_def, overallSideInfoGain_def]
  exact (csInf_le hbdd ⟨S, hS_mem, rfl⟩).trans (crtSideInfoGain_le_same_rank hp C hS hn hk_pos hk)
/-- Non-degenerate joint-hypothesis witness instantiating `crtOverallSideInfoGain_le_same_rank`
for $r = 2$, $n = 2$, $k = 1$, $p = (2, 5)$, $\mathcal{C}_0 = \mathrm{span}_{\mathbb{Z}_2}\{(1,
1)\}$,
$\mathcal{C}_1 = \mathrm{span}_{\mathbb{Z}_5}\{(1, 2)\}$, and
$\mathcal{S} = \{S \subseteq \{0, 1\} : S \ne \emptyset,\ S^c \ne \emptyset\}$. -/
theorem nonvacuity_crtOverallSideInfoGain_same_rank :
    let p : Fin 2 → ℕ := ![2, 5]
    let C : ∀ j : Fin 2, Submodule (ZMod (p j)) (Fin 2 → ZMod (p j)) := fun j ↦
      Submodule.span (ZMod (p j)) {fun i : Fin 2 ↦ ((![![1, 1], ![1, 2]] j i : ℕ) : ZMod (p j))}
    let receivers : Set (Finset (Fin 2)) := {S : Finset (Fin 2) | S.Nonempty ∧ Sᶜ.Nonempty}
    (∀ j : Fin 2, Nat.Prime (p j)) ∧ Function.Injective p ∧
      ({0} : Finset (Fin 2)) ∈ receivers ∧ ({0} : Finset (Fin 2)).Nonempty ∧
      (∀ j : Fin 2, Module.finrank (ZMod (p j)) (C j) = 1) ∧
      Module.Free (ZMod (prodMod p)) (crtCode p C) ∧
      crtOverallSideInfoGain p C receivers ≤ ((2 : ℝ) / (1 : ℝ)) * (20 * Real.logb 10 2) := by
  dsimp only
  set p : Fin 2 → ℕ := ![2, 5]
  set C : ∀ j : Fin 2, Submodule (ZMod (p j)) (Fin 2 → ZMod (p j)) := fun j ↦
    Submodule.span (ZMod (p j)) {fun i : Fin 2 ↦ ((![![1, 1], ![1, 2]] j i : ℕ) : ZMod (p j))}
  set receivers : Set (Finset (Fin 2)) := {S : Finset (Fin 2) | S.Nonempty ∧ Sᶜ.Nonempty}
  have hp : ∀ j : Fin 2, Nat.Prime (p j) := fun j ↦ by fin_cases j <;> decide
  have hinj : Function.Injective p := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  have hS_mem : ({0} : Finset (Fin 2)) ∈ receivers := ⟨by decide, by decide⟩
  have hS_ne : ({0} : Finset (Fin 2)).Nonempty := by decide
  have hrank : ∀ j : Fin 2, Module.finrank (ZMod (p j)) (C j) = 1 := fun j ↦ by
    have : Fact (Nat.Prime (p j)) := ⟨hp j⟩
    refine finrank_span_singleton fun h ↦ ?_
    have h0 := congrFun h 0
    fin_cases j <;> [exact (by decide : (1 : ZMod 2) ≠ 0) h0; exact (by decide : (1 : ZMod 5) ≠
      0) h0]
  have hbound : crtOverallSideInfoGain p C receivers ≤
      ((2 : ℝ) / (1 : ℝ)) * (20 * Real.logb 10 2) := by
    simpa using crtOverallSideInfoGain_le_same_rank (n := 2) (k := 1)
      hp C hS_mem hS_ne (by norm_num) (by norm_num) (fun j _ ↦ hrank j)
  exact ⟨hp, hinj, hS_mem, hS_ne, hrank,
    (free_crtCode_iff_same_finrank hp hinj C).mpr ⟨1, hrank⟩, hbound⟩
end SideInfoGainBounds
end Papers.arxiv_2501_14921
