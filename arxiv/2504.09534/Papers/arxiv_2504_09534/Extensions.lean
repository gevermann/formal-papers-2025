module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily J. King, Dustin G. Mixon, "The
   impossibility of extending the Naimark complement", arXiv:2504.09534,
   https://arxiv.org/abs/2504.09534. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2504_09534.Background
public import Papers.arxiv_2504_09534.StrataManifold
public import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine

import PaperLib.Topology.Grassmannian.Connectedness
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.WellFoundedSet
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Extensions of the Naimark Complement on Positive-Semidefinite Strata

This module formalizes under standard Lean axioms the extension theory of the Naimark complement
from `\mathrm{P}(n)` to `\mathrm{S}(n)` for Emily J. King and Dustin G. Mixon, *The impossibility
of extending the Naimark complement*, `arXiv:2504.09534`:

1. **Inclusion `\mathrm{P}(n) \subseteq \mathrm{S}(n)` and connected components**:
   `orthProjToPsd`, trace-rank clopenness, and the decomposition of `orthProjSet n` and
   `orthProjSetK ℂ n` into `n - 1` connected components indexed by rank (`2 ≤ n`).
2. **Extension properties and stratum homeomorphisms**:
   `IsNaimarkExtension`, `IsStratumContinuous`, `IsGale`, `IsGale.rank_eq`, and
   `stratumHomeomorphOfExtension : psdRankStratum 𝕜 n d ≃ₜ psdRankStratum 𝕜 n (n - d)`.
3. **Largest-eigenvalue extension (`casazzaExtension`)**:
   `maxEigenvalue`, `E(A) = \lambda_{\max}(A) I - A` satisfying `IsNaimarkExtension`, global
   continuity, and involutivity, Gale duality at `n = 2` via `psdSet_two_eq_smul_orthProjSetK`, and
   failure of `IsGale` for `2 < n`.
4. **Kernel projection extension (`kerProjExtension`) and Davis–Kahan `\sin\Theta`**:
   `A ↦ kerProj A` satisfying `IsNaimarkExtension` and `IsGale`, failure of involutivity (`2 ≤ n`),
   `dthEigenvalue`, `‖kerProj A - kerProj B‖_F = \sqrt{2} ‖\sin\Theta‖_F`, the Davis–Kahan bound
   `‖\sin\Theta‖_F ≤ ‖A - B‖_F / \lambda_d(A)`, and `IsStratumContinuous`.
5. **Matroid fibers and the Schröder–Bernstein extension (`schroederBernsteinExtension`)**:
   `matroidSet 𝕜 n`, continuum cardinality of `matroidFiber M \ orthProjSetK 𝕜 n`, and the
   dual-orbit Schröder–Bernstein construction satisfying `IsNaimarkExtension`, involutivity, and
   `IsGale`.

## Main declarations

* Inclusion & components: `orthProjRankSet_subset_psdRankStratum`, `orthProjSetK_subset_psdSet`,
  `orthProjToPsd`, `connectedComponent_orthProjSet_eq`, `connectedComponent_orthProjSet_complex_eq`,
  `ncard_connectedComponents_orthProjSet`.
* Extension predicates & homeomorphisms: `IsNaimarkExtension`, `IsStratumContinuous`, `IsGale`,
  `IsGale.rank_eq`, `stratumHomeomorphOfExtension`.
* Case I (`casazzaExtension`): `maxEigenvalue`, `casazzaExtension`,
  `maxEigenvalue_casazzaExtension`, `psdSet_two_eq_smul_orthProjSetK`,
  `isGale_casazzaExtension_two`, `lt_rank_casazzaExtension_of_two_pos_eigenvalues`,
  `not_isGale_casazzaExtension_of_two_lt`.
* Case II (`kerProjExtension` & Davis–Kahan): `kerProjExtension`, `dthEigenvalue`,
  `frobenius_kerProj_sub_eq_sqrt_two_mul_sinThetaFrobenius`,
  `sinThetaFrobenius_ker_le_div_dthEigenvalue`, `frobenius_kerProj_sub_le`,
  `isStratumContinuous_kerProjExtension`.
* Case III (`schroederBernsteinExtension`): `matroidSet`, `matroidFiber`,
  `mk_matroidFiber_diff_orthProjSetK_eq_continuum`, `schroederBernsteinExtension`,
  `isNaimarkExtension_schroederBernsteinExtension`, `involutive_schroederBernsteinExtension`,
  `isGale_schroederBernsteinExtension`.

## Source correspondence

* `NaimarkRev1.tex`, Section 3 (lines 164–188, 206–300): connected
  components of `\mathrm{P}(n)`, extension properties on `\mathrm{S}(n)`, Equation
  `\ref{eq.casazza}`, and Cases I, II, and III of Theorem `\ref{thm.main}`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Module Set Submodule Topology
open scoped Cardinal ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2504_09534

private lemma continuous_sum_finset {X ι M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Inclusion `P(n) ⊆ S(n)` and Connected Components of `P(n)` -/

section InclusionAndComponents

/-- Every rank-`d` orthogonal projection matrix belongs to `psdRankStratum 𝕜 n d`. -/
theorem orthProjRankSet_subset_psdRankStratum {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} :
    orthProjRankSet 𝕜 n d ⊆ psdRankStratum 𝕜 n d := by
  intro P hP
  exact ⟨posSemidef_of_mem_orthProjRankSet hP, (mem_orthProjRankSet_iff.mp hP).2.2⟩

/-- Every nontrivial proper orthogonal projection in `orthProjSetK 𝕜 n` belongs to `psdSet 𝕜 n`. -/
theorem orthProjSetK_subset_psdSet {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    orthProjSetK 𝕜 n ⊆ psdSet 𝕜 n := by
  intro P hP
  obtain ⟨_, _, hne, hlt⟩ := mem_orthProjSetK_iff.mp hP
  exact ⟨posSemidef_of_mem_orthProjSetK hP, hne, hlt⟩

/-- Real specialization: `orthProjSet n` is contained in `psdRankDeficientSet n`. -/
theorem orthProjSet_subset_psdRankDeficientSet {n : ℕ} :
    orthProjSet n ⊆ psdRankDeficientSet n :=
  orthProjSetK_subset_psdSet

/-- Canonical inclusion `orthProjSetK 𝕜 n → psdSet 𝕜 n` of orthogonal projections into `S(n)`. -/
def orthProjToPsd (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (P : orthProjSetK 𝕜 n) : psdSet 𝕜 n :=
  ⟨P.1, orthProjSetK_subset_psdSet P.2⟩
/-- Definitional equation for `orthProjToPsd`. -/
theorem orthProjToPsd_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (P : orthProjSetK 𝕜 n) :
    orthProjToPsd 𝕜 n P = ⟨P.1, orthProjSetK_subset_psdSet P.2⟩ := by rfl
/-- Underlying matrix of `orthProjToPsd 𝕜 n P` is `P.1`. -/
@[simp, grind =] theorem coe_orthProjToPsd {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (P : orthProjSetK 𝕜 n) :
    (orthProjToPsd 𝕜 n P : Matrix (Fin n) (Fin n) 𝕜) = P.1 := by rfl
/-- The canonical inclusion `orthProjToPsd 𝕜 n` is injective. -/
theorem orthProjToPsd_injective (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Function.Injective (orthProjToPsd 𝕜 n) := by
  intro P Q h
  exact Subtype.ext (by
    simpa only [coe_orthProjToPsd] using
      congrArg (Subtype.val : psdSet 𝕜 n → Matrix (Fin n) (Fin n) 𝕜) h)
/-- The canonical inclusion `orthProjToPsd 𝕜 n` is continuous in the subspace topologies. -/
@[fun_prop] theorem continuous_orthProjToPsd (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Continuous (orthProjToPsd 𝕜 n) := by
  exact continuous_subtype_val.subtype_mk _

private lemma rank_pos_of_ne_zero {K m n : Type*} [Field K] [Fintype n] {A : Matrix m n K}
    (hA : A ≠ 0) : 0 < A.rank := by
  refine Nat.pos_of_ne_zero fun hr ↦ hA ?_
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  classical
  ext i j
  have hj : A.mulVecLin (Pi.single j 1) = 0 :=
    (Submodule.mem_bot K).mp (hbot ▸ LinearMap.mem_range_self A.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hj i

private lemma ne_zero_of_rank_pos {K m n : Type*} [Field K] [Fintype n] {A : Matrix m n K}
    (hr : 0 < A.rank) : A ≠ 0 := by rintro rfl; simp at hr

private lemma eigenvalue_eq_zero_or_one_of_isHermitian_isIdempotentElem {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} {P : Matrix (Fin n) (Fin n) 𝕜} (hH : P.IsHermitian) (hI : IsIdempotentElem P)
    (i : Fin n) : hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
  let D : Matrix (Fin n) (Fin n) 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hD : D = Unitary.conjStarAlgAut 𝕜 _ (star hH.eigenvectorUnitary) P :=
    hH.conjStarAlgAut_star_eigenvectorUnitary.symm
  have hDD : D * D = D := by rw [hD, ← map_mul, hI.eq]
  have hii := congrFun (congrFun hDD i) i
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply,
    ← RCLike.ofReal_mul] at hii
  have hreal : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i :=
    RCLike.ofReal_injective hii
  exact (mul_eq_zero.mp (show hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 by linarith)).imp
    id sub_eq_zero.mp

/-- For any Hermitian idempotent matrix `P : Matrix (Fin n) (Fin n) 𝕜`, its trace equals its rank
cast to `𝕜`. -/
theorem trace_eq_rank_of_isHermitian_isIdempotentElem {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} (hH : P.IsHermitian) (hI : IsIdempotentElem P) :
    P.trace = (P.rank : 𝕜) := by
  classical
  have htr : P.trace = ∑ i : Fin n, (hH.eigenvalues i : 𝕜) := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
    rfl
  rw [htr, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hterm (i : Fin n) :
      (hH.eigenvalues i : 𝕜) = if hH.eigenvalues i ≠ 0 then 1 else 0 := by
    rcases eigenvalue_eq_zero_or_one_of_isHermitian_isIdempotentElem hH hI i with h0 | h1
    · simp [h0]
    · simp [h1]
  simp_rw [hterm]
  rw [Finset.sum_boole]

private lemma isClosed_rank_eq_orthProjSetK {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (d : ℕ) :
    IsClosed {Q : orthProjSetK 𝕜 n | Q.1.rank = d} := by
  have heq : {Q : orthProjSetK 𝕜 n | Q.1.rank = d} =
      (fun Q : orthProjSetK 𝕜 n ↦ Q.1.trace) ⁻¹' {(d : 𝕜)} := by
    ext Q
    obtain ⟨hH, hI, _, _⟩ := mem_orthProjSetK_iff.mp Q.2
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      trace_eq_rank_of_isHermitian_isIdempotentElem hH hI]
    exact Nat.cast_inj.symm
  rw [heq]
  have hcont : Continuous (fun Q : orthProjSetK 𝕜 n ↦ Q.1.trace) :=
    continuous_sum_finset Finset.univ fun i _ ↦ continuous_subtype_val.matrix_elem i i
  exact isClosed_singleton.preimage hcont

/-- For every `d : ℕ`, `{Q : orthProjSetK 𝕜 n | Q.1.rank = d}` is clopen in `orthProjSetK 𝕜 n`. -/
theorem isClopen_rank_eq_orthProjSetK {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (d : ℕ) :
    IsClopen {Q : orthProjSetK 𝕜 n | Q.1.rank = d} := by
  refine ⟨isClosed_rank_eq_orthProjSetK d, isClosed_compl_iff.mp ?_⟩
  have hcompl : {Q : orthProjSetK 𝕜 n | Q.1.rank = d}ᶜ =
      ⋃ k ∈ (↑((Finset.range n).erase d) : Set ℕ), {Q : orthProjSetK 𝕜 n | Q.1.rank = k} := by
    ext Q
    obtain ⟨_, _, _, hlt⟩ := mem_orthProjSetK_iff.mp Q.2
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_erase, Finset.mem_range]
    exact ⟨fun hne ↦ ⟨Q.1.rank, ⟨hne, hlt⟩, rfl⟩, fun ⟨_, ⟨hkd, _⟩, hQk⟩ ↦ hQk ▸ hkd⟩
  rw [hcompl]
  exact ((Finset.range n).erase d).finite_toSet.isClosed_biUnion
    fun k _ ↦ isClosed_rank_eq_orthProjSetK k

private lemma orthProjRankSet_subset_orthProjSetK {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d < n) : orthProjRankSet 𝕜 n d ⊆ orthProjSetK 𝕜 n := by
  intro P hP
  obtain ⟨hH, hI, hrk⟩ := mem_orthProjRankSet_iff.mp hP
  exact mem_orthProjSetK_iff.mpr ⟨hH, hI, ne_zero_of_rank_pos (hrk.symm ▸ hd1), hrk.symm ▸ hdn⟩

private def rankSliceHomeomorphOrthProjRankSet (𝕜 : Type*) [RCLike 𝕜] {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d < n) :
    {Q : orthProjSetK 𝕜 n // Q.1.rank = d} ≃ₜ orthProjRankSet 𝕜 n d where
  toFun Q := ⟨Q.1.1, by
    obtain ⟨hH, hI, _, _⟩ := mem_orthProjSetK_iff.mp Q.1.2
    exact mem_orthProjRankSet_iff.mpr ⟨hH, hI, Q.2⟩⟩
  invFun P := ⟨⟨P.1, orthProjRankSet_subset_orthProjSetK hd1 hdn P.2⟩,
    (mem_orthProjRankSet_iff.mp P.2).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private lemma connectedComponent_orthProjSetK_eq_of_connectedGrassmannian
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hconn : ∀ d, 1 ≤ d → d < n → ConnectedSpace (TauCeti.finiteGrassmannian 𝕜 d n))
    (P : orthProjSetK 𝕜 n) :
    connectedComponent P = {Q : orthProjSetK 𝕜 n | Q.1.rank = P.1.rank} := by
  obtain ⟨_, _, hne, hdn⟩ := mem_orthProjSetK_iff.mp P.2
  set d := P.1.rank
  have hd1 : 1 ≤ d := rank_pos_of_ne_zero hne
  let hHomeo : TauCeti.finiteGrassmannian 𝕜 d n ≃ₜ {Q : orthProjSetK 𝕜 n // Q.1.rank = d} :=
    (grassmannianHomeomorphOrthProjRankSet 𝕜 d n).trans
      (rankSliceHomeomorphOrthProjRankSet 𝕜 hd1 hdn).symm
  have : ConnectedSpace (TauCeti.finiteGrassmannian 𝕜 d n) := hconn d hd1 hdn
  have : ConnectedSpace {Q : orthProjSetK 𝕜 n // Q.1.rank = d} :=
    hHomeo.surjective.connectedSpace hHomeo.continuous
  have hPre : IsPreconnected {Q : orthProjSetK 𝕜 n | Q.1.rank = d} :=
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hClopen := isClopen_rank_eq_orthProjSetK (𝕜 := 𝕜) (n := n) d
  have hmem : P ∈ {Q : orthProjSetK 𝕜 n | Q.1.rank = d} := rfl
  exact le_antisymm (hClopen.connectedComponent_subset hmem) (hPre.subset_connectedComponent hmem)

/-- In `orthProjSet n` (`\mathrm{P}(n)` over `ℝ`), the connected component of `P` consists
precisely of those projections in `orthProjSet n` having the same matrix rank as `P`. -/
theorem connectedComponent_orthProjSet_eq {n : ℕ} (P : orthProjSet n) :
    connectedComponent P = {Q : orthProjSet n | Q.1.rank = P.1.rank} :=
  connectedComponent_orthProjSetK_eq_of_connectedGrassmannian
    (fun _ _ hdn ↦ TauCeti.finiteGrassmannian.connectedSpace_real_iff.mpr hdn.le) P

/-- In `orthProjSetK ℂ n` (`\mathrm{P}(n)` over `ℂ`), the connected component of `P` consists
precisely of those projections in `orthProjSetK ℂ n` having the same matrix rank as `P`. -/
theorem connectedComponent_orthProjSet_complex_eq {n : ℕ} (P : orthProjSetK ℂ n) :
    connectedComponent P = {Q : orthProjSetK ℂ n | Q.1.rank = P.1.rank} :=
  connectedComponent_orthProjSetK_eq_of_connectedGrassmannian
    (fun _ _ hdn ↦ TauCeti.finiteGrassmannian.connectedSpace_complex_iff.mpr hdn.le) P

private lemma ncard_connectedComponents_of_eq_rankSlice {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n)
    (hcomp : ∀ P : orthProjSetK 𝕜 n,
      connectedComponent P = {Q : orthProjSetK 𝕜 n | Q.1.rank = P.1.rank}) :
    {C : Set (orthProjSetK 𝕜 n) | ∃ P : orthProjSetK 𝕜 n, C = connectedComponent P}.ncard =
      n - 1 := by
  let f : ℕ → Set (orthProjSetK 𝕜 n) := fun d ↦ {Q : orthProjSetK 𝕜 n | Q.1.rank = d}
  have hex : ∀ d ∈ Finset.Icc 1 (n - 1), ∃ P : orthProjSetK 𝕜 n, P.1.rank = d := by
    intro d hd; rw [Finset.mem_Icc] at hd
    have hdn : d < n := by omega
    obtain ⟨V⟩ := (TauCeti.finiteGrassmannian.nonempty_iff_le (𝕜 := 𝕜) (r := d) (N := n)).mpr
      hdn.le
    let P := grassmannianHomeomorphOrthProjRankSet 𝕜 d n V
    exact ⟨⟨P.1, orthProjRankSet_subset_orthProjSetK hd.1 hdn P.2⟩,
      (mem_orthProjRankSet_iff.mp P.2).2.2⟩
  have hset : {C : Set (orthProjSetK 𝕜 n) | ∃ P : orthProjSetK 𝕜 n, C = connectedComponent P} =
      f '' (Finset.Icc 1 (n - 1) : Set ℕ) := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
    refine ⟨fun ⟨P, hC⟩ ↦ ?_, fun ⟨d, hd, hC⟩ ↦ ?_⟩
    · obtain ⟨_, _, hne, hlt⟩ := mem_orthProjSetK_iff.mp P.2
      exact ⟨P.1.rank, ⟨rank_pos_of_ne_zero hne, by omega⟩, hC ▸ (hcomp P).symm⟩
    · obtain ⟨P, hPrk⟩ := hex d (Finset.mem_Icc.mpr hd)
      exact ⟨P, by rw [← hC, hcomp P, hPrk]⟩
  have hinj : Set.InjOn f (Finset.Icc 1 (n - 1) : Set ℕ) := by
    intro d₁ hd₁ d₂ _ hfeq
    obtain ⟨P₁, hP₁⟩ := hex d₁ hd₁
    have hmem₁ : P₁ ∈ f d₁ := hP₁
    rw [hfeq] at hmem₁
    exact hP₁.symm.trans hmem₁
  rw [hset, hinj.ncard_image, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- For `2 ≤ n`, `orthProjSet n` (`\mathrm{P}(n)` over `ℝ`) has `n - 1` connected components. -/
theorem ncard_connectedComponents_orthProjSet {n : ℕ} (hn : 2 ≤ n) :
    {C : Set (orthProjSet n) | ∃ P : orthProjSet n, C = connectedComponent P}.ncard = n - 1 :=
  ncard_connectedComponents_of_eq_rankSlice hn connectedComponent_orthProjSet_eq

/-- For `2 ≤ n`, `orthProjSetK ℂ n` (`\mathrm{P}(n)` over `ℂ`) has `n - 1` connected components. -/
theorem ncard_connectedComponents_orthProjSet_complex {n : ℕ} (hn : 2 ≤ n) :
    {C : Set (orthProjSetK ℂ n) | ∃ P : orthProjSetK ℂ n, C = connectedComponent P}.ncard =
      n - 1 :=
  ncard_connectedComponents_of_eq_rankSlice hn connectedComponent_orthProjSet_complex_eq

end InclusionAndComponents

/-! ### 2. Extension Properties on `S(n)` and Stratum Homeomorphisms -/

section ExtensionProperties

/-- `E : psdSet 𝕜 n → psdSet 𝕜 n` extends `naimarkMapK 𝕜 n` if `E(P) = 1 - P` on `orthProjSetK`. -/
def IsNaimarkExtension {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (E : psdSet 𝕜 n → psdSet 𝕜 n) : Prop :=
  ∀ P : orthProjSetK 𝕜 n, E (orthProjToPsd 𝕜 n P) = orthProjToPsd 𝕜 n (naimarkMapK 𝕜 n P)
/-- Definitional equation for `IsNaimarkExtension`. -/
theorem isNaimarkExtension_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (E : psdSet 𝕜 n → psdSet 𝕜 n) :
    IsNaimarkExtension E =
      (∀ P : orthProjSetK 𝕜 n, E (orthProjToPsd 𝕜 n P) = orthProjToPsd 𝕜 n (naimarkMapK 𝕜 n P)) :=
  by rfl
/-- Unfolding equivalence for `IsNaimarkExtension`. -/
@[simp, grind =] theorem isNaimarkExtension_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {E : psdSet 𝕜 n → psdSet 𝕜 n} :
    IsNaimarkExtension E ↔
      ∀ P : orthProjSetK 𝕜 n, E (orthProjToPsd 𝕜 n P) = orthProjToPsd 𝕜 n (naimarkMapK 𝕜 n P) :=
  Iff.of_eq (isNaimarkExtension_def E)

/-- Matrix-level characterization of `IsNaimarkExtension`. -/
theorem isNaimarkExtension_iff_coe {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {E : psdSet 𝕜 n → psdSet 𝕜 n} :
    IsNaimarkExtension E ↔
      ∀ P (hP : P ∈ orthProjSetK 𝕜 n), (E ⟨P, orthProjSetK_subset_psdSet hP⟩).1 = 1 - P := by
  rw [isNaimarkExtension_iff]
  refine ⟨fun h P hP ↦ ?_, fun h P ↦ Subtype.ext ?_⟩
  · simpa only [orthProjToPsd_def, coe_naimarkMapK] using congrArg Subtype.val (h ⟨P, hP⟩)
  · rw [coe_orthProjToPsd, coe_naimarkMapK, orthProjToPsd_def]; exact h P.1 P.2

/-- `E : psdSet 𝕜 n → psdSet 𝕜 n` is stratum-wise continuous if its restriction to each rank-`d`
stratum `psdRankStratum 𝕜 n d` (`1 ≤ d < n`) is continuous. -/
def IsStratumContinuous {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (E : psdSet 𝕜 n → psdSet 𝕜 n) : Prop :=
  ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d < n),
    Continuous (fun A : psdRankStratum 𝕜 n d ↦ E ⟨A.1, psdRankStratum_subset_psdSet hd1 hdn A.2⟩)
/-- Definitional equation for `IsStratumContinuous`. -/
theorem isStratumContinuous_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (E : psdSet 𝕜 n → psdSet 𝕜 n) :
    IsStratumContinuous E = (∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d < n), Continuous
      (fun A : psdRankStratum 𝕜 n d ↦ E ⟨A.1, psdRankStratum_subset_psdSet hd1 hdn A.2⟩)) := by rfl
/-- Unfolding equivalence for `IsStratumContinuous`. -/
@[simp, grind =] theorem isStratumContinuous_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {E : psdSet 𝕜 n → psdSet 𝕜 n} :
    IsStratumContinuous E ↔ ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d < n), Continuous
      (fun A : psdRankStratum 𝕜 n d ↦ E ⟨A.1, psdRankStratum_subset_psdSet hd1 hdn A.2⟩) :=
  Iff.of_eq (isStratumContinuous_def E)

/-- Matrix-level characterization of `IsStratumContinuous`. -/
theorem isStratumContinuous_iff_coe {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {E : psdSet 𝕜 n → psdSet 𝕜 n} :
    IsStratumContinuous E ↔
      ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d < n),
        Continuous (fun A : psdRankStratum 𝕜 n d ↦
          (E ⟨A.1, psdRankStratum_subset_psdSet hd1 hdn A.2⟩).1) := by
  rw [isStratumContinuous_def]
  refine forall_congr' fun d ↦ forall_congr' fun hd1 ↦ forall_congr' fun hdn ↦ ?_
  exact ⟨fun h ↦ continuous_subtype_val.comp h, fun h ↦ h.subtype_mk _⟩

private def psdSetRankSliceHomeomorphStratum (𝕜 : Type*) [RCLike 𝕜] {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d < n) :
    {A : psdSet 𝕜 n // A.1.rank = d} ≃ₜ psdRankStratum 𝕜 n d where
  toFun A := ⟨A.1.1, A.1.2.1, A.2⟩
  invFun B := ⟨⟨B.1, psdRankStratum_subset_psdSet hd1 hdn B.2⟩, B.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Equivalence between `IsStratumContinuous E` and
`ContinuousOn E {A : psdSet 𝕜 n | A.1.rank = d}` for all ranks `d : ℕ`. -/
theorem isStratumContinuous_iff_continuousOn {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {E : psdSet 𝕜 n → psdSet 𝕜 n} :
    IsStratumContinuous E ↔ ∀ d : ℕ, ContinuousOn E {A : psdSet 𝕜 n | A.1.rank = d} := by
  rw [isStratumContinuous_def]
  refine ⟨fun h d ↦ ?_, fun h d hd1 hdn ↦ ?_⟩
  · by_cases hd : 1 ≤ d ∧ d < n
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (h d hd.1 hd.2).comp (psdSetRankSliceHomeomorphStratum 𝕜 hd.1 hd.2).continuous
    · have hempty : {A : psdSet 𝕜 n | A.1.rank = d} = ∅ := by
        ext A; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro rfl; exact hd ⟨rank_pos_of_ne_zero A.2.2.1, A.2.2.2⟩
      rw [hempty]; exact continuousOn_empty E
  · exact (continuousOn_iff_continuous_domRestrict.mp (h d)).comp
      (psdSetRankSliceHomeomorphStratum 𝕜 hd1 hdn).symm.continuous

/-- Every globally continuous map `E : psdSet 𝕜 n → psdSet 𝕜 n` is stratum-wise continuous. -/
theorem isStratumContinuous_of_continuous {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {E : psdSet 𝕜 n → psdSet 𝕜 n} (hE : Continuous E) : IsStratumContinuous E :=
  isStratumContinuous_iff_continuousOn.mpr fun _ ↦ hE.continuousOn

/-- `E : psdSet 𝕜 n → psdSet 𝕜 n` is Gale if `∀ A, colMatroid (E A).1 = (colMatroid A.1)✶`. -/
def IsGale {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (E : psdSet 𝕜 n → psdSet 𝕜 n) : Prop :=
  ∀ A : psdSet 𝕜 n, colMatroid (E A).1 = (colMatroid A.1)✶
/-- Definitional equation for `IsGale`. -/
theorem isGale_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (E : psdSet 𝕜 n → psdSet 𝕜 n) :
    IsGale E = (∀ A : psdSet 𝕜 n, colMatroid (E A).1 = (colMatroid A.1)✶) := by rfl
/-- Unfolding equivalence for `IsGale`. -/
@[simp, grind =] theorem isGale_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {E : psdSet 𝕜 n → psdSet 𝕜 n} :
    IsGale E ↔ ∀ A : psdSet 𝕜 n, colMatroid (E A).1 = (colMatroid A.1)✶ :=
  Iff.of_eq (isGale_def E)

/-- Every Gale map `E : psdSet 𝕜 n → psdSet 𝕜 n` complements matrix ranks:
`(E A).1.rank = n - A.1.rank`. -/
theorem IsGale.rank_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {E : psdSet 𝕜 n → psdSet 𝕜 n}
    (hG : IsGale E) (A : psdSet 𝕜 n) : (E A).1.rank = n - A.1.rank := by
  rw [← colMatroid_rk_eq_rank, hG A, rank_colMatroid_dual, Fintype.card_fin]

/-- Any stratum-wise continuous involutive Gale map `E : psdSet 𝕜 n → psdSet 𝕜 n` restricts for
each `1 ≤ d < n` to a homeomorphism between `psdRankStratum 𝕜 n d` and `psdRankStratum 𝕜 n (n - d)`.
-/
def stratumHomeomorphOfExtension {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {E : psdSet 𝕜 n → psdSet 𝕜 n} (hSC : IsStratumContinuous E)
    (hInv : Function.Involutive E) (hG : IsGale E) (hd1 : 1 ≤ d) (hdn : d < n) :
    psdRankStratum 𝕜 n d ≃ₜ psdRankStratum 𝕜 n (n - d) where
  toFun A :=
    ⟨(E ⟨A.1, psdRankStratum_subset_psdSet hd1 hdn A.2⟩).1,
      (E ⟨A.1, psdRankStratum_subset_psdSet hd1 hdn A.2⟩).2.1,
      (hG.rank_eq ⟨A.1, psdRankStratum_subset_psdSet hd1 hdn A.2⟩).trans (by rw [A.2.2])⟩
  invFun B :=
    ⟨(E ⟨B.1, psdRankStratum_subset_psdSet (by omega) (by omega) B.2⟩).1,
      (E ⟨B.1, psdRankStratum_subset_psdSet (by omega) (by omega) B.2⟩).2.1,
      (hG.rank_eq ⟨B.1, psdRankStratum_subset_psdSet (by omega) (by omega) B.2⟩).trans
        (by rw [B.2.2]; omega)⟩
  left_inv A := Subtype.ext <|
    congrArg (Subtype.val : psdSet 𝕜 n → Matrix (Fin n) (Fin n) 𝕜)
      (hInv ⟨A.1, psdRankStratum_subset_psdSet hd1 hdn A.2⟩)
  right_inv B := Subtype.ext <|
    congrArg (Subtype.val : psdSet 𝕜 n → Matrix (Fin n) (Fin n) 𝕜)
      (hInv ⟨B.1, psdRankStratum_subset_psdSet (by omega) (by omega) B.2⟩)
  continuous_toFun := ((isStratumContinuous_iff_coe.mp hSC) d hd1 hdn).subtype_mk _
  continuous_invFun :=
    ((isStratumContinuous_iff_coe.mp hSC) (n - d) (by omega) (by omega)).subtype_mk _

/-- Underlying matrix of `stratumHomeomorphOfExtension` at `A : psdRankStratum 𝕜 n d`. -/
@[simp, grind =] theorem coe_stratumHomeomorphOfExtension {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {E : psdSet 𝕜 n → psdSet 𝕜 n} (hSC : IsStratumContinuous E)
    (hInv : Function.Involutive E) (hG : IsGale E) (hd1 : 1 ≤ d) (hdn : d < n)
    (A : psdRankStratum 𝕜 n d) :
    (stratumHomeomorphOfExtension hSC hInv hG hd1 hdn A).1 =
      (E ⟨A.1, psdRankStratum_subset_psdSet hd1 hdn A.2⟩).1 := by rfl

end ExtensionProperties

/-! ### 3. Case I: Largest-Eigenvalue Extension (`casazzaExtension`) -/

section CasazzaExtension

open scoped Matrix.Norms.L2Operator

/-- The largest eigenvalue `\lambda_{\max}(A)` of a positive-semidefinite `n × n` matrix `A`
(equal to `0` when `n = 0`). -/
def maxEigenvalue {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) : ℝ :=
  if hn : 0 < n then
    hA.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩
  else 0
/-- Definitional equation for `maxEigenvalue`. -/
theorem maxEigenvalue_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) :
    maxEigenvalue hA =
      if hn : 0 < n then
        hA.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩
      else 0 := by rfl

/-- For `0 < n`, `maxEigenvalue hA` is the `0`-th entry of `hA.isHermitian.eigenvalues₀`. -/
theorem maxEigenvalue_eq_eigenvalues₀ {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hn : 0 < n) :
    maxEigenvalue hA = hA.isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ := by
  simp [maxEigenvalue_def, hn]

/-- `maxEigenvalue hA` equals the Euclidean (`L²`) operator norm `‖A‖`. -/
theorem maxEigenvalue_eq_l2_opNorm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) : maxEigenvalue hA = ‖A‖ := by
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [maxEigenvalue_eq_eigenvalues₀ hA hn, hA.l2_opNorm_eq_eigenvalues₀_zero]
  · have h0 : n = 0 := by omega
    subst h0; simp [maxEigenvalue_def, Subsingleton.elim A 0]

/-- Nonnegativity `0 ≤ maxEigenvalue hA`. -/
theorem maxEigenvalue_nonneg {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) : 0 ≤ maxEigenvalue hA := by
  rw [maxEigenvalue_eq_l2_opNorm]; exact norm_nonneg A

/-- A nonzero positive-semidefinite matrix has strictly positive largest eigenvalue. -/
theorem maxEigenvalue_pos_of_ne_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hA0 : A ≠ 0) : 0 < maxEigenvalue hA := by
  rw [maxEigenvalue_eq_l2_opNorm]; exact norm_pos_iff.mpr hA0

/-- For `0 < n`, `maxEigenvalue hA` is the greatest element of
`Set.range hA.isHermitian.eigenvalues`. -/
theorem isGreatest_range_eigenvalues_maxEigenvalue {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hn : 0 < n) :
    IsGreatest (Set.range hA.isHermitian.eigenvalues) (maxEigenvalue hA) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  rw [maxEigenvalue_eq_eigenvalues₀ hA hn]
  refine ⟨⟨e ⟨0, by rw [Fintype.card_fin]; exact hn⟩,
    hA.isHermitian.eigenvalues_apply_equivOfCardEq _⟩, fun _ ⟨i, h⟩ ↦ h ▸ ?_⟩
  exact hA.isHermitian.eigenvalues₀_antitone (show (0 : ℕ) ≤ (e.symm i : ℕ) from Nat.zero_le _)

/-- Weyl perturbation bound `|maxEigenvalue hA - maxEigenvalue hB| ≤ ‖A - B‖` in `L²` opNorm. -/
theorem abs_maxEigenvalue_sub_le_l2_opNorm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    |maxEigenvalue hA - maxEigenvalue hB| ≤ ‖A - B‖ := by
  rw [maxEigenvalue_eq_l2_opNorm, maxEigenvalue_eq_l2_opNorm]; exact abs_norm_sub_norm_le A B

/-- Continuity of `A ↦ maxEigenvalue A.2.1` on `psdSet 𝕜 n` in the matrix subspace topology. -/
@[fun_prop] theorem continuous_maxEigenvalue_psdSet (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Continuous (fun A : psdSet 𝕜 n ↦ maxEigenvalue A.2.1) := by
  by_cases hn : 0 < n
  · have hfun : (fun A : psdSet 𝕜 n ↦ maxEigenvalue A.2.1) =
        (fun v : Fin (Fintype.card (Fin n)) → ℝ ↦ v ⟨0, by rw [Fintype.card_fin]; exact hn⟩) ∘
          (fun H : {M : Matrix (Fin n) (Fin n) 𝕜 // M.IsHermitian} ↦ H.2.eigenvalues₀) ∘
            (fun A : psdSet 𝕜 n ↦ ⟨A.1, A.2.1.isHermitian⟩) := by
      ext A; exact maxEigenvalue_eq_eigenvalues₀ A.2.1 hn
    rw [hfun]
    exact (continuous_apply _).comp
      (Matrix.continuous_eigenvalues₀.comp (continuous_subtype_val.subtype_mk _))
  · have hfun : (fun A : psdSet 𝕜 n ↦ maxEigenvalue A.2.1) = fun _ ↦ 0 := by
      ext A; simp [maxEigenvalue_def, hn]
    rw [hfun]; exact continuous_const

/-- For any rank-deficient positive-semidefinite matrix `A` (`A.rank < n`), `0` is the least
eigenvalue in `Set.range hA.isHermitian.eigenvalues`. -/
theorem isLeast_range_eigenvalues_zero_of_rank_lt {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hrank : A.rank < n) :
    IsLeast (Set.range hA.isHermitian.eigenvalues) 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let idx : Fin (Fintype.card (Fin n)) := ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
  refine ⟨⟨e idx, ?_⟩, fun _ ⟨i, h⟩ ↦ h ▸ hA.eigenvalues_nonneg i⟩
  rw [hA.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hA.eigenvalues₀_eq_zero_of_rank_le (d := n - 1) (by omega) idx le_rfl

/-- Every nontrivial proper orthogonal projection `P ∈ orthProjSetK 𝕜 n` has largest eigenvalue `1`.
-/
theorem maxEigenvalue_of_mem_orthProjSetK {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P ∈ orthProjSetK 𝕜 n) :
    maxEigenvalue (posSemidef_of_mem_orthProjSetK hP) = 1 := by
  obtain ⟨hH, hI, hne, hlt⟩ := mem_orthProjSetK_iff.mp hP
  have hn : 0 < n := Nat.zero_le P.rank |>.trans_lt hlt
  have hpos := maxEigenvalue_pos_of_ne_zero (posSemidef_of_mem_orthProjSetK hP) hne
  obtain ⟨⟨i, hi⟩, -⟩ :=
    isGreatest_range_eigenvalues_maxEigenvalue (posSemidef_of_mem_orthProjSetK hP) hn
  have heq : hH.eigenvalues i = maxEigenvalue (posSemidef_of_mem_orthProjSetK hP) := hi
  rcases eigenvalue_eq_zero_or_one_of_isHermitian_isIdempotentElem hH hI i with h0 | h1 <;> linarith

private lemma spectral_smul_one_sub {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hH : A.IsHermitian) (c : ℝ) :
    (c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - A =
      Unitary.conjStarAlgAut 𝕜 (Matrix (Fin n) (Fin n) 𝕜) hH.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ ((c - hH.eigenvalues i : ℝ) : 𝕜)) := by
  let Φ := Unitary.conjStarAlgAut 𝕜 (Matrix (Fin n) (Fin n) 𝕜) hH.eigenvectorUnitary
  have hdiag : (c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) -
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      Matrix.diagonal fun i ↦ ((c - hH.eigenvalues i : ℝ) : 𝕜) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Function.comp_apply, smul_eq_mul]
    split_ifs <;> simp [RCLike.ofReal_sub]
  calc (c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - A
      = (c : 𝕜) • Φ 1 - Φ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) := by
        rw [map_one]
        exact congrArg ((c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - ·) hH.spectral_theorem
    _ = Φ ((c : 𝕜) • 1 - Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) := by
        rw [← map_smul, ← map_sub]
    _ = Φ (Matrix.diagonal fun i ↦ ((c - hH.eigenvalues i : ℝ) : 𝕜)) := by rw [hdiag]

private lemma rank_smul_one_sub_eq_card {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hH : A.IsHermitian) (c : ℝ) :
    ((c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - A).rank =
      Fintype.card {i : Fin n // hH.eigenvalues i ≠ c} := by
  classical
  let U := hH.eigenvectorUnitary
  have huU : IsUnit U.1.det := (Matrix.isUnit_iff_isUnit_det U.1).mp Unitary.isUnit_coe
  have huS : IsUnit (star U.1).det :=
    (Matrix.isUnit_iff_isUnit_det (star U.1)).mp (Unitary.isUnit_coe (U := star U))
  rw [spectral_smul_one_sub hH c, Unitary.conjStarAlgAut_apply,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ huS, Matrix.rank_mul_eq_right_of_isUnit_det _ _ huU,
    Matrix.rank_diagonal]
  exact Fintype.card_congr <| Equiv.subtypeEquivRight fun i ↦ by
    rw [ne_eq, RCLike.ofReal_eq_zero, sub_eq_zero, eq_comm]

/-- For every `A : psdSet 𝕜 n`, `(maxEigenvalue A.2.1 : 𝕜) • 1 - A.1` belongs to `psdSet 𝕜 n`. -/
theorem maxEigenvalue_smul_one_sub_mem_psdSet {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : psdSet 𝕜 n) :
    (maxEigenvalue A.2.1 : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - A.1 ∈ psdSet 𝕜 n := by
  classical
  let c := maxEigenvalue A.2.1
  have hn : 0 < n := Nat.zero_le A.1.rank |>.trans_lt A.2.2.2
  have hc_pos : 0 < c := maxEigenvalue_pos_of_ne_zero A.2.1 A.2.2.1
  obtain ⟨⟨i_max, hi_max⟩, hmax_ub⟩ := isGreatest_range_eigenvalues_maxEigenvalue A.2.1 hn
  obtain ⟨⟨i_min, hi_min⟩, -⟩ := isLeast_range_eigenvalues_zero_of_rank_lt A.2.1 A.2.2.2
  have hmax_eq : A.2.1.isHermitian.eigenvalues i_max = c := hi_max
  have hmin_eq : A.2.1.isHermitian.eigenvalues i_min = 0 := hi_min
  have hD_psd :
      (Matrix.diagonal fun i ↦ ((c - A.2.1.isHermitian.eigenvalues i : ℝ) : 𝕜)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hmax_ub ⟨i, rfl⟩))
  have hpsd : ((c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - A.1).PosSemidef := by
    rw [spectral_smul_one_sub A.2.1.isHermitian c, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose]
    simpa [Matrix.conjTranspose_conjTranspose] using
      hD_psd.conjTranspose_mul_mul_same A.2.1.isHermitian.eigenvectorUnitary.1ᴴ
  have hrk := rank_smul_one_sub_eq_card A.2.1.isHermitian c
  have hcard_pos : 0 < Fintype.card {i : Fin n // A.2.1.isHermitian.eigenvalues i ≠ c} :=
    @Fintype.card_pos _ _ ⟨⟨i_min, by linarith⟩⟩
  have hcard_lt : Fintype.card {i : Fin n // A.2.1.isHermitian.eigenvalues i ≠ c} < n := by
    simpa [Fintype.card_fin] using
      Fintype.card_subtype_lt (p := fun i : Fin n ↦ A.2.1.isHermitian.eigenvalues i ≠ c)
        (x := i_max) (not_not.mpr hmax_eq)
  exact ⟨hpsd, ne_zero_of_rank_pos (hrk ▸ hcard_pos), hrk ▸ hcard_lt⟩

/-- The extension `E : psdSet 𝕜 n → psdSet 𝕜 n` defined by `E(A) = \lambda_{\max}(A) I - A`. -/
def casazzaExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (A : psdSet 𝕜 n) : psdSet 𝕜 n :=
  ⟨(maxEigenvalue A.2.1 : 𝕜) • 1 - A.1, maxEigenvalue_smul_one_sub_mem_psdSet A⟩
/-- Definitional equation for `casazzaExtension`. -/
theorem casazzaExtension_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (A : psdSet 𝕜 n) :
    casazzaExtension 𝕜 n A =
      ⟨(maxEigenvalue A.2.1 : 𝕜) • 1 - A.1, maxEigenvalue_smul_one_sub_mem_psdSet A⟩ := by rfl
/-- Underlying matrix of `casazzaExtension 𝕜 n A` is `(maxEigenvalue A.2.1 : 𝕜) • 1 - A.1`. -/
@[simp, grind =] theorem coe_casazzaExtension {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : psdSet 𝕜 n) :
    (casazzaExtension 𝕜 n A : Matrix (Fin n) (Fin n) 𝕜) =
      (maxEigenvalue A.2.1 : 𝕜) • 1 - A.1 := by rfl
/-- Real specialization of `casazzaExtension` on `psdRankDeficientSet n`. -/
abbrev casazzaExtensionReal (n : ℕ) : psdRankDeficientSet n → psdRankDeficientSet n :=
  casazzaExtension ℝ n

/-- For every `A : psdSet 𝕜 n`, `\lambda_{\max}(E(A)) = \lambda_{\max}(A)`. -/
theorem maxEigenvalue_casazzaExtension {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : psdSet 𝕜 n) :
    maxEigenvalue (casazzaExtension 𝕜 n A).2.1 = maxEigenvalue A.2.1 := by
  let c := maxEigenvalue A.2.1
  change maxEigenvalue (casazzaExtension 𝕜 n A).2.1 = c
  have hn : 0 < n := Nat.zero_le A.1.rank |>.trans_lt A.2.2.2
  have hc_nonneg : 0 ≤ c := maxEigenvalue_nonneg A.2.1
  obtain ⟨_, hmax_ub⟩ := isGreatest_range_eigenvalues_maxEigenvalue A.2.1 hn
  obtain ⟨⟨i_min, hi_min⟩, -⟩ := isLeast_range_eigenvalues_zero_of_rank_lt A.2.1 A.2.2.2
  have hmin_eq : A.2.1.isHermitian.eigenvalues i_min = 0 := hi_min
  rw [maxEigenvalue_eq_l2_opNorm, coe_casazzaExtension,
    spectral_smul_one_sub A.2.1.isHermitian c, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hc_nonneg).mpr fun i ↦ ?_) ?_
  · have hnonneg : 0 ≤ c - A.2.1.isHermitian.eigenvalues i := sub_nonneg.mpr (hmax_ub ⟨i, rfl⟩)
    rw [RCLike.norm_ofReal, abs_of_nonneg hnonneg]
    exact sub_le_self c (A.2.1.eigenvalues_nonneg i)
  · calc c = ‖((c - A.2.1.isHermitian.eigenvalues i_min : ℝ) : 𝕜)‖ := by
          rw [hmin_eq, sub_zero, RCLike.norm_ofReal, abs_of_nonneg hc_nonneg]
      _ ≤ ‖fun i : Fin n ↦ ((c - A.2.1.isHermitian.eigenvalues i : ℝ) : 𝕜)‖ :=
          norm_le_pi_norm (fun i : Fin n ↦ ((c - A.2.1.isHermitian.eigenvalues i : ℝ) : 𝕜)) i_min

/-- `casazzaExtension 𝕜 n` extends `naimarkMapK 𝕜 n` on `orthProjSetK 𝕜 n`. -/
theorem isNaimarkExtension_casazzaExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsNaimarkExtension (casazzaExtension 𝕜 n) := by
  rw [isNaimarkExtension_iff_coe]
  intro P hP; simp [coe_casazzaExtension, maxEigenvalue_of_mem_orthProjSetK hP]

/-- `casazzaExtension 𝕜 n` is globally continuous on `psdSet 𝕜 n`. -/
@[fun_prop] theorem continuous_casazzaExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Continuous (casazzaExtension 𝕜 n) := by
  have hscalar : Continuous (fun A : psdSet 𝕜 n ↦ (maxEigenvalue A.2.1 : 𝕜)) :=
    RCLike.continuous_ofReal.comp (continuous_maxEigenvalue_psdSet 𝕜 n)
  exact ((hscalar.smul continuous_const).sub continuous_subtype_val).subtype_mk _

/-- `casazzaExtension 𝕜 n` is stratum-wise continuous on `psdSet 𝕜 n`. -/
theorem isStratumContinuous_casazzaExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsStratumContinuous (casazzaExtension 𝕜 n) :=
  isStratumContinuous_of_continuous (continuous_casazzaExtension 𝕜 n)

/-- `casazzaExtension 𝕜 n` is an involution on `psdSet 𝕜 n`. -/
theorem involutive_casazzaExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Function.Involutive (casazzaExtension 𝕜 n) := by
  intro A; apply Subtype.ext
  rw [coe_casazzaExtension, maxEigenvalue_casazzaExtension, coe_casazzaExtension, sub_sub_cancel]

/-- Scaling any matrix in `psdSet 𝕜 n` by a positive real scalar `0 < c` remains in `psdSet 𝕜 n`. -/
theorem smul_mem_psdSet {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A ∈ psdSet 𝕜 n) {c : ℝ} (hc : 0 < c) : (c : 𝕜) • A ∈ psdSet 𝕜 n := by
  have hcK : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc.ne'
  have hpsd : ((c : 𝕜) • A).PosSemidef := by
    have hsq : ((c : 𝕜) • A) = ((Real.sqrt c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜))ᴴ * A *
        ((Real.sqrt c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, RCLike.star_def,
        RCLike.conj_ofReal, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul, ← RCLike.ofReal_mul, Real.mul_self_sqrt hc.le]
    rw [hsq]; exact hA.1.conjTranspose_mul_mul_same _
  have hrk : ((c : 𝕜) • A).rank = A.rank := by
    have hmul : (c : 𝕜) • A = ((c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) * A := by simp
    have hdet : IsUnit ((c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).det := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact (Ne.isUnit hcK).pow _
    rw [hmul, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet]
  exact ⟨hpsd, smul_ne_zero hcK hA.2.1, hrk ▸ hA.2.2⟩

/-- In ambient dimension `n = 2`, `psdSet 𝕜 2` equals the set of positive real scalar multiples of
members of `orthProjSetK 𝕜 2`. -/
theorem psdSet_two_eq_smul_orthProjSetK (𝕜 : Type*) [RCLike 𝕜] :
    psdSet 𝕜 2 = {(c : 𝕜) • P | (c : ℝ) (_ : 0 < c) (P ∈ orthProjSetK 𝕜 2)} := by
  ext A; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hA ↦ ?_,
    fun ⟨c, hc, P, hP, h⟩ ↦ h ▸ smul_mem_psdSet (orthProjSetK_subset_psdSet hP) hc⟩
  set c := maxEigenvalue hA.1
  have hc_pos : 0 < c := maxEigenvalue_pos_of_ne_zero hA.1 hA.2.1
  have hcK_ne : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc_pos.ne'
  let P : Matrix (Fin 2) (Fin 2) 𝕜 := (c : 𝕜)⁻¹ • A
  have heig_two (i : Fin 2) :
      hA.1.isHermitian.eigenvalues i = 0 ∨ hA.1.isHermitian.eigenvalues i = c := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    change hA.1.isHermitian.eigenvalues₀ (e.symm i) = 0 ∨
      hA.1.isHermitian.eigenvalues₀ (e.symm i) = c
    by_cases hk : ((e.symm i : Fin (Fintype.card (Fin 2))) : ℕ) = 0
    · right
      rw [show e.symm i = ⟨0, by simp⟩ from Fin.ext hk]
      exact (maxEigenvalue_eq_eigenvalues₀ hA.1 (by decide)).symm
    · left
      exact hA.1.eigenvalues₀_eq_zero_of_rank_le (d := 1) (by have := hA.2.2; omega)
        (e.symm i) (by omega)
  let Φ := Unitary.conjStarAlgAut 𝕜 (Matrix (Fin 2) (Fin 2) 𝕜) hA.1.isHermitian.eigenvectorUnitary
  have hP_spec : P = Φ (Matrix.diagonal fun i ↦
      (((c⁻¹ * hA.1.isHermitian.eigenvalues i : ℝ) : 𝕜))) := by
    have hdiag : (c : 𝕜)⁻¹ • Matrix.diagonal (RCLike.ofReal ∘ hA.1.isHermitian.eigenvalues) =
        Matrix.diagonal fun i ↦ (((c⁻¹ * hA.1.isHermitian.eigenvalues i : ℝ) : 𝕜)) := by
      ext i j; by_cases hij : i = j; · subst hij; simp
      · simp [hij]
    calc P = (c : 𝕜)⁻¹ • Φ (Matrix.diagonal (RCLike.ofReal ∘ hA.1.isHermitian.eigenvalues)) :=
          congrArg ((c : 𝕜)⁻¹ • ·) hA.1.isHermitian.spectral_theorem
      _ = Φ ((c : 𝕜)⁻¹ • Matrix.diagonal (RCLike.ofReal ∘ hA.1.isHermitian.eigenvalues)) :=
          (map_smul Φ _ _).symm
      _ = Φ (Matrix.diagonal fun i ↦ (((c⁻¹ * hA.1.isHermitian.eigenvalues i : ℝ) : 𝕜))) := by
          rw [hdiag]
  have hP_herm : P.IsHermitian := by
    have hstar : star (c : 𝕜)⁻¹ = (c : 𝕜)⁻¹ := by
      rw [← RCLike.ofReal_inv, RCLike.star_def, RCLike.conj_ofReal]
    simp [P, Matrix.IsHermitian, Matrix.conjTranspose_smul, hstar, hA.1.isHermitian.eq]
  have hP_idem : IsIdempotentElem P := by
    rw [hP_spec, IsIdempotentElem, ← map_mul]; refine congrArg Φ ?_
    ext i j; rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      rcases heig_two i with h0 | hc_eq
      · simp [h0]
      · simp [hc_eq, inv_mul_cancel₀ hc_pos.ne']
    · simp [hij]
  have hP_psd : P ∈ psdSet 𝕜 2 := by
    simpa [P, RCLike.ofReal_inv] using smul_mem_psdSet hA (inv_pos.mpr hc_pos)
  exact ⟨c, hc_pos, P, mem_orthProjSetK_iff.mpr ⟨hP_herm, hP_idem, hP_psd.2.1, hP_psd.2.2⟩,
    smul_inv_smul₀ hcK_ne A⟩

/-- Real specialization: `psdRankDeficientSet 2` consists of positive scalar multiples of members
of `orthProjSet 2`. -/
theorem psdRankDeficientSet_two_eq_smul_orthProjSet :
    psdRankDeficientSet 2 = {c • P | (c : ℝ) (_ : 0 < c) (P ∈ orthProjSet 2)} :=
  psdSet_two_eq_smul_orthProjSetK ℝ

/-- On any positive scalar multiple `(c : 𝕜) • P` of `P ∈ orthProjSetK 𝕜 n` (`0 < c`),
`casazzaExtension` evaluates to `(c : 𝕜) • (1 - P)`. -/
theorem casazzaExtension_smul_orthProj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {c : ℝ} (hc : 0 < c)
    {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P ∈ orthProjSetK 𝕜 n) :
    (casazzaExtension 𝕜 n ⟨(c : 𝕜) • P, smul_mem_psdSet (orthProjSetK_subset_psdSet hP) hc⟩).1 =
      (c : 𝕜) • (1 - P) := by
  have hmax : maxEigenvalue (smul_mem_psdSet (orthProjSetK_subset_psdSet hP) hc).1 = c := by
    rw [maxEigenvalue_eq_l2_opNorm, norm_smul, RCLike.norm_ofReal, abs_of_pos hc,
      ← maxEigenvalue_eq_l2_opNorm (posSemidef_of_mem_orthProjSetK hP),
      maxEigenvalue_of_mem_orthProjSetK hP, mul_one]
  rw [coe_casazzaExtension, hmax]; dsimp only; rw [smul_sub]

/-- When `n = 2`, `casazzaExtension 𝕜 2` is Gale. -/
theorem isGale_casazzaExtension_two (𝕜 : Type*) [RCLike 𝕜] : IsGale (casazzaExtension 𝕜 2) := by
  intro A
  have hmem : A.1 ∈ {(c : 𝕜) • P | (c : ℝ) (_ : 0 < c) (P ∈ orthProjSetK 𝕜 2)} := by
    rw [← psdSet_two_eq_smul_orthProjSetK]; exact A.2
  obtain ⟨c, hc, P, hP, hAP⟩ := hmem
  have hAeq : A = ⟨(c : 𝕜) • P, smul_mem_psdSet (orthProjSetK_subset_psdSet hP) hc⟩ :=
    Subtype.ext hAP.symm
  have hcK : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc.ne'
  rw [hAeq, casazzaExtension_smul_orthProj hc hP, colMatroid_smul_of_ne_zero _ hcK]
  dsimp only
  rw [colMatroid_smul_of_ne_zero _ hcK]
  simpa only [coe_naimarkMapK] using colMatroid_naimarkMapK ⟨P, hP⟩

/-- If `A : psdSet 𝕜 n` has rank `d` and at least two distinct positive eigenvalues, then
`casazzaExtension 𝕜 n A` has rank strictly greater than `n - d`. -/
theorem lt_rank_casazzaExtension_of_two_pos_eigenvalues {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    (A : psdSet 𝕜 n) (hrank : A.1.rank = d) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hne : μ₁ ≠ μ₂) (hmem₁ : μ₁ ∈ Set.range A.2.1.isHermitian.eigenvalues)
    (hmem₂ : μ₂ ∈ Set.range A.2.1.isHermitian.eigenvalues) :
    n - d < (casazzaExtension 𝕜 n A).1.rank := by
  classical
  let c := maxEigenvalue A.2.1
  let eig := A.2.1.isHermitian.eigenvalues
  have hrk_E : (casazzaExtension 𝕜 n A).1.rank = Fintype.card {i : Fin n // eig i ≠ c} :=
    rank_smul_one_sub_eq_card A.2.1.isHermitian c
  have hc_pos : 0 < c := maxEigenvalue_pos_of_ne_zero A.2.1 A.2.2.1
  have hrk_A : d = Fintype.card {i : Fin n // eig i ≠ 0} :=
    hrank.symm.trans A.2.1.isHermitian.rank_eq_card_non_zero_eigs
  have hzero_card : (Finset.univ.filter fun i : Fin n ↦ eig i = 0).card = n - d := by
    have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin n ↦ eig i = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hcompl
    have hnot : (Finset.univ.filter fun i : Fin n ↦ ¬ eig i = 0).card = d := by
      rw [hrk_A, Fintype.card_subtype]
    omega
  have hex_pos_ne_c : ∃ i₀ : Fin n, 0 < eig i₀ ∧ eig i₀ ≠ c := by
    obtain ⟨i₁, hi₁⟩ := hmem₁
    obtain ⟨i₂, hi₂⟩ := hmem₂
    have he₁ : eig i₁ = μ₁ := hi₁
    have he₂ : eig i₂ = μ₂ := hi₂
    by_cases h₁c : μ₁ = c
    · exact ⟨i₂, by linarith, fun h₂c ↦ hne (by linarith)⟩
    · exact ⟨i₁, by linarith, fun h₁c' ↦ h₁c (by linarith)⟩
  obtain ⟨i₀, hi_pos, hi_ne_c⟩ := hex_pos_ne_c
  rw [hrk_E, Fintype.card_subtype, ← hzero_card]
  refine Finset.card_lt_card ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ i, hi.2 ▸ hc_pos.ne⟩
  · have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi_ne_c⟩)
    exact hi_pos.ne' (Finset.mem_filter.mp hmem).2

/-- If `A : psdSet 𝕜 n` has at least two distinct positive eigenvalues, the column matroid of
`casazzaExtension 𝕜 n A` is not Gale-dual to the column matroid of `A`. -/
theorem colMatroid_casazzaExtension_ne_dual_of_two_pos_eigenvalues {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} (A : psdSet 𝕜 n) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hne : μ₁ ≠ μ₂)
    (hmem₁ : μ₁ ∈ Set.range A.2.1.isHermitian.eigenvalues)
    (hmem₂ : μ₂ ∈ Set.range A.2.1.isHermitian.eigenvalues) :
    colMatroid (casazzaExtension 𝕜 n A).1 ≠ (colMatroid A.1)✶ := by
  intro hEq
  have hlt := lt_rank_casazzaExtension_of_two_pos_eigenvalues A rfl hμ₁ hμ₂ hne hmem₁ hmem₂
  have hrk := congrArg Matroid.rank hEq
  rw [colMatroid_rk_eq_rank, rank_colMatroid_dual, Fintype.card_fin] at hrk
  exact hlt.ne' hrk

/-- For every `2 < n`, `casazzaExtension 𝕜 n` fails to be Gale. -/
theorem not_isGale_casazzaExtension_of_two_lt {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 < n) :
    ¬ IsGale (casazzaExtension 𝕜 n) := by
  classical
  intro hG
  let d : Fin n → 𝕜 := fun i ↦ if i.1 = 0 then 2 else if i.1 = 1 then 1 else 0
  let M : Matrix (Fin n) (Fin n) 𝕜 := Matrix.diagonal d
  have hpsd : M.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i
    by_cases h0 : i.1 = 0
    · simp [d, h0]
    · by_cases h1 : i.1 = 1 <;> simp [d, h0, h1]
  have hrk : M.rank = 2 := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    have hset : (Finset.univ.filter fun i : Fin n ↦ d i ≠ 0) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, d]
      by_cases h0 : i.1 = 0
      · simp [h0]
      · by_cases h1 : i.1 = 1
        · simp [h1]
        · simp [h0, h1]
    rw [hset, Finset.card_pair (by simp [Fin.ext_iff])]
  let A : psdSet 𝕜 n := ⟨M, hpsd, ne_zero_of_rank_pos (by omega), by omega⟩
  have hspec := hpsd.isHermitian.spectrum_real_eq_range_eigenvalues
  have hmem_spec (c : ℝ) (i : Fin n) (hi : d i = (c : 𝕜)) :
      c ∈ Set.range hpsd.isHermitian.eigenvalues := by
    rw [← hspec, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    have hdiag : c • (1 : Matrix (Fin n) (Fin n) 𝕜) - M =
        Matrix.diagonal fun j ↦ (c : 𝕜) - d j := by
      ext j k
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs <;> simp [Algebra.smul_def]
    rw [hdiag, Matrix.det_diagonal]
    exact fun hu ↦ hu.ne_zero (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]))
  have hmem2 : (2 : ℝ) ∈ Set.range A.2.1.isHermitian.eigenvalues :=
    hmem_spec 2 ⟨0, by omega⟩ (by simpa [d] using (RCLike.ofReal_ofNat 2).symm)
  have hmem1 : (1 : ℝ) ∈ Set.range A.2.1.isHermitian.eigenvalues :=
    hmem_spec 1 ⟨1, by omega⟩ (by simp [d])
  exact colMatroid_casazzaExtension_ne_dual_of_two_pos_eigenvalues A
    (by norm_num) (by norm_num) (by norm_num) hmem2 hmem1 (hG A)

end CasazzaExtension

/-! ### 4. Case II: Kernel Projection Extension and Davis–Kahan `sin Θ` -/

section KerProjExtension

open scoped Matrix.Norms.Frobenius

/-- The kernel projection extension `kerProjExtension 𝕜 n : psdSet 𝕜 n → psdSet 𝕜 n` sending `A`
to `kerProj A.1`. -/
def kerProjExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (A : psdSet 𝕜 n) : psdSet 𝕜 n :=
  ⟨kerProj A.1, orthProjSetK_subset_psdSet (kerProj_mem_orthProjSetK A.2.2.1 A.2.2.2)⟩
/-- Definitional equation for `kerProjExtension`. -/
theorem kerProjExtension_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (A : psdSet 𝕜 n) :
    kerProjExtension 𝕜 n A =
      ⟨kerProj A.1, orthProjSetK_subset_psdSet (kerProj_mem_orthProjSetK A.2.2.1 A.2.2.2)⟩ :=
  by rfl
/-- Underlying matrix of `kerProjExtension 𝕜 n A` is `kerProj A.1`. -/
@[simp, grind =] theorem coe_kerProjExtension {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : psdSet 𝕜 n) :
    (kerProjExtension 𝕜 n A : Matrix (Fin n) (Fin n) 𝕜) = kerProj A.1 := by rfl
/-- Real specialization of `kerProjExtension` on `psdRankDeficientSet n`. -/
abbrev kerProjExtensionReal (n : ℕ) : psdRankDeficientSet n → psdRankDeficientSet n :=
  kerProjExtension ℝ n

/-- `kerProjExtension 𝕜 n` extends `naimarkMapK 𝕜 n` on `orthProjSetK 𝕜 n`. -/
theorem isNaimarkExtension_kerProjExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsNaimarkExtension (kerProjExtension 𝕜 n) :=
  isNaimarkExtension_iff_coe.mpr fun _ hP ↦ kerProj_of_mem_orthProjSetK hP

/-- `kerProjExtension 𝕜 n` is Gale on `psdSet 𝕜 n`. -/
theorem isGale_kerProjExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsGale (kerProjExtension 𝕜 n) := fun A ↦ colMatroid_kerProj_eq_dual A.1

/-- For `2 ≤ n`, `kerProjExtension 𝕜 n` fails to be an involution on `psdSet 𝕜 n`. -/
theorem not_involutive_kerProjExtension {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) :
    ¬ Function.Involutive (kerProjExtension 𝕜 n) := by
  intro hInv
  obtain ⟨P, hP⟩ := (nonempty_orthProjSetK_iff 𝕜 n).mpr hn
  let A : psdSet 𝕜 n := ⟨((2 : ℝ) : 𝕜) • P,
    smul_mem_psdSet (orthProjSetK_subset_psdSet hP) zero_lt_two⟩
  have hc2 : ((2 : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr two_ne_zero
  have hker2 : kerProj (((2 : ℝ) : 𝕜) • P) = kerProj P := by
    rw [eq_kerProj_iff]
    refine ⟨isHermitian_kerProj _, isIdempotentElem_kerProj _, ?_⟩
    rw [range_toEuclideanLin_kerProj]; ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, map_smul, LinearMap.smul_apply,
      smul_eq_zero_iff_right hc2]
  have h1 : kerProjExtension 𝕜 n A =
      ⟨1 - P, orthProjSetK_subset_psdSet (one_sub_mem_orthProjSetK hP)⟩ :=
    Subtype.ext (by rw [coe_kerProjExtension, hker2, kerProj_of_mem_orthProjSetK hP])
  have h2 : kerProjExtension 𝕜 n (kerProjExtension 𝕜 n A) =
      ⟨P, orthProjSetK_subset_psdSet hP⟩ :=
    Subtype.ext (by
      rw [h1, coe_kerProjExtension, kerProj_of_mem_orthProjSetK (one_sub_mem_orthProjSetK hP),
        sub_sub_cancel])
  have heq : P = ((2 : ℝ) : 𝕜) • P := congrArg Subtype.val (h2.symm.trans (hInv A))
  have hsub : (((2 : ℝ) - 1 : ℝ) : 𝕜) • P = 0 := by
    rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul, ← heq, sub_self]
  norm_num at hsub
  exact (mem_orthProjSetK_iff.mp hP).2.2.1 hsub

/-- The `d`-th largest eigenvalue `\lambda_d(A)` (at `0`-based index `d - 1`) of
`A : psdRankStratum 𝕜 n d` (`1 ≤ d ≤ n`). -/
def dthEigenvalue {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (A : psdRankStratum 𝕜 n d) : ℝ :=
  A.2.1.isHermitian.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩
/-- Definitional equation for `dthEigenvalue`. -/
theorem dthEigenvalue_def {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (A : psdRankStratum 𝕜 n d) :
    dthEigenvalue hd1 hdn A =
      A.2.1.isHermitian.eigenvalues₀ ⟨d - 1, by rw [Fintype.card_fin]; omega⟩ := by rfl

/-- For every `A : psdRankStratum 𝕜 n d` (`1 ≤ d ≤ n`), `\lambda_d(A) > 0`. -/
theorem dthEigenvalue_pos {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (A : psdRankStratum 𝕜 n d) : 0 < dthEigenvalue hd1 hdn A := by
  refine lt_of_le_of_ne (A.2.1.eigenvalues₀_nonneg _) fun h0 ↦ ?_
  have hrk_le : A.1.rank ≤ d - 1 := by
    rw [A.2.1.rank_le_iff_eigenvalues₀_eq_zero]; intro i hi
    have hle : A.2.1.isHermitian.eigenvalues₀ i ≤ dthEigenvalue hd1 hdn A :=
      A.2.1.isHermitian.eigenvalues₀_antitone (show (⟨d - 1, _⟩ : Fin _) ≤ i from hi)
    linarith [A.2.1.eigenvalues₀_nonneg i]
  have hrk := A.2.2; omega

private lemma sq_frobenius_starProjection_sub {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (U V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
        (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n))
        (U.starProjection.toLinearMap - V.starProjection.toLinearMap) ^ 2 =
      U.sinThetaFrobenius V ^ 2 + V.sinThetaFrobenius U ^ 2 := by
  let E := EuclideanSpace 𝕜 (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) 𝕜
  let P : E →ₗ[𝕜] E := U.starProjection.toLinearMap
  let Q : E →ₗ[𝕜] E := V.starProjection.toLinearMap
  have hP_adj : P.adjoint = P :=
    ((LinearMap.eq_adjoint_iff P P).mpr fun x y ↦ inner_starProjection_left_eq_right U x y).symm
  have hQ_adj : Q.adjoint = Q :=
    ((LinearMap.eq_adjoint_iff Q Q).mpr fun x y ↦ inner_starProjection_left_eq_right V x y).symm
  have hP_idem : P ∘ₗ P = P :=
    ContinuousLinearMap.IsIdempotentElem.toLinearMap U.isIdempotentElem_starProjection
  have hQ_idem : Q ∘ₗ Q = Q :=
    ContinuousLinearMap.IsIdempotentElem.toLinearMap V.isIdempotentElem_starProjection
  have htr_frob (T : E →ₗ[𝕜] E) :
      LinearMap.trace 𝕜 E (T.adjoint ∘ₗ T) =
        ((TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E T ^ 2 : ℝ) : 𝕜) := by
    rw [T.trace_adjoint_comp_self_eq_sum_norm_apply_sq b,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b T]
  have hsin {W₁ W₂ : Submodule 𝕜 E} :
      (W₁.sinThetaMap W₂ : E →ₗ[𝕜] E) =
        (1 - W₂.starProjection.toLinearMap) ∘ₗ W₁.starProjection.toLinearMap := by
    ext x : 1
    simp only [ContinuousLinearMap.coe_coe, Submodule.sinThetaMap_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, W₂.starProjection_orthogonal', sub_apply, one_apply_eq_self]
  have hgram_sub : (P - Q).adjoint ∘ₗ (P - Q) = P - P ∘ₗ Q - Q ∘ₗ P + Q := by
    rw [map_sub, hP_adj, hQ_adj]; ext x : 1
    have hPP : P (P x) = P x := LinearMap.congr_fun hP_idem x
    have hQQ : Q (Q x) = Q x := LinearMap.congr_fun hQ_idem x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_sub, hPP, hQQ]
    abel
  have hgram_one_sub {R S : E →ₗ[𝕜] E} (hR_adj : R.adjoint = R) (hS_adj : S.adjoint = S)
      (hR_idem : R ∘ₗ R = R) (hS_idem : S ∘ₗ S = S) :
      ((1 - S) ∘ₗ R).adjoint ∘ₗ ((1 - S) ∘ₗ R) = R - R ∘ₗ S ∘ₗ R := by
    have h1S_adj : (1 - S : E →ₗ[𝕜] E).adjoint = 1 - S := by simp [hS_adj]
    have h1S_idem : (1 - S) ∘ₗ (1 - S) = 1 - S := by
      ext x : 1
      have hSS : S (S x) = S x := LinearMap.congr_fun hS_idem x
      simp [LinearMap.sub_apply, map_sub, hSS]
    calc ((1 - S) ∘ₗ R).adjoint ∘ₗ ((1 - S) ∘ₗ R)
        = R ∘ₗ ((1 - S) ∘ₗ (1 - S)) ∘ₗ R := by rw [LinearMap.adjoint_comp, hR_adj, h1S_adj]; rfl
      _ = R ∘ₗ (1 - S) ∘ₗ R := by rw [h1S_idem]
      _ = R - R ∘ₗ S ∘ₗ R := by
          ext x : 1
          have hRR : R (R x) = R x := LinearMap.congr_fun hR_idem x
          simp [LinearMap.sub_apply, map_sub, hRR]
  have htr_RSR {R S : E →ₗ[𝕜] E} (hR_idem : R ∘ₗ R = R) :
      LinearMap.trace 𝕜 E (R ∘ₗ S ∘ₗ R) = LinearMap.trace 𝕜 E (R ∘ₗ S) := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm' R (R ∘ₗ S), ← LinearMap.comp_assoc,
      hR_idem]
  have hcast :
      ((TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (P - Q) ^ 2 : ℝ) : 𝕜) =
        ((U.sinThetaFrobenius V ^ 2 + V.sinThetaFrobenius U ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_add, Submodule.sinThetaFrobenius_def, Submodule.sinThetaFrobenius_def,
      ← htr_frob, ← htr_frob, ← htr_frob, hsin, hsin, hgram_sub,
      hgram_one_sub hP_adj hQ_adj hP_idem hQ_idem, hgram_one_sub hQ_adj hP_adj hQ_idem hP_idem]
    simp only [map_add, map_sub, htr_RSR hP_idem, htr_RSR hQ_idem]; abel
  exact RCLike.ofReal_injective hcast

private lemma finrank_ker_toEuclideanLin {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝕜) :
    finrank 𝕜 ↥(LinearMap.ker (Matrix.toEuclideanLin M)) = n - M.rank := by
  rw [← range_toEuclideanLin_kerProj, ← Matrix.rank_eq_finrank_range_toEuclideanLin, rank_kerProj]

/-- For any `A, B : psdRankStratum 𝕜 n d`, `‖kerProj A.1 - kerProj B.1‖ = \sqrt{2} ‖\sin\Theta‖_F`.
-/
theorem frobenius_kerProj_sub_eq_sqrt_two_mul_sinThetaFrobenius {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    (A B : psdRankStratum 𝕜 n d) :
    ‖kerProj A.1 - kerProj B.1‖ =
      Real.sqrt 2 *
        (LinearMap.ker (Matrix.toEuclideanLin A.1)).sinThetaFrobenius
          (LinearMap.ker (Matrix.toEuclideanLin B.1)) := by
  let U := LinearMap.ker (Matrix.toEuclideanLin A.1)
  let V := LinearMap.ker (Matrix.toEuclideanLin B.1)
  have hfin : finrank 𝕜 U = finrank 𝕜 V := by
    rw [finrank_ker_toEuclideanLin, finrank_ker_toEuclideanLin, A.2.2, B.2.2]
  rw [kerProj_def, kerProj_def, ← map_sub, LinearMap.frobenius_norm_toMatrix]
  have hsq :
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
          (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n))
          (U.starProjection.toLinearMap - V.starProjection.toLinearMap) ^ 2 =
        (Real.sqrt 2 * U.sinThetaFrobenius V) ^ 2 := by
    rw [sq_frobenius_starProjection_sub, Submodule.sinThetaFrobenius_comm V U hfin.symm,
      mul_pow, Real.sq_sqrt (by norm_num), two_mul]
  exact (sq_eq_sq₀ (apply_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg 2) (U.sinThetaFrobenius_nonneg V))).mp hsq

private lemma dthEigenvalue_mul_norm_le_of_mem_ker_orthogonal {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (A : psdRankStratum 𝕜 n d)
    {y : EuclideanSpace 𝕜 (Fin n)} (hy : y ∈ (LinearMap.ker (Matrix.toEuclideanLin A.1))ᗮ) :
    dthEigenvalue hd1 hdn A * ‖y‖ ≤ ‖Matrix.toEuclideanLin A.1 y‖ := by
  let hH := A.2.1.isHermitian
  let v := hH.eigenvectorBasis
  let LA := Matrix.toEuclideanLin A.1
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hLA_symm : LA.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hv_eig (i : Fin n) : LA (v i) = (hH.eigenvalues i : 𝕜) • v i := by
    apply WithLp.ofLp_injective 2
    change A.1 *ᵥ ⇑(hH.eigenvectorBasis i) = ((hH.eigenvalues i : 𝕜) • v i).ofLp
    rw [hH.mulVec_eigenvectorBasis i, WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hterm (i : Fin n) :
      dthEigenvalue hd1 hdn A ^ 2 * ‖⟪v i, y⟫_𝕜‖ ^ 2 ≤ ‖⟪v i, LA y⟫_𝕜‖ ^ 2 := by
    have hin : ⟪v i, LA y⟫_𝕜 = star (hH.eigenvalues i : 𝕜) * ⟪v i, y⟫_𝕜 := by
      rw [← hLA_symm (v i) y, hv_eig i, inner_smul_left]; rfl
    rw [hin, norm_mul, norm_star, RCLike.norm_ofReal, mul_pow, sq_abs]
    by_cases he0 : hH.eigenvalues i = 0
    · have hvi_ker : v i ∈ LinearMap.ker LA := by
        rw [LinearMap.mem_ker, hv_eig i, he0, RCLike.ofReal_zero, zero_smul]
      simp [Submodule.inner_right_of_mem_orthogonal hvi_ker hy]
    · have hei : hH.eigenvalues i = hH.eigenvalues₀ (e.symm i) := rfl
      have hlt_d : ((e.symm i : Fin (Fintype.card (Fin n))) : ℕ) < d := by
        by_contra hge
        exact he0 (hei.trans <|
          A.2.1.eigenvalues₀_eq_zero_of_rank_le A.2.2.le (e.symm i) (Nat.le_of_not_lt hge))
      have hle_eig : dthEigenvalue hd1 hdn A ≤ hH.eigenvalues i := by
        rw [hei, dthEigenvalue_def]
        exact hH.eigenvalues₀_antitone (show ((e.symm i : Fin _) : ℕ) ≤ d - 1 by omega)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (dthEigenvalue_pos hd1 hdn A).le hle_eig 2) (sq_nonneg _)
  have hsum : (dthEigenvalue hd1 hdn A * ‖y‖) ^ 2 ≤ ‖LA y‖ ^ 2 := by
    rw [mul_pow, ← v.sum_sq_norm_inner_right y, ← v.sum_sq_norm_inner_right (LA y),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  exact (sq_le_sq₀ (mul_nonneg (dthEigenvalue_pos hd1 hdn A).le (norm_nonneg y))
    (norm_nonneg _)).mp hsum

/-- Davis–Kahan Frobenius `\sin\Theta` bound for positive-semidefinite kernels of equal rank `d`:
`‖\sin\Theta(\ker A, \ker B)‖_F ≤ ‖A - B‖_F / \lambda_d(A)`. -/
theorem sinThetaFrobenius_ker_le_div_dthEigenvalue {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (A B : psdRankStratum 𝕜 n d) :
    (LinearMap.ker (Matrix.toEuclideanLin A.1)).sinThetaFrobenius
        (LinearMap.ker (Matrix.toEuclideanLin B.1)) ≤
      ‖A.1 - B.1‖ / dthEigenvalue hd1 hdn A := by
  let E := EuclideanSpace 𝕜 (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) 𝕜
  let LA := Matrix.toEuclideanLin A.1
  let LB := Matrix.toEuclideanLin B.1
  let U := LinearMap.ker LA
  let V := LinearMap.ker LB
  have hfin : finrank 𝕜 U = finrank 𝕜 V := by
    rw [finrank_ker_toEuclideanLin, finrank_ker_toEuclideanLin, A.2.2, B.2.2]
  have hd_pos : 0 < dthEigenvalue hd1 hdn A := dthEigenvalue_pos hd1 hdn A
  rw [Submodule.sinThetaFrobenius_comm U V hfin, le_div_iff₀' hd_pos]
  have hLA_proj (x : E) :
      LA (Uᗮ.starProjection (V.starProjection x)) = (LA - LB) (V.starProjection x) := by
    have hsplit := (U.starProjection_add_starProjection_orthogonal (V.starProjection x)).symm
    have hU0 : LA (U.starProjection (V.starProjection x)) = 0 :=
      U.starProjection_apply_mem (V.starProjection x)
    have hV0 : LB (V.starProjection x) = 0 := V.starProjection_apply_mem x
    calc LA (Uᗮ.starProjection (V.starProjection x))
        = LA (U.starProjection (V.starProjection x)) +
            LA (Uᗮ.starProjection (V.starProjection x)) := by rw [hU0, zero_add]
      _ = LA (V.starProjection x) := by rw [← map_add, ← hsplit]
      _ = (LA - LB) (V.starProjection x) := by rw [LinearMap.sub_apply, hV0, sub_zero]
  have hsq_le :
      (dthEigenvalue hd1 hdn A * V.sinThetaFrobenius U) ^ 2 ≤
        TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
          ((LA - LB) ∘ₗ V.starProjection.toLinearMap) ^ 2 := by
    rw [mul_pow, Submodule.sinThetaFrobenius_def,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    have hpt := dthEigenvalue_mul_norm_le_of_mem_ker_orthogonal hd1 hdn A
      (Uᗮ.starProjection_apply_mem (V.starProjection (b i)))
    have hlhs : 0 ≤ dthEigenvalue hd1 hdn A * ‖(V.sinThetaMap U : E →ₗ[𝕜] E) (b i)‖ :=
      mul_nonneg hd_pos.le (norm_nonneg _)
    rw [ContinuousLinearMap.coe_coe, Submodule.sinThetaMap_apply] at hlhs ⊢
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ← hLA_proj]
    exact pow_le_pow_left₀ hlhs hpt 2
  have hstep1 := (sq_le_sq₀ (mul_nonneg hd_pos.le (V.sinThetaFrobenius_nonneg U))
    (apply_nonneg _ _)).mp hsq_le
  have hstep2 : TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
        ((LA - LB) ∘ₗ V.starProjection.toLinearMap) ≤
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (LA - LB) := by
    rw [← TauCeti.UnitarilyInvariantSeminorm.schatten_two]
    simpa only [one_mul] using
      TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_right 2 (LA - LB)
        V.starProjection.toLinearMap zero_le_one fun x ↦ by
          simpa using V.norm_starProjection_apply_le x
  have htoMat : (LA - LB).toMatrix b.toBasis b.toBasis = A.1 - B.1 := by
    rw [show LA - LB = Matrix.toEuclideanLin (A.1 - B.1) from (map_sub _ A.1 B.1).symm,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hfrob_eq : TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E (LA - LB) = ‖A.1 - B.1‖ := by
    rw [← LinearMap.frobenius_norm_toMatrix (LA - LB) b b, htoMat]
  exact hstep1.trans (hstep2.trans hfrob_eq.le)

/-- Combined Davis–Kahan Frobenius perturbation bound for kernel orthogonal projections on
`psdRankStratum 𝕜 n d`:
`‖kerProj A.1 - kerProj B.1‖ ≤ \sqrt{2} * (‖A.1 - B.1‖ / dthEigenvalue hd1 hdn A)`. -/
theorem frobenius_kerProj_sub_le {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (A B : psdRankStratum 𝕜 n d) :
    ‖kerProj A.1 - kerProj B.1‖ ≤
      Real.sqrt 2 * (‖A.1 - B.1‖ / dthEigenvalue hd1 hdn A) := by
  rw [frobenius_kerProj_sub_eq_sqrt_two_mul_sinThetaFrobenius A B]
  exact mul_le_mul_of_nonneg_left (sinThetaFrobenius_ker_le_div_dthEigenvalue hd1 hdn A B)
    (Real.sqrt_nonneg 2)

/-- `kerProjExtension 𝕜 n` is stratum-wise continuous on `psdSet 𝕜 n`. -/
theorem isStratumContinuous_kerProjExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsStratumContinuous (kerProjExtension 𝕜 n) := by
  rw [isStratumContinuous_iff_coe]
  intro d hd1 hdn
  apply continuous_matrix; intro i j
  rw [continuous_iff_continuousAt]; intro A
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let lam := dthEigenvalue hd1 hdn.le A
  let bound : psdRankStratum 𝕜 n d → ℝ := fun B ↦
    Real.sqrt 2 * ((∑ r : Fin n, ∑ s : Fin n, ‖A.1 r s - B.1 r s‖ ^ 2).sqrt / lam)
  have hsum_cont : Continuous (fun B : psdRankStratum 𝕜 n d ↦
      ∑ r : Fin n, ∑ s : Fin n, ‖A.1 r s - B.1 r s‖ ^ 2) :=
    continuous_sum_finset Finset.univ fun r _ ↦
      continuous_sum_finset Finset.univ fun s _ ↦
        ((continuous_const.sub (continuous_subtype_val.matrix_elem r s)).norm).pow 2
  have hcont_bound : Continuous bound :=
    continuous_const.mul ((Real.continuous_sqrt.comp hsum_cont).div_const lam)
  have htend0 : Filter.Tendsto bound (𝓝 A) (𝓝 0) := by
    simpa [bound] using hcont_bound.tendsto A
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun B ↦ ?_) htend0
  have hfrob : ‖A.1 - B.1‖ = (∑ r : Fin n, ∑ s : Fin n, ‖A.1 r s - B.1 r s‖ ^ 2).sqrt := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      rw [Matrix.sub_apply, Real.rpow_two]
  calc ‖(kerProjExtension 𝕜 n ⟨B.1, psdRankStratum_subset_psdSet hd1 hdn B.2⟩).1 i j -
          (kerProjExtension 𝕜 n ⟨A.1, psdRankStratum_subset_psdSet hd1 hdn A.2⟩).1 i j‖
      = ‖(kerProj A.1 - kerProj B.1) i j‖ := by
        rw [coe_kerProjExtension, coe_kerProjExtension, Matrix.sub_apply, norm_sub_rev]
    _ ≤ ‖kerProj A.1 - kerProj B.1‖ := Matrix.norm_apply_le_frobenius_norm _ i j
    _ ≤ Real.sqrt 2 * (‖A.1 - B.1‖ / lam) := frobenius_kerProj_sub_le hd1 hdn.le A B
    _ = bound B := by rw [hfrob]

end KerProjExtension

/-! ### 5. Case III: Matroid Fibers and the Schröder–Bernstein Extension -/

section SchroederBernsteinExtension

/-- The set `\mathrm{M}(n)` of matroids on `Fin n` represented by matrices in `psdSet 𝕜 n`. -/
def matroidSet (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Set (Matroid (Fin n)) :=
  {M | ∃ A : psdSet 𝕜 n, colMatroid A.1 = M}
/-- Definitional equation for `matroidSet`. -/
theorem matroidSet_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    matroidSet 𝕜 n = {M | ∃ A : psdSet 𝕜 n, colMatroid A.1 = M} := by rfl
/-- Membership criterion for `matroidSet 𝕜 n`. -/
@[simp, grind =] theorem mem_matroidSet_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {M : Matroid (Fin n)} : M ∈ matroidSet 𝕜 n ↔ ∃ A : psdSet 𝕜 n, colMatroid A.1 = M := by
  rw [matroidSet_def]; rfl

/-- The fiber `S_M ⊆ psdSet 𝕜 n` of matrices whose column matroid is `M`. -/
def matroidFiber {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (M : Matroid (Fin n)) : Set (psdSet 𝕜 n) :=
  {A | colMatroid A.1 = M}
/-- Definitional equation for `matroidFiber`. -/
theorem matroidFiber_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (M : Matroid (Fin n)) :
    (matroidFiber M : Set (psdSet 𝕜 n)) = {A | colMatroid A.1 = M} := by rfl
/-- Membership criterion for `matroidFiber M`. -/
@[simp, grind =] theorem mem_matroidFiber_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {M : Matroid (Fin n)} {A : psdSet 𝕜 n} : A ∈ matroidFiber M ↔ colMatroid A.1 = M := by
  rw [matroidFiber_def]; rfl

/-- `matroidSet 𝕜 n` is finite. -/
theorem finite_matroidSet (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : (matroidSet 𝕜 n).Finite := by
  let basesOf : Matroid (Fin n) → Set (Set (Fin n)) := fun M ↦ {B : Set (Fin n) | M.IsBase B}
  have hinj : Set.InjOn basesOf (matroidSet 𝕜 n) := by
    rintro M₁ ⟨A₁, rfl⟩ M₂ ⟨A₂, rfl⟩ hEq
    exact Matroid.ext_isBase (by simp) fun B _ ↦ Set.ext_iff.mp hEq B
  exact (Set.toFinite (basesOf '' matroidSet 𝕜 n)).of_finite_image hinj

/-- Gale duality preserves `matroidSet 𝕜 n`. -/
theorem dual_mem_matroidSet_of_mem {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : Matroid (Fin n)}
    (hM : M ∈ matroidSet 𝕜 n) : M✶ ∈ matroidSet 𝕜 n := by
  obtain ⟨A, rfl⟩ := hM; exact ⟨kerProjExtension 𝕜 n A, colMatroid_kerProj_eq_dual A.1⟩

/-- Every matroid fiber `matroidFiber M` is closed under scaling by positive real scalars `0 < c`.
-/
theorem smul_mem_matroidFiber {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : Matroid (Fin n)}
    {A : psdSet 𝕜 n} (hA : A ∈ matroidFiber M) {c : ℝ} (hc : 0 < c) :
    (⟨(c : 𝕜) • A.1, smul_mem_psdSet A.2 hc⟩ : psdSet 𝕜 n) ∈ matroidFiber M := by
  rw [mem_matroidFiber_iff] at hA ⊢
  exact (colMatroid_smul_of_ne_zero A.1 (RCLike.ofReal_ne_zero.mpr hc.ne')).trans hA

private lemma mk_rclike_eq_continuum (𝕜 : Type*) [RCLike 𝕜] : #𝕜 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hinj : Function.Injective (fun z : 𝕜 ↦ (RCLike.re z, RCLike.im z)) :=
      fun z w h ↦ RCLike.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    simpa [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.continuum_mul_self] using
      Cardinal.lift_mk_le_lift_mk_of_injective hinj
  · simpa [Cardinal.mk_real] using
      Cardinal.lift_mk_le_lift_mk_of_injective (RCLike.ofReal_injective (K := 𝕜))

/-- For every `M ∈ matroidSet 𝕜 n`, `{A : psdSet 𝕜 n | colMatroid A.1 = M ∧ A.1 ∉ orthProjSetK 𝕜 n}`
has continuum cardinality. -/
theorem mk_matroidFiber_diff_orthProjSetK_eq_continuum {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {M : Matroid (Fin n)} (hM : M ∈ matroidSet 𝕜 n) :
    Cardinal.mk ↥{A : psdSet 𝕜 n | colMatroid A.1 = M ∧ A.1 ∉ orthProjSetK 𝕜 n} =
      Cardinal.continuum := by
  obtain ⟨A₀, hA₀⟩ := hM
  have hn : 0 < n := Nat.zero_le A₀.1.rank |>.trans_lt A₀.2.2.2
  refine le_antisymm ?_ ?_
  · let toTuple : {A : psdSet 𝕜 n | colMatroid A.1 = M ∧ A.1 ∉ orthProjSetK 𝕜 n} →
        (Fin n × Fin n → 𝕜) := fun A p ↦ A.1.1 p.1 p.2
    have hinj : Function.Injective toTuple :=
      fun A B h ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ congrFun h (i, j)
    have hmat : #(Fin n × Fin n → 𝕜) = Cardinal.continuum := by
      rw [Cardinal.mk_arrow, mk_rclike_eq_continuum, Cardinal.mk_prod, Cardinal.mk_fintype,
        Fintype.card_fin, Cardinal.lift_natCast, ← Nat.cast_mul, Cardinal.lift_continuum,
        Cardinal.lift_natCast]
      exact Cardinal.power_nat_eq Cardinal.aleph0_le_continuum (Nat.mul_pos hn hn)
    exact (Cardinal.mk_le_of_injective hinj).trans hmat.le
  · let Q₀ : orthProjSetK 𝕜 n := ⟨kerProj A₀.1, kerProj_mem_orthProjSetK A₀.2.2.1 A₀.2.2.2⟩
    let P₀ : orthProjSetK 𝕜 n := naimarkMapK 𝕜 n Q₀
    obtain ⟨_, hP₀_idem, hP₀_ne, _⟩ := mem_orthProjSetK_iff.mp P₀.2
    have hP₀_mat : colMatroid P₀.1 = M := by
      rw [colMatroid_naimarkMapK, colMatroid_kerProj_eq_dual, Matroid.dual_dual, hA₀]
    let emb : ℝ → {A : psdSet 𝕜 n | colMatroid A.1 = M ∧ A.1 ∉ orthProjSetK 𝕜 n} := fun x ↦
      let c : ℝ := Real.exp x + 1
      have hc_gt : 1 < c := by dsimp [c]; linarith [Real.exp_pos x]
      have hc_pos : 0 < c := zero_lt_one.trans hc_gt
      ⟨⟨(c : 𝕜) • P₀.1, smul_mem_psdSet (orthProjSetK_subset_psdSet P₀.2) hc_pos⟩,
        (colMatroid_smul_of_ne_zero P₀.1 (RCLike.ofReal_ne_zero.mpr hc_pos.ne')).trans hP₀_mat,
        fun hmem ↦ by
          have hidem : ((c : 𝕜) • P₀.1) * ((c : 𝕜) • P₀.1) = (c : 𝕜) • P₀.1 :=
            (mem_orthProjSetK_iff.mp hmem).2.1.eq
          rw [Matrix.smul_mul, Matrix.mul_smul, hP₀_idem.eq, smul_smul, ← RCLike.ofReal_mul]
            at hidem
          have hsub : (((c * c - c : ℝ) : 𝕜)) • P₀.1 = 0 := by
            rw [RCLike.ofReal_sub, sub_smul, hidem, sub_self]
          rcases smul_eq_zero.mp hsub with hc0 | hP0
          · have hreal : c * c - c = 0 := RCLike.ofReal_eq_zero.mp hc0; nlinarith
          · exact hP₀_ne hP0⟩
    have hemb_inj : Function.Injective emb := by
      intro x y hxy
      have hmat_eq : ((Real.exp x + 1 : ℝ) : 𝕜) • P₀.1 = ((Real.exp y + 1 : ℝ) : 𝕜) • P₀.1 :=
        congrArg (fun z ↦ z.1.1) hxy
      have hsub : ((((Real.exp x + 1) - (Real.exp y + 1) : ℝ) : 𝕜)) • P₀.1 = 0 := by
        rw [RCLike.ofReal_sub, sub_smul, hmat_eq, sub_self]
      rcases smul_eq_zero.mp hsub with hc0 | hP0
      · have hreal : (Real.exp x + 1) - (Real.exp y + 1) = 0 := RCLike.ofReal_eq_zero.mp hc0
        exact Real.exp_injective (by linarith)
      · exact absurd hP0 hP₀_ne
    simpa [Cardinal.mk_real] using Cardinal.lift_mk_le_lift_mk_of_injective hemb_inj

private def nonProjMatroidFiber (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (M : Matroid (Fin n)) :
    Set (psdSet 𝕜 n) := {A : psdSet 𝕜 n | colMatroid A.1 = M ∧ A.1 ∉ orthProjSetK 𝕜 n}

private def rawFiberEquiv {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : Matroid (Fin n)}
    (hM : M ∈ matroidSet 𝕜 n) :
    ↥(nonProjMatroidFiber 𝕜 n M) ≃ ↥(nonProjMatroidFiber 𝕜 n M✶) :=
  Classical.choice <| Cardinal.eq.mp <|
    (mk_matroidFiber_diff_orthProjSetK_eq_continuum hM).trans
      (mk_matroidFiber_diff_orthProjSetK_eq_continuum (dual_mem_matroidSet_of_mem hM)).symm

private def rawFiberFwd (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (M : Matroid (Fin n))
    (A : psdSet 𝕜 n) : psdSet 𝕜 n := by
  classical
  exact if h : M ∈ matroidSet 𝕜 n ∧ A ∈ nonProjMatroidFiber 𝕜 n M then
    (rawFiberEquiv h.1 ⟨A, h.2⟩).1 else A

private def rawFiberInv (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (M : Matroid (Fin n))
    (B : psdSet 𝕜 n) : psdSet 𝕜 n := by
  classical
  exact if h : M ∈ matroidSet 𝕜 n ∧ B ∈ nonProjMatroidFiber 𝕜 n M✶ then
    ((rawFiberEquiv h.1).symm ⟨B, h.2⟩).1 else B

private lemma rawFiberFwd_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : Matroid (Fin n)}
    {A : psdSet 𝕜 n} (hM : M ∈ matroidSet 𝕜 n) (hA : A ∈ nonProjMatroidFiber 𝕜 n M) :
    rawFiberFwd 𝕜 n M A = (rawFiberEquiv hM ⟨A, hA⟩).1 := by
  unfold rawFiberFwd; split_ifs with h
  · rfl
  · exact absurd ⟨hM, hA⟩ h

private lemma rawFiberInv_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : Matroid (Fin n)}
    {B : psdSet 𝕜 n} (hM : M ∈ matroidSet 𝕜 n) (hB : B ∈ nonProjMatroidFiber 𝕜 n M✶) :
    rawFiberInv 𝕜 n M B = ((rawFiberEquiv hM).symm ⟨B, hB⟩).1 := by
  unfold rawFiberInv; split_ifs with h
  · rfl
  · exact absurd ⟨hM, hB⟩ h

private lemma rawFiberFwd_mem {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : Matroid (Fin n)}
    {A : psdSet 𝕜 n} (hA : A ∈ nonProjMatroidFiber 𝕜 n M) :
    rawFiberFwd 𝕜 n M A ∈ nonProjMatroidFiber 𝕜 n M✶ := by
  rw [rawFiberFwd_eq ⟨A, hA.1⟩ hA]; exact (rawFiberEquiv ⟨A, hA.1⟩ ⟨A, hA⟩).2

private lemma rawFiberInv_mem {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : Matroid (Fin n)}
    {B : psdSet 𝕜 n} (hM : M ∈ matroidSet 𝕜 n) (hB : B ∈ nonProjMatroidFiber 𝕜 n M✶) :
    rawFiberInv 𝕜 n M B ∈ nonProjMatroidFiber 𝕜 n M := by
  rw [rawFiberInv_eq hM hB]; exact ((rawFiberEquiv hM).symm ⟨B, hB⟩).2

private lemma rawFiberInv_rawFiberFwd {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : Matroid (Fin n)}
    {A : psdSet 𝕜 n} (hA : A ∈ nonProjMatroidFiber 𝕜 n M) :
    rawFiberInv 𝕜 n M (rawFiberFwd 𝕜 n M A) = A := by
  have hM : M ∈ matroidSet 𝕜 n := ⟨A, hA.1⟩
  rw [rawFiberInv_eq hM (rawFiberFwd_mem hA)]
  have hsub : (⟨rawFiberFwd 𝕜 n M A, rawFiberFwd_mem hA⟩ : ↥(nonProjMatroidFiber 𝕜 n M✶)) =
      rawFiberEquiv hM ⟨A, hA⟩ := Subtype.ext (rawFiberFwd_eq hM hA)
  rw [hsub, Equiv.symm_apply_apply]

private lemma rawFiberFwd_rawFiberInv {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : Matroid (Fin n)}
    {B : psdSet 𝕜 n} (hM : M ∈ matroidSet 𝕜 n) (hB : B ∈ nonProjMatroidFiber 𝕜 n M✶) :
    rawFiberFwd 𝕜 n M (rawFiberInv 𝕜 n M B) = B := by
  rw [rawFiberFwd_eq hM (rawFiberInv_mem hM hB)]
  have hsub : (⟨rawFiberInv 𝕜 n M B, rawFiberInv_mem hM hB⟩ : ↥(nonProjMatroidFiber 𝕜 n M)) =
      (rawFiberEquiv hM).symm ⟨B, hB⟩ := Subtype.ext (rawFiberInv_eq hM hB)
  rw [hsub, Equiv.apply_symm_apply]

private def pairedFiberMap (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (M : Matroid (Fin n))
    (A : psdSet 𝕜 n) : psdSet 𝕜 n := by
  classical
  exact if M = M✶ then A
    else if WellOrderingRel M M✶ then rawFiberFwd 𝕜 n M A
    else rawFiberInv 𝕜 n M✶ A

private lemma pairedFiberMap_mem {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : Matroid (Fin n)}
    {A : psdSet 𝕜 n} (hA : A ∈ nonProjMatroidFiber 𝕜 n M) :
    pairedFiberMap 𝕜 n M A ∈ nonProjMatroidFiber 𝕜 n M✶ := by
  unfold pairedFiberMap; split_ifs with hself
  · rwa [← hself]
  · exact rawFiberFwd_mem hA
  · exact rawFiberInv_mem (dual_mem_matroidSet_of_mem ⟨A, hA.1⟩) (by rwa [Matroid.dual_dual])

private lemma pairedFiberMap_involutive {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : Matroid (Fin n)}
    {A : psdSet 𝕜 n} (hA : A ∈ nonProjMatroidFiber 𝕜 n M) :
    pairedFiberMap 𝕜 n M✶ (pairedFiberMap 𝕜 n M A) = A := by
  by_cases hself : M = M✶
  · have h1 : pairedFiberMap 𝕜 n M A = A := by unfold pairedFiberMap; split_ifs; rfl
    rw [h1, ← hself, h1]
  · have hself_d : ¬ (M✶ = M✶✶) := by rw [Matroid.dual_dual]; exact Ne.symm hself
    by_cases hlt : WellOrderingRel M M✶
    · have hnlt_d : ¬ WellOrderingRel M✶ M✶✶ := by rw [Matroid.dual_dual]; exact asymm hlt
      have h1 : pairedFiberMap 𝕜 n M A = rawFiberFwd 𝕜 n M A := by
        unfold pairedFiberMap; split_ifs; rfl
      have h2 : pairedFiberMap 𝕜 n M✶ (rawFiberFwd 𝕜 n M A) =
          rawFiberInv 𝕜 n M (rawFiberFwd 𝕜 n M A) := by
        unfold pairedFiberMap; split_ifs; rw [Matroid.dual_dual]
      rw [h1, h2, rawFiberInv_rawFiberFwd hA]
    · have hlt_d : WellOrderingRel M✶ M✶✶ := by
        rw [Matroid.dual_dual]
        rcases trichotomous_of WellOrderingRel M M✶ with h | h | h
        · exact absurd h hlt
        · exact absurd h hself
        · exact h
      have hMd : M✶ ∈ matroidSet 𝕜 n := dual_mem_matroidSet_of_mem ⟨A, hA.1⟩
      have hAdd : A ∈ nonProjMatroidFiber 𝕜 n M✶✶ := by rwa [Matroid.dual_dual]
      have h1 : pairedFiberMap 𝕜 n M A = rawFiberInv 𝕜 n M✶ A := by
        unfold pairedFiberMap; split_ifs; rfl
      have h2 : pairedFiberMap 𝕜 n M✶ (rawFiberInv 𝕜 n M✶ A) =
          rawFiberFwd 𝕜 n M✶ (rawFiberInv 𝕜 n M✶ A) := by
        unfold pairedFiberMap; split_ifs; rfl
      rw [h1, h2, rawFiberFwd_rawFiberInv hMd hAdd]

/-- The Schröder–Bernstein extension `schroederBernsteinExtension 𝕜 n : psdSet 𝕜 n → psdSet 𝕜 n`
extending `naimarkMapK 𝕜 n` on `orthProjSetK 𝕜 n` and pairing each non-projector matroid fiber
`S_M \ P(n)` involutively with `S_{M✶} \ P(n)`. -/
def schroederBernsteinExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (A : psdSet 𝕜 n) :
    psdSet 𝕜 n := by
  classical
  exact if hP : A.1 ∈ orthProjSetK 𝕜 n then orthProjToPsd 𝕜 n (naimarkMapK 𝕜 n ⟨A.1, hP⟩)
  else pairedFiberMap 𝕜 n (colMatroid A.1) A

/-- Real specialization of `schroederBernsteinExtension` on `psdRankDeficientSet n`. -/
abbrev schroederBernsteinExtensionReal (n : ℕ) :
    psdRankDeficientSet n → psdRankDeficientSet n := schroederBernsteinExtension ℝ n

/-- `schroederBernsteinExtension 𝕜 n` extends `naimarkMapK 𝕜 n` on `orthProjSetK 𝕜 n`. -/
theorem isNaimarkExtension_schroederBernsteinExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsNaimarkExtension (schroederBernsteinExtension 𝕜 n) := by
  intro P; unfold schroederBernsteinExtension; split_ifs with hP
  · rfl
  · exact absurd P.2 hP

/-- `schroederBernsteinExtension 𝕜 n` is Gale on `psdSet 𝕜 n`. -/
theorem isGale_schroederBernsteinExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsGale (schroederBernsteinExtension 𝕜 n) := by
  intro A; unfold schroederBernsteinExtension; split_ifs with hP
  · rw [coe_orthProjToPsd]; exact colMatroid_naimarkMapK ⟨A.1, hP⟩
  · exact (pairedFiberMap_mem (M := colMatroid A.1) (A := A) ⟨rfl, hP⟩).1

/-- `schroederBernsteinExtension 𝕜 n` is an involution on `psdSet 𝕜 n`. -/
theorem involutive_schroederBernsteinExtension (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Function.Involutive (schroederBernsteinExtension 𝕜 n) := by
  intro A
  by_cases hP : A.1 ∈ orthProjSetK 𝕜 n
  · have hE1 : schroederBernsteinExtension 𝕜 n A =
        orthProjToPsd 𝕜 n (naimarkMapK 𝕜 n ⟨A.1, hP⟩) := by
      unfold schroederBernsteinExtension; split_ifs; rfl
    rw [hE1]
    have hNP : (orthProjToPsd 𝕜 n (naimarkMapK 𝕜 n ⟨A.1, hP⟩)).1 ∈ orthProjSetK 𝕜 n :=
      (naimarkMapK 𝕜 n ⟨A.1, hP⟩).2
    have hE2 : schroederBernsteinExtension 𝕜 n (orthProjToPsd 𝕜 n (naimarkMapK 𝕜 n ⟨A.1, hP⟩)) =
        orthProjToPsd 𝕜 n (naimarkMapK 𝕜 n (naimarkMapK 𝕜 n ⟨A.1, hP⟩)) := by
      unfold schroederBernsteinExtension; split_ifs; rfl
    rw [hE2, involutive_naimarkMapK 𝕜 n ⟨A.1, hP⟩]; rfl
  · have hA : A ∈ nonProjMatroidFiber 𝕜 n (colMatroid A.1) := ⟨rfl, hP⟩
    have hB := pairedFiberMap_mem hA
    have hB_not : (pairedFiberMap 𝕜 n (colMatroid A.1) A).1 ∉ orthProjSetK 𝕜 n := hB.2
    have hE1 : schroederBernsteinExtension 𝕜 n A = pairedFiberMap 𝕜 n (colMatroid A.1) A := by
      unfold schroederBernsteinExtension; split_ifs; rfl
    rw [hE1]
    have hE2 : schroederBernsteinExtension 𝕜 n (pairedFiberMap 𝕜 n (colMatroid A.1) A) =
        pairedFiberMap 𝕜 n (colMatroid (pairedFiberMap 𝕜 n (colMatroid A.1) A).1)
          (pairedFiberMap 𝕜 n (colMatroid A.1) A) := by
      unfold schroederBernsteinExtension; split_ifs; rfl
    rw [hE2, hB.1, pairedFiberMap_involutive hA]

end SchroederBernsteinExtension

end Papers.arxiv_2504_09534
