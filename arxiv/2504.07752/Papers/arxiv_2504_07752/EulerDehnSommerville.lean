module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2504_07752.GaleNeighborly

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contractions, Deletions, and Total Face Numbers of Simple Arrangements

Formalization of deletion and contraction of vector configurations and total face numbers of simple
arrangements from Streltsova–Wagner (`arXiv:2504.07752`), proved under standard Lean axioms.

## Main declarations

- `deleteConfig`, `inGeneralPosition_deleteConfig`, `isPointed_deleteConfig`,
  `fCount_deleteConfig_eq_zero_of_le`: deletion $V \setminus v_i$ and preservation of general
  position, pointedness, and coneighborly vanishing bounds.
- `contractBasis`, `contractConfig`, `inGeneralPosition_contractConfig`,
  `dissectionPatterns_contractConfig`, `isGaleDualConfig_contract_delete`,
  `isGaleDualConfig_delete_contract`, `fCount_contractConfig_eq_zero_of_le`,
  `isExtremalSet_contractConfig_of_card_eq`: contraction $V / v_i$ onto $v_i^\perp$, Gale duality
  $(V / v_i)^* = V^* \setminus v_i^*$, and preservation of coneighborly and neighborly properties.
- `mem_dissectionPatterns_of_signLe`, `lifts_dichotomy`: local sign refinement and deletion-lift
  dichotomy.
- `totalFaces`, `totalFaces_delete_contract_zero`, `totalFaces_delete_contract_succ`,
  `fPoly_eval_one_right`, `fPoly_eval_int_one`, `fPoly_eval_neg_one_one`,
  `totalFaces_eq_sum_choose`: total codimension-$s$ face counts across all levels and univariate
  evaluation $f_V(x, 1)$.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 1.1 (`eq:total-number-faces`, `eq:f-tutte`, L222–235): `totalFaces`,
  `totalFaces_eq_sum_choose`, `fPoly_eval_one_right`.
- Section 3.2 (`sec:deletion-contraction`, L676–683) and Appendix A (L799–834): `deleteConfig`,
  `contractConfig`, `isGaleDualConfig_contract_delete`, `isGaleDualConfig_delete_contract`,
  `isPointed_deleteConfig`, `fCount_deleteConfig_eq_zero_of_le`,
  `fCount_contractConfig_eq_zero_of_le`, `isExtremalSet_contractConfig_of_card_eq`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### 1. Sign-Vector Coordinate Insertion Helpers and Contractions/Deletions -/

section DeletionContraction

lemma insertNth_self_comp_succAbove {α : Type*} {n : ℕ} (i : Fin (n + 1))
    (F : Fin (n + 1) → α) : Fin.insertNth i (F i) (F ∘ i.succAbove) = F := by
  ext j
  rcases eq_or_ne j i with rfl | hne
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne; simp

private lemma card_filter_insertNth {n : ℕ} (i : Fin (n + 1)) (c : SignType)
    (F' : Fin n → SignType) (P : SignType → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin (n + 1) ↦
      P (Fin.insertNth (α := fun _ ↦ SignType) i c F' j)).card =
      (if P c then 1 else 0) + (Finset.univ.filter fun k : Fin n ↦ P (F' k)).card := by
  rw [Finset.card_filter, Fin.sum_univ_succAbove _ i, Finset.card_filter]
  simp

lemma zeroCount_insertNth {n : ℕ} (i : Fin (n + 1)) (c : SignType)
    (F' : Fin n → SignType) :
    zeroCount (Fin.insertNth i c F') = (if c = 0 then 1 else 0) + zeroCount F' := by
  classical simpa [zeroCount_def] using card_filter_insertNth i c F' (· = 0)

lemma negCount_insertNth {n : ℕ} (i : Fin (n + 1)) (c : SignType)
    (F' : Fin n → SignType) :
    negCount (Fin.insertNth i c F') = (if c = -1 then 1 else 0) + negCount F' := by
  classical simpa [negCount_def] using card_filter_insertNth i c F' (· = -1)

lemma posCount_insertNth {n : ℕ} (i : Fin (n + 1)) (c : SignType)
    (F' : Fin n → SignType) :
    posCount (Fin.insertNth i c F') = (if c = 1 then 1 else 0) + posCount F' := by
  classical simpa [posCount_def] using card_filter_insertNth i c F' (· = 1)

lemma zeroCount_lt_of_mem_dissectionPatterns {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) {F : Fin n → SignType} (hF : F ∈ dissectionPatterns V) :
    zeroCount F < r := by
  by_contra hge; push Not at hge
  have hz := fCount_eq_zero_of_not_bounds hV (s := zeroCount F) (t := negCount F)
    (fun h ↦ not_lt_of_ge hge h.1)
  rw [fCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  exact hz ((mem_dissectionFinset_iff V F).mpr hF) ⟨rfl, rfl⟩

lemma mem_dissectionPatterns_of_card_eq {r : ℕ} {V : Fin r → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (F : Fin r → SignType) :
    F ∈ dissectionPatterns V ↔ F ≠ 0 := by
  refine ⟨fun hF ↦ ((mem_dissectionPatterns_iff_linearCovectors (le_refl r) hV F).mp hF).2,
    fun hF0 ↦ ?_⟩
  by_contra hnot
  obtain ⟨G, hG, _⟩ := (not_mem_dissectionPatterns_of_ne_zero_iff (le_refl r) hV hF0).mp hnot
  obtain ⟨c, hc0, hsum, _⟩ := (mem_dependencyPatterns_iff V G).mp hG
  have hli : LinearIndependent ℝ V :=
    (TauCeti.inGeneralPosition_iff_linearIndependent (Fintype.card_fin r)).mp hV
  exact hc0 (funext (Fintype.linearIndependent_iff.mp hli c hsum))

/-- Deletion $V \setminus v_i$ of the $i$-th vector from a configuration
$V : \mathrm{Fin}\, (n + 1) \to \mathrm{Fin}\, r \to \mathbb{R}$. -/
def deleteConfig {n r : ℕ} (V : Fin (n + 1) → Fin r → ℝ) (i : Fin (n + 1)) :
    Fin n → Fin r → ℝ := V ∘ i.succAbove

lemma deleteConfig_def {n r : ℕ} (V : Fin (n + 1) → Fin r → ℝ) (i : Fin (n + 1)) :
    deleteConfig V i = V ∘ i.succAbove := by rfl

@[simp, grind =]
lemma deleteConfig_apply {n r : ℕ} (V : Fin (n + 1) → Fin r → ℝ) (i : Fin (n + 1)) (k : Fin n) :
    deleteConfig V i k = V (i.succAbove k) := by rfl

/-- Deleting a vector preserves `TauCeti.InGeneralPosition`. -/
theorem inGeneralPosition_deleteConfig {n r : ℕ} {V : Fin (n + 1) → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (i : Fin (n + 1)) :
    TauCeti.InGeneralPosition (deleteConfig V i) :=
  hV.comp_injective i.succAbove Fin.succAbove_right_injective

/-- Deleting a vector preserves pointedness. -/
theorem isPointed_deleteConfig {n r : ℕ} {V : Fin (n + 1) → Fin r → ℝ}
    (hV : IsPointed V) (i : Fin (n + 1)) : IsPointed (deleteConfig V i) := by
  rw [isPointed_def] at hV ⊢
  obtain ⟨u, hu⟩ := hV
  exact ⟨u, fun k ↦ hu (i.succAbove k)⟩

/-- Restricting a dissection pattern of `V` along `i.succAbove` gives a dissection pattern of
`deleteConfig V i`. -/
lemma comp_succAbove_mem_dissectionPatterns {n r : ℕ} {V : Fin (n + 1) → Fin r → ℝ}
    (i : Fin (n + 1)) {G : Fin (n + 1) → SignType} (hG : G ∈ dissectionPatterns V) :
    (G ∘ i.succAbove) ∈ dissectionPatterns (deleteConfig V i) := by
  rw [mem_dissectionPatterns_iff] at hG ⊢
  obtain ⟨u, hu, hGu⟩ := hG
  exact ⟨u, hu, fun k ↦ hGu (i.succAbove k)⟩

/-- If `f_{s,t}(V) = 0` for all `t ≤ k + 1` (`(k + 1)`-coneighborliness), then
`f_{s,t}(deleteConfig V i) = 0` for all `t ≤ k` (`k`-coneighborliness). -/
theorem fCount_deleteConfig_eq_zero_of_le {n r k : ℕ} {V : Fin (n + 1) → Fin r → ℝ}
    (hV : ∀ s t : ℕ, t ≤ k + 1 → fCount V s t = 0) (i : Fin (n + 1)) :
    ∀ s t : ℕ, t ≤ k → fCount (deleteConfig V i) s t = 0 := by
  classical
  intro s t ht
  rw [fCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F' hF' ⟨_, hneg'⟩
  obtain ⟨u, hu, hFu⟩ := (mem_dissectionPatterns_iff _ _).mp
    ((mem_dissectionFinset_iff _ _).mp hF')
  let F : Fin (n + 1) → SignType := fun j ↦ SignType.sign (u ⬝ᵥ V j)
  have hFM : F ∈ dissectionPatterns V := (mem_dissectionPatterns_iff V F).mpr ⟨u, hu, fun _ ↦ rfl⟩
  have hFcomp : F ∘ i.succAbove = F' := funext fun m ↦ (hFu m).symm
  have hFins : Fin.insertNth i (F i) F' = F := hFcomp ▸ insertNth_self_comp_succAbove i F
  have hnegF : negCount F ≤ k + 1 := by rw [← hFins, negCount_insertNth]; split_ifs <;> omega
  have hz := hV (zeroCount F) (negCount F) hnegF
  rw [fCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  exact hz ((mem_dissectionFinset_iff V F).mpr hFM) ⟨rfl, rfl⟩

/-- Canonical orthonormal basis of the orthogonal complement $v^\perp \subset \mathbb{R}^{r+1}$
for $v \neq 0$ (and $0$ when $v = 0$). -/
noncomputable def contractBasis {r : ℕ} (v : Fin (r + 1) → ℝ) : Fin r → Fin (r + 1) → ℝ := by
  classical
  open scoped EuclideanSpace in
  exact if hv : v = 0 then 0 else
    let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) r
      (fun h : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (r + 1))) = 0 ↦
        hv (congrArg WithLp.ofLp h))
    fun a ↦ WithLp.ofLp (b a : EuclideanSpace ℝ (Fin (r + 1)))

@[simp]
lemma contractBasis_zero {r : ℕ} : contractBasis (0 : Fin (r + 1) → ℝ) = 0 := by
  classical simp [contractBasis]

/-- Every basis vector of `contractBasis v` is orthogonal to `v`. -/
lemma contractBasis_dotProduct_self {r : ℕ} {v : Fin (r + 1) → ℝ} (hv : v ≠ 0) (a : Fin r) :
    contractBasis v a ⬝ᵥ v = 0 := by
  classical
  open scoped EuclideanSpace in
  dsimp only [contractBasis]
  split_ifs with hv0
  · exact (hv hv0).elim
  · let vE : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 v
    have hvE : vE ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
    let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) r hvE
    simpa [EuclideanSpace.inner_eq_star_dotProduct, vE] using
      (b a).2 vE (Submodule.mem_span_singleton_self vE)

/-- Orthonormality of `contractBasis v` for `v ≠ 0`. -/
lemma contractBasis_orthonormal {r : ℕ} {v : Fin (r + 1) → ℝ} (hv : v ≠ 0) (a b : Fin r) :
    contractBasis v a ⬝ᵥ contractBasis v b = if a = b then 1 else 0 := by
  classical
  open scoped EuclideanSpace in
  dsimp only [contractBasis]
  rw [dite_eq_right_of_eq_false (eq_false hv)]
  let vE : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 v
  have hvE : vE ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  let ob := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) r hvE
  have hinner : inner ℝ (ob a) (ob b) = if a = b then (1 : ℝ) else 0 :=
    orthonormal_iff_ite.mp ob.orthonormal a b
  have hcoe : inner ℝ (ob a : EuclideanSpace ℝ (Fin (r + 1)))
      (ob b : EuclideanSpace ℝ (Fin (r + 1))) = inner ℝ (ob a) (ob b) := rfl
  rw [← hinner, ← hcoe, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- A vector `u ∈ ℝ^(r + 1)` is orthogonal to `v ≠ 0` iff it is a linear combination of
`contractBasis v`. -/
lemma dotProduct_eq_zero_iff_exists_contractBasis {r : ℕ} {v : Fin (r + 1) → ℝ} (hv : v ≠ 0)
    (u : Fin (r + 1) → ℝ) :
    u ⬝ᵥ v = 0 ↔ ∃ u' : Fin r → ℝ, u = ∑ a : Fin r, u' a • contractBasis v a := by
  classical
  open scoped EuclideanSpace in
  constructor
  · intro huv
    let vE : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 v
    have hvE : vE ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
    let ob := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) r hvE
    let uE : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 u
    have huE : uE ∈ (ℝ ∙ vE)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simpa [EuclideanSpace.inner_eq_star_dotProduct, vE, uE, dotProduct_comm] using huv
    let uSub : (ℝ ∙ vE)ᗮ := ⟨uE, huE⟩
    refine ⟨fun a ↦ inner ℝ (ob a) uSub, ?_⟩
    have hval : uE = ∑ a : Fin r, inner ℝ (ob a) uSub •
        (ob a : EuclideanSpace ℝ (Fin (r + 1))) := by
      simpa using congrArg Subtype.val (ob.sum_repr' uSub).symm
    dsimp only [contractBasis]
    rw [dite_eq_right_of_eq_false (eq_false hv)]
    simpa using congrArg WithLp.ofLp hval
  · rintro ⟨u', rfl⟩
    rw [sum_dotProduct]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [smul_dotProduct, contractBasis_dotProduct_self hv a, smul_zero]

private lemma sum_smul_contractBasis_eq_zero_iff {r : ℕ} {v : Fin (r + 1) → ℝ} (hv : v ≠ 0)
    (u' : Fin r → ℝ) : (∑ a : Fin r, u' a • contractBasis v a) = 0 ↔ u' = 0 := by
  refine ⟨fun h0 ↦ funext fun b ↦ ?_, fun h ↦ by simp [h]⟩
  have hdot : contractBasis v b ⬝ᵥ (∑ a : Fin r, u' a • contractBasis v a) = 0 := by
    rw [h0, dotProduct_zero]
  rw [dotProduct_sum] at hdot
  have hsimp : ∀ a : Fin r,
      contractBasis v b ⬝ᵥ (u' a • contractBasis v a) = if b = a then u' a else 0 := fun a ↦ by
    rw [dotProduct_smul, contractBasis_orthonormal hv b a, smul_eq_mul]; split_ifs <;> ring
  simpa [hsimp] using hdot

/-- Contraction $V / v_i$ of $V : \mathrm{Fin}\, (n + 1) \to \mathrm{Fin}\, (r + 1) \to \mathbb{R}$
obtained by orthogonally projecting the remaining $n$ vectors onto $v_i^\perp \cong \mathbb{R}^r$.
-/
noncomputable def contractConfig {n r : ℕ} (V : Fin (n + 1) → Fin (r + 1) → ℝ)
    (i : Fin (n + 1)) : Fin n → Fin r → ℝ :=
  fun k a ↦ contractBasis (V i) a ⬝ᵥ V (i.succAbove k)

lemma contractConfig_def {n r : ℕ} (V : Fin (n + 1) → Fin (r + 1) → ℝ) (i : Fin (n + 1)) :
    contractConfig V i = fun k a ↦ contractBasis (V i) a ⬝ᵥ V (i.succAbove k) := by rfl

@[simp, grind =]
lemma contractConfig_apply {n r : ℕ} (V : Fin (n + 1) → Fin (r + 1) → ℝ)
    (i : Fin (n + 1)) (k : Fin n) (a : Fin r) :
    contractConfig V i k a = contractBasis (V i) a ⬝ᵥ V (i.succAbove k) := by rfl

private lemma dotProduct_contractConfig {n r : ℕ} (V : Fin (n + 1) → Fin (r + 1) → ℝ)
    (i : Fin (n + 1)) (u' : Fin r → ℝ) (k : Fin n) :
    u' ⬝ᵥ contractConfig V i k =
      (∑ a : Fin r, u' a • contractBasis (V i) a) ⬝ᵥ V (i.succAbove k) := by
  rw [sum_dotProduct]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_dotProduct, smul_eq_mul, contractConfig_apply]

/-- Contracting a configuration in general position preserves `TauCeti.InGeneralPosition`. -/
theorem inGeneralPosition_contractConfig {n r : ℕ} {V : Fin (n + 1) → Fin (r + 1) → ℝ}
    (hV : TauCeti.InGeneralPosition V) (i : Fin (n + 1)) :
    TauCeti.InGeneralPosition (contractConfig V i) := by
  rw [TauCeti.inGeneralPosition_iff_det_ne_zero]
  intro e he
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_injective e he
  have hVi : V i ≠ 0 :=
    vector_ne_zero_of_inGeneralPosition (Nat.succ_pos r) (Nat.succ_le_succ hrn) hV i
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun b a ↦ contractConfig V i (e b) a
  intro hdet0
  obtain ⟨u', hu'0, hMu'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let u : Fin (r + 1) → ℝ := ∑ a : Fin r, u' a • contractBasis (V i) a
  let f : Fin (r + 1) → Fin (n + 1) := Fin.cons i (i.succAbove ∘ e)
  have hf_inj : Function.Injective f := fun x y ↦ by
    refine Fin.cases ?_ (fun x' ↦ ?_) x <;> refine Fin.cases ?_ (fun y' ↦ ?_) y <;> intro hxy
    · rfl
    · simp only [f, Fin.cons_zero, Fin.cons_succ, Function.comp_apply] at hxy
      exact (Fin.succAbove_ne i (e y') hxy.symm).elim
    · simp only [f, Fin.cons_zero, Fin.cons_succ, Function.comp_apply] at hxy
      exact (Fin.succAbove_ne i (e x') hxy).elim
    · simp only [f, Fin.cons_succ, Function.comp_apply] at hxy
      exact congrArg Fin.succ (he (Fin.succAbove_right_injective hxy))
  have hNdet : (Matrix.of fun j c ↦ V (f j) c).det ≠ 0 :=
    (TauCeti.inGeneralPosition_iff_det_ne_zero.mp hV) f hf_inj
  have hNu : (Matrix.of fun j c ↦ V (f j) c) *ᵥ u = 0 := by
    ext j
    have hcomm : ((Matrix.of fun j c ↦ V (f j) c) *ᵥ u) j = u ⬝ᵥ V (f j) := by
      simp [Matrix.mulVec, dotProduct_comm]
    rw [hcomm, Pi.zero_apply]
    refine Fin.cases ?_ (fun b ↦ ?_) j
    · simp [f, u, sum_dotProduct, smul_dotProduct, contractBasis_dotProduct_self hVi]
    · simp only [f, Fin.cons_succ, Function.comp_apply, u, ← dotProduct_contractConfig]
      have hMb : (M *ᵥ u') b = u' ⬝ᵥ contractConfig V i (e b) := by
        simp [M, Matrix.mulVec, dotProduct, mul_comm]
      exact hMb.symm.trans (congrFun hMu' b)
  exact hu'0 ((sum_smul_contractBasis_eq_zero_iff hVi u').mp
    (Matrix.eq_zero_of_mulVec_eq_zero hNdet hNu))

/-- Dissection patterns of `contractConfig V i` when `V i ≠ 0` correspond bijectively via
`Fin.insertNth i 0` to dissection patterns of `V` vanishing at `i`. -/
theorem dissectionPatterns_contractConfig_of_ne_zero {n r : ℕ}
    {V : Fin (n + 1) → Fin (r + 1) → ℝ} {i : Fin (n + 1)} (hVi : V i ≠ 0)
    (F' : Fin n → SignType) :
    F' ∈ dissectionPatterns (contractConfig V i) ↔
      Fin.insertNth i 0 F' ∈ dissectionPatterns V := by
  rw [mem_dissectionPatterns_iff, mem_dissectionPatterns_iff]
  constructor
  · rintro ⟨u', hu'0, hF'⟩
    let u : Fin (r + 1) → ℝ := ∑ a : Fin r, u' a • contractBasis (V i) a
    refine ⟨u, fun h ↦ hu'0 ((sum_smul_contractBasis_eq_zero_iff hVi u').mp h), fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hne
    · simp [(dotProduct_eq_zero_iff_exists_contractBasis hVi u).mpr ⟨u', rfl⟩]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      simp [u, ← dotProduct_contractConfig, hF' k]
  · rintro ⟨u, hu0, hF⟩
    have horth : u ⬝ᵥ V i = 0 := sign_eq_zero_iff.mp (by simpa using (hF i).symm)
    obtain ⟨u', rfl⟩ := (dotProduct_eq_zero_iff_exists_contractBasis hVi u).mp horth
    refine ⟨u', fun h ↦ hu0 (by simp [h]), fun k ↦ ?_⟩
    simpa [dotProduct_contractConfig] using hF (i.succAbove k)

/-- Dissection patterns of `contractConfig V i` under general position (`r ≤ n`). -/
theorem dissectionPatterns_contractConfig {n r : ℕ}
    {V : Fin (n + 1) → Fin (r + 1) → ℝ} (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V)
    (i : Fin (n + 1)) (F' : Fin n → SignType) :
    F' ∈ dissectionPatterns (contractConfig V i) ↔
      Fin.insertNth i 0 F' ∈ dissectionPatterns V :=
  dissectionPatterns_contractConfig_of_ne_zero
    (vector_ne_zero_of_inGeneralPosition (Nat.succ_pos r) (Nat.succ_le_succ hrn) hV i) F'

/-- Gale duality between contraction and deletion: $(V / v_i)^* = V^* \setminus v_i^*$. -/
theorem isGaleDualConfig_contract_delete {n r m : ℕ} (hm : r + 1 + m = n + 1)
    {V : Fin (n + 1) → Fin (r + 1) → ℝ} {Vstar : Fin (n + 1) → Fin m → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hG : IsGaleDualConfig V Vstar) (i : Fin (n + 1)) :
    IsGaleDualConfig (contractConfig V i) (deleteConfig Vstar i) := by
  have hrn : r ≤ n := by omega
  have hVi : V i ≠ 0 :=
    vector_ne_zero_of_inGeneralPosition (Nat.succ_pos r) (Nat.succ_le_succ hrn) hV i
  have hVstar : TauCeti.InGeneralPosition Vstar := hG.inGeneralPosition_right hm hV
  have hGdef :=
    (OrientedMatroid.isGaleTransform_def _ _).mp ((isGaleDualConfig_def V Vstar).mp hG).2
  rw [isGaleDualConfig_def]
  refine ⟨by omega, ?_⟩
  rw [OrientedMatroid.isGaleTransform_def]
  refine ⟨rank_configMatrix hrn (inGeneralPosition_contractConfig hV i),
    rank_configMatrix (by omega) (inGeneralPosition_deleteConfig hVstar i), ?_⟩
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, configMatrix_apply, contractConfig_apply,
    deleteConfig_apply, Matrix.zero_apply]
  have hfull : ∑ k : Fin n, (contractBasis (V i) a ⬝ᵥ V (i.succAbove k)) * Vstar (i.succAbove k) b =
      ∑ j : Fin (n + 1), (contractBasis (V i) a ⬝ᵥ V j) * Vstar j b := by
    rw [Fin.sum_univ_succAbove _ i, contractBasis_dotProduct_self hVi a, zero_mul, zero_add]
  rw [hfull]
  calc ∑ j : Fin (n + 1), (contractBasis (V i) a ⬝ᵥ V j) * Vstar j b
      = ∑ j : Fin (n + 1), ∑ c : Fin (r + 1), contractBasis (V i) a c * V j c * Vstar j b := by
          simp [dotProduct, Finset.sum_mul]
    _ = ∑ c : Fin (r + 1), contractBasis (V i) a c *
          (configMatrix V * (configMatrix Vstar)ᵀ) c b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc]
    _ = 0 := by rw [hGdef.2.2]; simp

/-- Symmetric Gale duality between deletion and contraction:
$(V \setminus v_i)^* = V^* / v_i^*$. -/
theorem isGaleDualConfig_delete_contract {n r m : ℕ} (hm : r + (m + 1) = n + 1)
    {V : Fin (n + 1) → Fin r → ℝ} {Vstar : Fin (n + 1) → Fin (m + 1) → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hG : IsGaleDualConfig V Vstar) (i : Fin (n + 1)) :
    IsGaleDualConfig (deleteConfig V i) (contractConfig Vstar i) :=
  (isGaleDualConfig_contract_delete (by omega) (hG.inGeneralPosition_right hm hV) hG.symm i).symm

/-- Contracting a configuration with `f_{s,t}(V) = 0` for `t ≤ k` (`k`-coneighborly) preserves
`f_{s,t}(contractConfig V i) = 0` for `t ≤ k`. -/
theorem fCount_contractConfig_eq_zero_of_le {n r k : ℕ}
    {V : Fin (n + 1) → Fin (r + 1) → ℝ} (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V)
    (hconeigh : ∀ s t : ℕ, t ≤ k → fCount V s t = 0) (i : Fin (n + 1)) :
    ∀ s t : ℕ, t ≤ k → fCount (contractConfig V i) s t = 0 := by
  classical
  intro s t ht
  rw [fCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F' hF' ⟨_, hneg'⟩
  have hFM : Fin.insertNth i 0 F' ∈ dissectionPatterns V :=
    (dissectionPatterns_contractConfig hrn hV i F').mp ((mem_dissectionFinset_iff _ _).mp hF')
  have hneg : negCount (Fin.insertNth i 0 F') ≤ k := by
    rw [negCount_insertNth]
    have h0 : ((0 : SignType) = -1) ↔ False := by decide
    simp only [h0, ↓reduceIte, zero_add]; omega
  have hz := hconeigh (zeroCount (Fin.insertNth i 0 F')) (negCount (Fin.insertNth i 0 F')) hneg
  rw [fCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  exact hz ((mem_dissectionFinset_iff V _).mpr hFM) ⟨rfl, rfl⟩

/-- If every `(j + 1)`-element subset is extremal for `V` (`(j + 1)`-neighborliness), then every
`j`-element subset is extremal for `contractConfig V i` (`j`-neighborliness). -/
theorem isExtremalSet_contractConfig_of_card_eq {n r j : ℕ}
    {V : Fin (n + 1) → Fin (r + 1) → ℝ} (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V)
    (hneigh : ∀ W : Finset (Fin (n + 1)), W.card = j + 1 → IsExtremalSet V W)
    (i : Fin (n + 1)) :
    ∀ W' : Finset (Fin n), W'.card = j → IsExtremalSet (contractConfig V i) W' := by
  classical
  intro W' hW'
  let W : Finset (Fin (n + 1)) := insert i (W'.map i.succAboveEmb)
  have hWcard : W.card = j + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]), Finset.card_map, hW']
  have hext : IsExtremalSet V W := hneigh W hWcard
  rw [isExtremalSet_def] at hext ⊢
  rw [dissectionPatterns_contractConfig hrn hV i]
  have heq : Fin.insertNth i 0 (fun k : Fin n ↦ if k ∈ W' then (0 : SignType) else 1) =
      fun m : Fin (n + 1) ↦ if m ∈ W then (0 : SignType) else 1 := by
    ext m
    rcases eq_or_ne m i with rfl | hne
    · simp [W]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      simp [W, Fin.succAbove_ne, Fin.succAbove_right_injective.eq_iff]
  rwa [heq]

end DeletionContraction

/-! ### 2. Sign Refinement, Deletion-Lift Dichotomy, and Total Face Numbers -/

section TotalFacesAndTutte

/-- Local sign refinement under general position (`r ≤ n`): if `F ∈ ℱ(V)` and `SignLe F G`, then
`G ∈ ℱ(V)`. -/
theorem mem_dissectionPatterns_of_signLe {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) {F G : Fin n → SignType}
    (hF : F ∈ dissectionPatterns V) (hFG : SignLe F G) :
    G ∈ dissectionPatterns V := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp
    ((mem_dissectionPatterns_iff_linearCovectors hrn hV F).mp hF).2
  have hGi₀ : G i₀ ≠ 0 := by rw [(signLe_def F G).mp hFG i₀ hi₀]; exact hi₀
  obtain ⟨u₀, _, hFu₀⟩ := (mem_dissectionPatterns_iff V F).mp hF
  let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ F i = 0
  have hZ_lt : Z.card < r := by
    simpa [Z, zeroCount_def] using zeroCount_lt_of_mem_dissectionPatterns hV hF
  obtain ⟨T, hZT, hTcard⟩ :=
    Finset.exists_superset_card_eq (Nat.le_of_lt hZ_lt) (by simpa using hrn)
  let eqv : Fin r ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
  let e : Fin r → Fin n := fun a ↦ (eqv a).1
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b ↦ V (e a) b
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr
    ((TauCeti.inGeneralPosition_iff_det_ne_zero.mp hV) e fun a b h ↦ eqv.injective (Subtype.ext h))
  let sg : Fin n → ℝ := fun i ↦ match G i with | 1 => 1 | -1 => -1 | 0 => 0
  have hsg_sign : ∀ i : Fin n, SignType.sign (sg i) = G i := fun i ↦ by
    cases hGi : G i <;> simp [sg, hGi]
  let w : Fin r → ℝ := M⁻¹ *ᵥ fun a ↦ sg (e a)
  have hw_eq : ∀ i ∈ Z, w ⬝ᵥ V i = sg i := fun i hiZ ↦ by
    let a : Fin r := eqv.symm ⟨i, hZT hiZ⟩
    have hea : e a = i := congrArg Subtype.val (eqv.apply_symm_apply ⟨i, hZT hiZ⟩)
    have hmul : M *ᵥ w = fun b ↦ sg (e b) := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMunit, Matrix.one_mulVec]
    have hcomm : (M *ᵥ w) a = w ⬝ᵥ V (e a) := by simp [M, Matrix.mulVec, dotProduct_comm]
    rw [← hea, ← hcomm, congrFun hmul a]
  let B : ℝ := ∑ i ∈ Zᶜ, |w ⬝ᵥ V i| / |u₀ ⬝ᵥ V i|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)
  let ε : ℝ := 1 / (B + 2)
  have hε_pos : 0 < ε := div_pos one_pos (by linarith)
  let u : Fin r → ℝ := u₀ + ε • w
  have hu_sign : ∀ i : Fin n, G i = SignType.sign (u ⬝ᵥ V i) := fun i ↦ by
    by_cases hiZ : i ∈ Z
    · have hu₀i : u₀ ⬝ᵥ V i = 0 :=
        sign_eq_zero_iff.mp ((hFu₀ i).symm.trans (Finset.mem_filter.mp hiZ).2)
      have hui : u ⬝ᵥ V i = ε * sg i := by
        simp [u, add_dotProduct, smul_dotProduct, hu₀i, hw_eq i hiZ]
      rw [hui, sign_mul, sign_pos hε_pos, one_mul, hsg_sign i]
    · have hFi_ne : F i ≠ 0 := fun h0 ↦ hiZ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
      have hGF : G i = F i := (signLe_def F G).mp hFG i hFi_ne
      have habs_pos : 0 < |u₀ ⬝ᵥ V i| :=
        abs_pos.mpr fun h0 ↦ hFi_ne ((hFu₀ i).trans (by simp [h0]))
      have hterm_le : |w ⬝ᵥ V i| / |u₀ ⬝ᵥ V i| ≤ B :=
        Finset.single_le_sum (f := fun j ↦ |w ⬝ᵥ V j| / |u₀ ⬝ᵥ V j|)
          (fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_compl.mpr hiZ)
      have hbound : ε * |w ⬝ᵥ V i| < |u₀ ⬝ᵥ V i| := by
        have hmul := (div_lt_iff₀ habs_pos).mp (by linarith : |w ⬝ᵥ V i| / |u₀ ⬝ᵥ V i| < B + 2)
        have hε_eq : ε * (B + 2) = 1 := by dsimp only [ε]; field_simp [show B + 2 ≠ 0 by linarith]
        nlinarith
      have hui : u ⬝ᵥ V i = u₀ ⬝ᵥ V i + ε * (w ⬝ᵥ V i) := by
        simp [u, add_dotProduct, smul_dotProduct]
      have habs_ew : |ε * (w ⬝ᵥ V i)| = ε * |w ⬝ᵥ V i| := by rw [abs_mul, abs_of_pos hε_pos]
      rw [hGF, hui]
      cases hFi : F i with
      | zero => exact (hFi_ne hFi).elim
      | pos =>
        have hup : 0 < u₀ ⬝ᵥ V i := sign_eq_one_iff.mp ((hFu₀ i).symm.trans hFi)
        have hlow := neg_abs_le (ε * (w ⬝ᵥ V i))
        rw [abs_of_pos hup] at hbound
        exact (sign_pos (by linarith)).symm
      | neg =>
        have hun : u₀ ⬝ᵥ V i < 0 := sign_eq_neg_one_iff.mp ((hFu₀ i).symm.trans hFi)
        have hhi := le_abs_self (ε * (w ⬝ᵥ V i))
        rw [abs_of_neg hun] at hbound
        exact (sign_neg (by linarith)).symm
  refine (mem_dissectionPatterns_iff V G).mpr ⟨u, fun h0 ↦ ?_, hu_sign⟩
  have h0i := hu_sign i₀
  rw [h0, zero_dotProduct, sign_zero] at h0i
  exact hGi₀ h0i

/-- Deletion-lift dichotomy: for `V : Fin (n + 1) → Fin r → ℝ` in general position with `r ≤ n`
and any `G' ∈ ℱ(deleteConfig V i)`, the lifts `Fin.insertNth i c G' ∈ ℱ(V)` occur for
exclusively `c = 1`, exclusively `c = -1`, or all three `c ∈ {1, -1, 0}`. -/
lemma lifts_dichotomy {n r : ℕ} {V : Fin (n + 1) → Fin r → ℝ}
    (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) (i : Fin (n + 1))
    {G' : Fin n → SignType} (hG' : G' ∈ dissectionPatterns (deleteConfig V i)) :
    let P : SignType → Prop := fun c ↦
      Fin.insertNth (α := fun _ ↦ SignType) i c G' ∈ dissectionPatterns V
    (P 1 ∧ ¬ P (-1) ∧ ¬ P 0) ∨ (¬ P 1 ∧ P (-1) ∧ ¬ P 0) ∨ (P 1 ∧ P (-1) ∧ P 0) := by
  dsimp only
  have hG'ne : G' ≠ 0 :=
    ((mem_dissectionPatterns_iff_linearCovectors hrn (inGeneralPosition_deleteConfig hV i) G').mp
      hG').2
  obtain ⟨u₀, hu₀, hGu₀⟩ := (mem_dissectionPatterns_iff _ G').mp hG'
  have hex : ∃ c : SignType,
      Fin.insertNth (α := fun _ ↦ SignType) i c G' ∈ dissectionPatterns V := by
    refine ⟨SignType.sign (u₀ ⬝ᵥ V i), (mem_dissectionPatterns_iff V _).mpr ⟨u₀, hu₀, fun j ↦ ?_⟩⟩
    rcases eq_or_ne j i with rfl | hne
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne; simpa using hGu₀ k
  have h0_imp : Fin.insertNth (α := fun _ ↦ SignType) i 0 G' ∈ dissectionPatterns V →
      Fin.insertNth (α := fun _ ↦ SignType) i 1 G' ∈ dissectionPatterns V ∧
        Fin.insertNth (α := fun _ ↦ SignType) i (-1) G' ∈ dissectionPatterns V := fun h0 ↦ by
    have hle : ∀ c : SignType, SignLe (Fin.insertNth (α := fun _ ↦ SignType) i 0 G')
        (Fin.insertNth (α := fun _ ↦ SignType) i c G') := fun c ↦
      (signLe_def _ _).mpr fun j hj ↦ by
        rcases eq_or_ne j i with rfl | hne
        · simp at hj
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne; simp
    exact ⟨mem_dissectionPatterns_of_signLe (Nat.le_succ_of_le hrn) hV h0 (hle 1),
      mem_dissectionPatterns_of_signLe (Nat.le_succ_of_le hrn) hV h0 (hle (-1))⟩
  have hpm_imp_0 : Fin.insertNth (α := fun _ ↦ SignType) i 1 G' ∈ dissectionPatterns V →
      Fin.insertNth (α := fun _ ↦ SignType) i (-1) G' ∈ dissectionPatterns V →
      Fin.insertNth (α := fun _ ↦ SignType) i 0 G' ∈ dissectionPatterns V := fun hp hm ↦ by
    obtain ⟨u₁, _, hu₁⟩ := (mem_dissectionPatterns_iff V _).mp hp
    obtain ⟨u₂, _, hu₂⟩ := (mem_dissectionPatterns_iff V _).mp hm
    have ha_pos : 0 < u₁ ⬝ᵥ V i := sign_eq_one_iff.mp (by simpa using (hu₁ i).symm)
    have hb_pos : 0 < -(u₂ ⬝ᵥ V i) :=
      neg_pos.mpr (sign_eq_neg_one_iff.mp (by simpa using (hu₂ i).symm))
    let u : Fin r → ℝ := (-(u₂ ⬝ᵥ V i)) • u₁ + (u₁ ⬝ᵥ V i) • u₂
    have hu_succ : ∀ k : Fin n, SignType.sign (u ⬝ᵥ V (i.succAbove k)) = G' k := fun k ↦ by
      have hk₁ : G' k = SignType.sign (u₁ ⬝ᵥ V (i.succAbove k)) := by
        simpa using hu₁ (i.succAbove k)
      have hk₂ : G' k = SignType.sign (u₂ ⬝ᵥ V (i.succAbove k)) := by
        simpa using hu₂ (i.succAbove k)
      have hdot : u ⬝ᵥ V (i.succAbove k) = (-(u₂ ⬝ᵥ V i)) * (u₁ ⬝ᵥ V (i.succAbove k)) +
          (u₁ ⬝ᵥ V i) * (u₂ ⬝ᵥ V (i.succAbove k)) := by
        simp [u, add_dotProduct, smul_dotProduct]
      rw [hdot]
      cases hGk : G' k with
      | zero => simp [sign_eq_zero_iff.mp (hk₁.symm.trans hGk),
          sign_eq_zero_iff.mp (hk₂.symm.trans hGk)]
      | pos => exact sign_pos (add_pos (mul_pos hb_pos (sign_eq_one_iff.mp (hk₁.symm.trans hGk)))
          (mul_pos ha_pos (sign_eq_one_iff.mp (hk₂.symm.trans hGk))))
      | neg => exact sign_neg (add_neg
          (mul_neg_of_pos_of_neg hb_pos (sign_eq_neg_one_iff.mp (hk₁.symm.trans hGk)))
          (mul_neg_of_pos_of_neg ha_pos (sign_eq_neg_one_iff.mp (hk₂.symm.trans hGk))))
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hG'ne
      have hk0 := hu_succ k₀
      rw [h0, zero_dotProduct, sign_zero] at hk0; exact hk₀ hk0.symm
    refine (mem_dissectionPatterns_iff V _).mpr ⟨u, hu_ne, fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hne
    · have hi0 : u ⬝ᵥ V j = 0 := by simp [u, add_dotProduct, smul_dotProduct]; ring
      simp [hi0]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne; simpa using (hu_succ k).symm
  by_cases h0 : Fin.insertNth (α := fun _ ↦ SignType) i 0 G' ∈ dissectionPatterns V
  · exact Or.inr (Or.inr ⟨(h0_imp h0).1, (h0_imp h0).2, h0⟩)
  · obtain ⟨c, hc⟩ := hex
    cases c with
    | zero => exact (h0 hc).elim
    | pos => exact Or.inl ⟨hc, fun hm ↦ h0 (hpm_imp_0 hc hm), h0⟩
    | neg => exact Or.inr (Or.inl ⟨fun hp ↦ h0 (hpm_imp_0 hp hc), hc, h0⟩)

/-- Total number of codimension-`s` faces $\sum_{t=0}^n f_{s,t}(V)$ across all levels of the
polar-dual arrangement of `V`. -/
noncomputable def totalFaces {n r : ℕ} (V : Fin n → Fin r → ℝ) (s : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (n + 1), fCount V s t

lemma totalFaces_def {n r : ℕ} (V : Fin n → Fin r → ℝ) (s : ℕ) :
    totalFaces V s = ∑ t ∈ Finset.range (n + 1), fCount V s t := by rfl

/-- `totalFaces V s` equals the number of dissection patterns `F ∈ ℱ(V)` with `zeroCount F = s`. -/
theorem totalFaces_eq_card {n r : ℕ} (V : Fin n → Fin r → ℝ) (s : ℕ) :
    totalFaces V s = ((dissectionFinset V).filter fun F ↦ zeroCount F = s).card := by
  classical
  rw [totalFaces_def]
  have hpart : ((dissectionFinset V).filter fun F ↦ zeroCount F = s) =
      (Finset.range (n + 1)).biUnion fun t ↦
        (dissectionFinset V).filter fun F ↦ zeroCount F = s ∧ negCount F = t := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨hF, hs⟩ ↦ ⟨negCount F, Nat.lt_succ_of_le (negCount_le F), hF, hs, rfl⟩,
      fun ⟨_, _, hF, hs, _⟩ ↦ ⟨hF, hs⟩⟩
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun t _ ↦ fCount_def V s t
  · intro t₁ _ t₂ _ hne
    exact Finset.disjoint_filter.mpr fun F _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)

lemma totalFaces_eq_zero_of_le {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) {s : ℕ} (hrs : r ≤ s) : totalFaces V s = 0 := by
  rw [totalFaces_def]
  exact Finset.sum_eq_zero fun t _ ↦ fCount_eq_zero_of_not_bounds hV fun h ↦ not_lt_of_ge hrs h.1

private lemma card_dissection_nonzero_at {n r : ℕ}
    {V : Fin (n + 1) → Fin (r + 1) → ℝ} (hrn : r + 1 ≤ n) (hV : TauCeti.InGeneralPosition V)
    (i : Fin (n + 1)) (s : ℕ) :
    ((dissectionFinset V).filter fun G ↦ zeroCount G = s ∧ G i ≠ 0).card =
      totalFaces (deleteConfig V i) s + totalFaces (contractConfig V i) s := by
  classical
  let B : Finset (Fin n → SignType) :=
    (dissectionFinset (deleteConfig V i)).filter fun G' ↦ zeroCount G' = s
  let Fib : (Fin n → SignType) → Finset (Fin (n + 1) → SignType) := fun G' ↦
    (({1, -1} : Finset SignType).filter fun c ↦
      Fin.insertNth (α := fun _ ↦ SignType) i c G' ∈ dissectionPatterns V).image
      (fun c ↦ Fin.insertNth (α := fun _ ↦ SignType) i c G')
  have hpart : ((dissectionFinset V).filter fun G ↦ zeroCount G = s ∧ G i ≠ 0) =
      B.biUnion Fib := by
    ext G
    simp only [Finset.mem_filter, mem_dissectionFinset_iff, Finset.mem_biUnion, B, Fib,
      Finset.mem_image]
    constructor
    · rintro ⟨hGM, hs, hGi⟩
      have hGins : Fin.insertNth (α := fun _ ↦ SignType) i (G i) (G ∘ i.succAbove) = G :=
        insertNth_self_comp_succAbove i G
      have hz' : zeroCount (G ∘ i.succAbove) = s := by
        have hz := zeroCount_insertNth i (G i) (G ∘ i.succAbove)
        rw [hGins, hs] at hz; simpa [hGi] using hz.symm
      have hc_mem : G i ∈ ({1, -1} : Finset SignType) := by
        cases h : G i with | zero => exact (hGi h).elim | pos => simp | neg => simp
      exact ⟨G ∘ i.succAbove, ⟨comp_succAbove_mem_dissectionPatterns i hGM, hz'⟩, G i,
        ⟨hc_mem, hGins.symm ▸ hGM⟩, hGins⟩
    · rintro ⟨G', ⟨_, hz'⟩, c, ⟨hc1, hcM⟩, rfl⟩
      have hc0 : c ≠ 0 := by
        rcases Finset.mem_insert.mp hc1 with rfl | hcm
        · decide
        · rw [Finset.mem_singleton.mp hcm]; decide
      refine ⟨hcM, ?_, by simpa using hc0⟩
      rw [zeroCount_insertNth, hz']; simp [hc0]
  have hdisj : (B : Set (Fin n → SignType)).PairwiseDisjoint Fib := fun G₁ _ G₂ _ hne ↦ by
    refine Finset.disjoint_left.mpr fun G h₁ h₂ ↦ hne ?_
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨c₂, _, hEq⟩ := Finset.mem_image.mp h₂
    ext k; simpa using (congrFun hEq (i.succAbove k)).symm
  rw [hpart, Finset.card_biUnion hdisj]
  have hfib_card : ∀ G' ∈ B, (Fib G').card =
      1 + if G' ∈ dissectionFinset (contractConfig V i) then 1 else 0 := fun G' hG'B ↦ by
    have hG'M := (mem_dissectionFinset_iff _ _).mp (Finset.mem_filter.mp hG'B).1
    have hinj : Function.Injective (fun c : SignType ↦
        Fin.insertNth (α := fun _ ↦ SignType) i c G') := fun _ _ h ↦ by simpa using congrFun h i
    dsimp only [Fib]
    rw [Finset.card_image_of_injective _ hinj]
    simp only [mem_dissectionFinset_iff, dissectionPatterns_contractConfig (by omega) hV i G']
    rw [Finset.filter_insert, Finset.filter_singleton]
    have hdich := lifts_dichotomy hrn hV i hG'M
    dsimp only at hdich
    rcases hdich with ⟨hp, hnm, hn0⟩ | ⟨hnp, hm, hn0⟩ | ⟨hp, hm, h0⟩
    · simp only [hp, hnm, hn0, ↓reduceIte]; rfl
    · simp only [hnp, hm, hn0, ↓reduceIte]; rfl
    · simp only [hp, hm, h0, ↓reduceIte]; decide
  rw [Finset.sum_congr rfl hfib_card, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one, ← Finset.card_filter]
  have hCeq : (B.filter fun G' ↦ G' ∈ dissectionFinset (contractConfig V i)) =
      (dissectionFinset (contractConfig V i)).filter fun G' ↦ zeroCount G' = s := by
    ext G'
    simp only [Finset.mem_filter, B, mem_dissectionFinset_iff]
    refine ⟨fun ⟨⟨_, hs⟩, hC⟩ ↦ ⟨hC, hs⟩, fun ⟨hC, hs⟩ ↦ ⟨⟨?_, hs⟩, hC⟩⟩
    have hcomp := comp_succAbove_mem_dissectionPatterns i
      ((dissectionPatterns_contractConfig (by omega) hV i G').mp hC)
    have hid : (Fin.insertNth (α := fun _ ↦ SignType) i 0 G' ∘ i.succAbove) = G' := by ext k; simp
    rwa [hid] at hcomp
  rw [← totalFaces_eq_card (deleteConfig V i) s, hCeq, ← totalFaces_eq_card (contractConfig V i) s]

/-- Deletion-contraction recurrence for full-dimensional regions (`s = 0`). -/
theorem totalFaces_delete_contract_zero {n r : ℕ}
    {V : Fin (n + 1) → Fin (r + 1) → ℝ} (hrn : r + 1 ≤ n) (hV : TauCeti.InGeneralPosition V)
    (i : Fin (n + 1)) :
    totalFaces V 0 = totalFaces (deleteConfig V i) 0 + totalFaces (contractConfig V i) 0 := by
  classical
  rw [totalFaces_eq_card, ← card_dissection_nonzero_at hrn hV i 0]
  congr 1; ext G; simp only [Finset.mem_filter]
  refine ⟨fun ⟨hG, hz⟩ ↦ ⟨hG, hz, fun hGi0 ↦ ?_⟩, fun ⟨hG, hz, _⟩ ↦ ⟨hG, hz⟩⟩
  rw [zeroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  exact hz (Finset.mem_univ i) hGi0

/-- Deletion-contraction recurrence for codimension-`(s + 1)` faces. -/
theorem totalFaces_delete_contract_succ {n r : ℕ}
    {V : Fin (n + 1) → Fin (r + 1) → ℝ} (hrn : r + 1 ≤ n) (hV : TauCeti.InGeneralPosition V)
    (i : Fin (n + 1)) (s : ℕ) :
    totalFaces V (s + 1) = totalFaces (deleteConfig V i) (s + 1) +
      totalFaces (contractConfig V i) (s + 1) + totalFaces (contractConfig V i) s := by
  classical
  let S : Finset (Fin (n + 1) → SignType) :=
    (dissectionFinset V).filter fun G ↦ zeroCount G = s + 1
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun G ↦ G i = 0)
  have hzero_part : (S.filter fun G ↦ G i = 0).card = totalFaces (contractConfig V i) s := by
    rw [totalFaces_eq_card]; symm
    refine Finset.card_bij (fun F' _ ↦ Fin.insertNth (α := fun _ ↦ SignType) i 0 F')
      (fun F' hF' ↦ ?_) (fun F₁ _ F₂ _ h ↦ ?_) (fun G hG ↦ ?_)
    · obtain ⟨hF'M, hs⟩ := Finset.mem_filter.mp hF'
      have hGM := (dissectionPatterns_contractConfig (by omega) hV i F').mp
        ((mem_dissectionFinset_iff _ _).mp hF'M)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(mem_dissectionFinset_iff V _).mpr hGM, ?_⟩, by simp⟩
      rw [zeroCount_insertNth, hs]; simp; omega
    · ext k; simpa using congrFun h (i.succAbove k)
    · obtain ⟨hGS, hGi0⟩ := Finset.mem_filter.mp hG
      obtain ⟨hGM, hs⟩ := Finset.mem_filter.mp hGS
      have hGins : Fin.insertNth (α := fun _ ↦ SignType) i 0 (G ∘ i.succAbove) = G := by
        rw [← hGi0]; exact insertNth_self_comp_succAbove i G
      have hF'M := (dissectionPatterns_contractConfig (by omega) hV i _).mpr
        (hGins.symm ▸ (mem_dissectionFinset_iff V G).mp hGM)
      have hz' : zeroCount (G ∘ i.succAbove) = s := by
        have hz := zeroCount_insertNth i 0 (G ∘ i.succAbove)
        rw [hGins, hs] at hz; simp at hz; omega
      exact ⟨G ∘ i.succAbove, Finset.mem_filter.mpr
        ⟨(mem_dissectionFinset_iff _ _).mpr hF'M, hz'⟩, hGins⟩
  have hnz_eq : (S.filter fun G ↦ ¬ G i = 0) =
      (dissectionFinset V).filter fun G ↦ zeroCount G = s + 1 ∧ G i ≠ 0 := by
    ext G; simp [S, and_assoc]
  rw [totalFaces_eq_card V (s + 1)]
  change S.card = _
  rw [← hsplit, hzero_part, hnz_eq, card_dissection_nonzero_at hrn hV i (s + 1)]; omega

private lemma dissectionFinset_rank_one {n : ℕ} (hn : 1 ≤ n) {V : Fin n → Fin 1 → ℝ}
    (hV : TauCeti.InGeneralPosition V) :
    ∃ Fpos : Fin n → SignType,
      dissectionFinset V = {Fpos, -Fpos} ∧ Fpos ≠ -Fpos ∧ zeroCount Fpos = 0 := by
  classical
  let Fpos : Fin n → SignType := fun j ↦ SignType.sign (V j 0)
  have hVj_ne : ∀ j : Fin n, V j 0 ≠ 0 := fun j h0 ↦
    vector_ne_zero_of_inGeneralPosition (le_refl 1) hn hV j (by ext a; fin_cases a; exact h0)
  have hFpos_nz : ∀ j : Fin n, Fpos j ≠ 0 := fun j ↦ sign_ne_zero.mpr (hVj_ne j)
  have hne : Fpos ≠ -Fpos := fun heq ↦ by
    let j₀ : Fin n := ⟨0, hn⟩
    have hj₀ : Fpos j₀ = -(Fpos j₀) := congrFun heq j₀
    have hnz := hFpos_nz j₀
    cases h : Fpos j₀ <;> rw [h] at hj₀ hnz <;> revert hj₀ hnz <;> decide
  have hz : zeroCount Fpos = 0 := by
    rw [zeroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ ↦ hFpos_nz j
  refine ⟨Fpos, ?_, hne, hz⟩
  ext F
  simp only [mem_dissectionFinset_iff, mem_dissectionPatterns_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨u, hu, hFu⟩
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by ext a; fin_cases a; exact h0)
    rcases lt_or_gt_of_ne hu0 with hun | hup
    · right; ext j
      have hdot : u ⬝ᵥ V j = u 0 * V j 0 := by simp [dotProduct]
      rw [hFu j, hdot, sign_mul, sign_neg hun, neg_one_mul, Pi.neg_apply]
    · left; ext j
      have hdot : u ⬝ᵥ V j = u 0 * V j 0 := by simp [dotProduct]
      rw [hFu j, hdot, sign_mul, sign_pos hup, one_mul]
  · rintro (rfl | rfl)
    · exact ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), fun j ↦ by simp [Fpos, dotProduct]⟩
    · refine ⟨fun _ ↦ -1, fun h ↦ by have := congrFun h 0; norm_num at this, fun j ↦ ?_⟩
      have hdot : (fun _ : Fin 1 ↦ (-1 : ℝ)) ⬝ᵥ V j = -(V j 0) := by simp [dotProduct]
      rw [Pi.neg_apply, hdot]
      rcases lt_or_gt_of_ne (hVj_ne j) with hvn | hvp
      · simp [Fpos, sign_neg hvn, sign_pos (neg_pos.mpr hvn)]
      · simp [Fpos, sign_pos hvp, sign_neg (neg_lt_zero.mpr hvp)]

lemma sum_univ_X_pow_zeroCount : ∀ m : ℕ,
    ∑ F : Fin m → SignType, (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ zeroCount F =
      (MvPolynomial.X 0 + 2) ^ m
  | 0 => by
    have h0 : ∀ F : Fin 0 → SignType, zeroCount F = 0 := fun F ↦ by simp [zeroCount_def]
    simp [h0]
  | m + 1 => by
    have heqv := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ SignType))
      (fun p ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^
        zeroCount (Fin.consEquiv (fun _ : Fin (m + 1) ↦ SignType) p))
      (fun F ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ zeroCount F) (fun _ ↦ rfl)
    rw [← heqv, Fintype.sum_prod_type]
    have hstep : ∀ (c : SignType) (F' : Fin m → SignType),
        zeroCount (Fin.consEquiv (fun _ : Fin (m + 1) ↦ SignType) (c, F')) =
          (if c = 0 then 1 else 0) + zeroCount F' := fun c F' ↦ by
      simpa using zeroCount_insertNth 0 c F'
    have h3 : ∑ c : SignType,
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (if c = 0 then 1 else 0) =
        MvPolynomial.X 0 + 2 := by
      have huniv : (Finset.univ : Finset SignType) = {0, 1, -1} := by decide
      rw [huniv]
      simp only [Finset.sum_insert (by decide : (0 : SignType) ∉ ({1, -1} : Finset SignType)),
        Finset.sum_insert (by decide : (1 : SignType) ∉ ({-1} : Finset SignType)),
        Finset.sum_singleton]
      have h10 : ((1 : SignType) = 0) ↔ False := by decide
      have hm0 : ((-1 : SignType) = 0) ↔ False := by decide
      simp only [↓reduceIte, h10, hm0, pow_one, pow_zero]; ring
    calc ∑ x : SignType, ∑ F' : Fin m → SignType,
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^
            zeroCount (Fin.consEquiv (fun _ : Fin (m + 1) ↦ SignType) (x, F'))
        = ∑ x : SignType, (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (if x = 0 then 1 else 0) *
            ∑ F' : Fin m → SignType,
              (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ zeroCount F' := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun F' _ ↦ by rw [hstep c F', pow_add]
      _ = (MvPolynomial.X 0 + 2) * (MvPolynomial.X 0 + 2) ^ m := by
          rw [← Finset.sum_mul, h3, sum_univ_X_pow_zeroCount m]
      _ = (MvPolynomial.X 0 + 2) ^ (m + 1) := by ring

private lemma finsupp_single_zero_eq_iff {a b : ℕ} :
    Finsupp.single (0 : Fin 2) a = Finsupp.single (0 : Fin 2) b ↔ a = b :=
  ⟨fun h ↦ by simpa using Finsupp.ext_iff.mp h 0, fun h ↦ h ▸ rfl⟩

private lemma card_univ_zeroCount_eq (r s : ℕ) :
    (Finset.univ.filter fun F : Fin r → SignType ↦ zeroCount F = s).card =
      Nat.choose r s * 2 ^ (r - s) := by
  classical
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 s
  have hpoly := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff m)
    (sum_univ_X_pow_zeroCount r)
  have hlhs :
      (∑ F : Fin r → SignType, (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ zeroCount F).coeff m =
      ((Finset.univ.filter fun F : Fin r → SignType ↦ zeroCount F = s).card : ℤ) := by
    rw [MvPolynomial.coeff_sum]
    have h1 : ∀ F : Fin r → SignType,
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ zeroCount F).coeff m =
        if zeroCount F = s then 1 else 0 := fun F ↦ by
      rw [MvPolynomial.coeff_X_pow]; simp only [m, finsupp_single_zero_eq_iff]
    simp [h1]
  have hrhs : ((MvPolynomial.X 0 + 2 : MvPolynomial (Fin 2) ℤ) ^ r).coeff m =
      ((Nat.choose r s * 2 ^ (r - s) : ℕ) : ℤ) := by
    rw [add_pow, MvPolynomial.coeff_sum]
    have hterm : ∀ k : ℕ,
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ k * 2 ^ (r - k) *
          (r.choose k : MvPolynomial (Fin 2) ℤ)).coeff m =
        if k = s then ((Nat.choose r s * 2 ^ (r - s) : ℕ) : ℤ) else 0 := fun k ↦ by
      have hc : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ k * 2 ^ (r - k) *
          (r.choose k : MvPolynomial (Fin 2) ℤ) =
          MvPolynomial.C ((Nat.choose r k * 2 ^ (r - k) : ℕ) : ℤ) * MvPolynomial.X 0 ^ k := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow, map_ofNat,
          MvPolynomial.C_eq_natCast]; ring
      rw [hc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
      simp only [m, finsupp_single_zero_eq_iff]
      split_ifs with h1 <;> [subst h1; skip] <;> simp
    simp only [hterm]
    by_cases hle : s ≤ r
    · simp [Finset.mem_range, Nat.lt_succ_of_le hle]
    · have hnot : s ∉ Finset.range (r + 1) := by simp; omega
      rw [Finset.sum_ite_eq', ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
        Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero]
  change _ = _ at hpoly
  rw [hlhs, hrhs] at hpoly
  exact Nat.cast_injective hpoly

private lemma fPoly_eval_one_right_eq_sum_totalFaces {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) :
    MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, (1 : MvPolynomial (Fin 2) ℤ)] (fPoly V) =
      ∑ s ∈ Finset.range r, MvPolynomial.C (totalFaces V s : ℤ) * MvPolynomial.X 0 ^ s := by
  rw [← MvPolynomial.coe_eval₂Hom, fPoly_eq_sum hV, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_sum, totalFaces_def, Nat.cast_sum, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ ↦ by simp

/-- Univariate specialization $f_V(x, 1)$ of the $f$-polynomial: for $1 \le r \le n$ and $V$ in
general position,
$f_V(x, 1) = \sum_{i=0}^{r-1} \binom{n}{i}(1 + (-1)^{r - 1 - i})(1 + x)^i$. -/
theorem fPoly_eval_one_right {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, (1 : MvPolynomial (Fin 2) ℤ)] (fPoly V) =
      ∑ i ∈ Finset.range r,
        MvPolynomial.C ((Nat.choose n i : ℤ) * (1 + (-1 : ℤ) ^ (r - 1 - i))) *
          (1 + MvPolynomial.X 0) ^ i := by
  induction n generalizing r with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hr with rfl | hr_gt
    · obtain ⟨Fpos, hfin, hne, hz⟩ := dissectionFinset_rank_one (Nat.succ_pos m) hV
      rw [← MvPolynomial.coe_eval₂Hom, fPoly_def, hfin, map_sum,
        Finset.sum_pair hne, Finset.sum_range_one]
      simp [hz]; norm_num
    · rcases eq_or_lt_of_le hrn with hreq | hr_lt
      · subst hreq; classical
        have hfin : dissectionFinset V = Finset.univ.erase 0 := by
          ext F; simp [mem_dissectionPatterns_of_card_eq hV F]
        have hz0 : zeroCount (0 : Fin (m + 1) → SignType) = m + 1 := by simp [zeroCount_def]
        have hlhs : MvPolynomial.eval₂ MvPolynomial.C
            ![MvPolynomial.X 0, (1 : MvPolynomial (Fin 2) ℤ)] (fPoly V) =
            ((1 + MvPolynomial.X 0) + 1) ^ (m + 1) -
              ((1 + MvPolynomial.X 0) + (-1)) ^ (m + 1) := by
          rw [← MvPolynomial.coe_eval₂Hom, fPoly_def, hfin, map_sum]
          have hterm : ∑ F ∈ (Finset.univ : Finset (Fin (m + 1) → SignType)).erase 0,
              (MvPolynomial.eval₂Hom MvPolynomial.C
                ![MvPolynomial.X 0, (1 : MvPolynomial (Fin 2) ℤ)])
                (MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F) =
              ∑ F ∈ (Finset.univ : Finset (Fin (m + 1) → SignType)).erase 0,
                (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ zeroCount F :=
            Finset.sum_congr rfl fun F _ ↦ by simp
          rw [hterm]
          have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1) → SignType))
            (fun F ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ zeroCount F)
            (Finset.mem_univ 0)
          rw [hz0, sum_univ_X_pow_zeroCount (m + 1)] at hadd
          rw [eq_sub_of_add_eq' hadd]; ring
        rw [hlhs, add_pow (1 + MvPolynomial.X 0) 1 (m + 1),
          add_pow (1 + MvPolynomial.X 0) (-1) (m + 1), ← Finset.sum_sub_distrib,
          Finset.sum_range_succ]
        have htop : (1 + MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (m + 1) *
            1 ^ (m + 1 - (m + 1)) * ((m + 1).choose (m + 1) : MvPolynomial (Fin 2) ℤ) -
            (1 + MvPolynomial.X 0) ^ (m + 1) * (-1) ^ (m + 1 - (m + 1)) *
              ((m + 1).choose (m + 1) : MvPolynomial (Fin 2) ℤ) = 0 := by simp
        rw [htop, add_zero]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < m + 1 := Finset.mem_range.mp hi
        have hexp : m + 1 - i = (m - i) + 1 := by omega
        have hsign : (1 : MvPolynomial (Fin 2) ℤ) - (-1) ^ (m + 1 - i) =
            MvPolynomial.C (1 + (-1 : ℤ) ^ (m - i)) := by
          rw [hexp, pow_succ, map_add, map_one, map_pow, map_neg, map_one]; ring
        have hcast : ((Nat.choose (m + 1) i : MvPolynomial (Fin 2) ℤ)) =
            MvPolynomial.C (Nat.choose (m + 1) i : ℤ) := by simp
        have hm1 : m + 1 - 1 - i = m - i := by omega
        rw [one_pow, mul_one, hcast, hm1]
        have hfac : (1 + MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ i *
              MvPolynomial.C (Nat.choose (m + 1) i : ℤ) -
            (1 + MvPolynomial.X 0) ^ i * (-1) ^ (m + 1 - i) *
              MvPolynomial.C (Nat.choose (m + 1) i : ℤ) =
            MvPolynomial.C (Nat.choose (m + 1) i : ℤ) *
              ((1 : MvPolynomial (Fin 2) ℤ) - (-1) ^ (m + 1 - i)) *
              (1 + MvPolynomial.X 0) ^ i := by ring
        rw [hfac, hsign, ← map_mul]
      · rcases r with _ | r'
        · omega
        have hr'_pos : 1 ≤ r' := by omega
        have hr'm : r' + 1 ≤ m := by omega
        have hdel_gp := inGeneralPosition_deleteConfig hV 0
        have hcon_gp := inGeneralPosition_contractConfig hV 0
        have hrec_poly :
            MvPolynomial.eval₂ MvPolynomial.C
              ![MvPolynomial.X 0, (1 : MvPolynomial (Fin 2) ℤ)] (fPoly V) =
            MvPolynomial.eval₂ MvPolynomial.C
              ![MvPolynomial.X 0, (1 : MvPolynomial (Fin 2) ℤ)] (fPoly (deleteConfig V 0)) +
            (1 + MvPolynomial.X 0) * MvPolynomial.eval₂ MvPolynomial.C
              ![MvPolynomial.X 0, (1 : MvPolynomial (Fin 2) ℤ)] (fPoly (contractConfig V 0)) := by
          rw [fPoly_eval_one_right_eq_sum_totalFaces hV,
            fPoly_eval_one_right_eq_sum_totalFaces hdel_gp,
            fPoly_eval_one_right_eq_sum_totalFaces hcon_gp,
            Finset.sum_range_succ' _ r', totalFaces_delete_contract_zero hr'm hV 0]
          have hsum_succ : ∑ s ∈ Finset.range r',
              MvPolynomial.C (totalFaces V (s + 1) : ℤ) *
                (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (s + 1) =
              (∑ s ∈ Finset.range r',
                MvPolynomial.C (totalFaces (deleteConfig V 0) (s + 1) : ℤ) *
                  MvPolynomial.X 0 ^ (s + 1)) +
              (∑ s ∈ Finset.range r',
                MvPolynomial.C (totalFaces (contractConfig V 0) (s + 1) : ℤ) *
                  MvPolynomial.X 0 ^ (s + 1)) +
              (∑ s ∈ Finset.range r',
                MvPolynomial.C (totalFaces (contractConfig V 0) s : ℤ) *
                  MvPolynomial.X 0 ^ (s + 1)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [totalFaces_delete_contract_succ hr'm hV 0 s]; push_cast; simp only [map_add]; ring
          rw [hsum_succ]
          have htop_con := totalFaces_eq_zero_of_le hcon_gp (le_refl r')
          have hshift_con : ∑ s ∈ Finset.range r',
              MvPolynomial.C (totalFaces (contractConfig V 0) (s + 1) : ℤ) *
                (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (s + 1) +
              MvPolynomial.C (totalFaces (contractConfig V 0) 0 : ℤ) * MvPolynomial.X 0 ^ 0 =
              ∑ s ∈ Finset.range r',
                MvPolynomial.C (totalFaces (contractConfig V 0) s : ℤ) *
                  MvPolynomial.X 0 ^ s := by
            have h1 := Finset.sum_range_succ'
              (fun s ↦ MvPolynomial.C (totalFaces (contractConfig V 0) s : ℤ) *
                (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ s) r'
            have h2 := Finset.sum_range_succ
              (fun s ↦ MvPolynomial.C (totalFaces (contractConfig V 0) s : ℤ) *
                (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ s) r'
            rw [htop_con] at h2
            simp only [CharP.cast_eq_zero, map_zero, zero_mul, add_zero] at h2
            exact h1.symm.trans h2
          have hmul_x : ∑ s ∈ Finset.range r',
              MvPolynomial.C (totalFaces (contractConfig V 0) s : ℤ) *
                (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (s + 1) =
              MvPolynomial.X 0 * ∑ s ∈ Finset.range r',
                MvPolynomial.C (totalFaces (contractConfig V 0) s : ℤ) *
                  MvPolynomial.X 0 ^ s := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
          rw [Finset.sum_range_succ' _ r']; push_cast
          rw [map_add, add_mul, hmul_x, ← hshift_con]; ring
        rw [hrec_poly, ih (Nat.succ_pos r') hr'm hdel_gp, ih hr'_pos (by omega) hcon_gp,
          Finset.mul_sum]
        have hmul_term : ∀ i : ℕ,
            (1 + MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) *
              (MvPolynomial.C ((Nat.choose m i : ℤ) * (1 + (-1 : ℤ) ^ (r' - 1 - i))) *
                (1 + MvPolynomial.X 0) ^ i) =
            MvPolynomial.C ((Nat.choose m i : ℤ) * (1 + (-1 : ℤ) ^ (r' - (i + 1)))) *
              (1 + MvPolynomial.X 0) ^ (i + 1) := fun i ↦ by
          have hsub : r' - 1 - i = r' - (i + 1) := by omega
          rw [hsub]; ring
        simp only [hmul_term]
        rw [Finset.sum_range_succ' _ r', Finset.sum_range_succ' _ r']
        have hrearr : ∀ a b c : MvPolynomial (Fin 2) ℤ, (a + b) + c = (a + c) + b :=
          fun a b c ↦ by ring
        rw [hrearr, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub1 : r'.succ - 1 - (i + 1) = r' - (i + 1) := by omega
          rw [hsub1, Nat.choose_succ_succ m i]; push_cast; rw [add_mul, map_add, add_mul]; ring
        · simp

/-- Integer specialization `f_V(x, 1)` for any `x : ℤ` (`1 ≤ r ≤ n`). -/
theorem fPoly_eval_int_one {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) (x : ℤ) :
    MvPolynomial.eval ![x, 1] (fPoly V) =
      ∑ i ∈ Finset.range r, (Nat.choose n i : ℤ) * (1 + (-1 : ℤ) ^ (r - 1 - i)) * (1 + x) ^ i := by
  have h := congrArg (MvPolynomial.eval ![x, 1]) (fPoly_eval_one_right hr hrn hV)
  have hlhs : MvPolynomial.eval ![x, 1]
      (MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, (1 : MvPolynomial (Fin 2) ℤ)]
        (fPoly V)) = MvPolynomial.eval ![x, 1] (fPoly V) := by
    rw [fPoly_def, ← MvPolynomial.coe_eval₂Hom, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun F _ ↦ by simp
  rw [hlhs, map_sum] at h
  rw [h]; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Euler evaluation $f_V(-1, 1) = 1 + (-1)^{r - 1}$ (`1 ≤ r ≤ n`). -/
theorem fPoly_eval_neg_one_one {n r : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hV : TauCeti.InGeneralPosition V) :
    MvPolynomial.eval ![-1, 1] (fPoly V) = 1 + (-1 : ℤ) ^ (r - 1) := by
  rw [fPoly_eval_int_one hr hrn hV (-1)]
  rcases r with _ | r'
  · omega
  rw [Finset.sum_range_succ' _ r']
  have hz : ∑ i ∈ Finset.range r',
      (Nat.choose n (i + 1) : ℤ) * (1 + (-1 : ℤ) ^ (r' + 1 - 1 - (i + 1))) *
        (1 + (-1 : ℤ)) ^ (i + 1) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp
  rw [hz, zero_add]; simp

private lemma sum_range_choose_succ (m k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), Nat.choose (m + 1) i =
      (∑ i ∈ Finset.range (k + 1), Nat.choose m i) + ∑ i ∈ Finset.range k, Nat.choose m i := by
  rw [Finset.sum_range_succ' _ k, Finset.sum_range_succ' _ k]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ]
  rw [Finset.sum_add_distrib]; ring

/-- Closed forms for the total number of codimension-`s` faces across all levels (`1 ≤ r ≤ n`,
`s < r`): both the binomial-prefix sum and the alternating sum over $0 \le i < r$. -/
theorem totalFaces_eq_sum_choose {n r s : ℕ} {V : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hs : s < r) (hV : TauCeti.InGeneralPosition V) :
    totalFaces V s =
        2 * Nat.choose n s * ∑ i ∈ Finset.range (r - s), Nat.choose (n - s - 1) i ∧
      (totalFaces V s : ℤ) =
        ∑ i ∈ Finset.range r,
          (1 + (-1 : ℤ) ^ i) * (Nat.choose n (r - 1 - i) : ℤ) *
            (Nat.choose (r - 1 - i) s : ℤ) := by
  refine ⟨?_, ?_⟩
  · induction n generalizing r s with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hr with rfl | hr_gt
      · have hs0 : s = 0 := by omega
        subst hs0
        obtain ⟨Fpos, hfin, hne, hz⟩ := dissectionFinset_rank_one (Nat.succ_pos m) hV
        have hflt : ((dissectionFinset V).filter fun F ↦ zeroCount F = 0) = dissectionFinset V := by
          rw [hfin]; ext F
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            and_iff_left_iff_imp]
          rintro (rfl | rfl) <;> [exact hz; simpa using hz]
        rw [totalFaces_eq_card, hflt, hfin, Finset.card_pair hne]; simp
      · rcases eq_or_lt_of_le hrn with hreq | hr_lt
        · subst hreq; classical
          have hfin : dissectionFinset V = Finset.univ.erase 0 := by
            ext F; simp [mem_dissectionPatterns_of_card_eq hV F]
          have hz0 : zeroCount (0 : Fin (m + 1) → SignType) = m + 1 := by simp [zeroCount_def]
          have hflt : ((dissectionFinset V).filter fun F ↦ zeroCount F = s) =
              Finset.univ.filter fun F : Fin (m + 1) → SignType ↦ zeroCount F = s := by
            rw [hfin]; ext F
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun h0 ↦ by subst h0; omega, h⟩⟩
          rw [totalFaces_eq_card, hflt, card_univ_zeroCount_eq (m + 1) s]
          have hexp : m + 1 - s = (m - s) + 1 := by omega
          have hsub : m + 1 - s - 1 = m - s := by omega
          rw [hsub, hexp, Nat.sum_range_choose (m - s), pow_succ]; ring
        · rcases r with _ | r'
          · omega
          have hr'_pos : 1 ≤ r' := by omega
          have hr'm : r' + 1 ≤ m := by omega
          have hdel_gp := inGeneralPosition_deleteConfig hV 0
          have hcon_gp := inGeneralPosition_contractConfig hV 0
          rcases s with _ | s'
          · rw [totalFaces_delete_contract_zero hr'm hV 0,
              ih (Nat.succ_pos r') hr'm (Nat.succ_pos r') hdel_gp,
              ih hr'_pos (by omega) hr'_pos hcon_gp]
            have hm1 : (m - 1) + 1 = m := by omega
            have hstep := sum_range_choose_succ (m - 1) r'
            rw [hm1] at hstep
            simp only [Nat.choose_zero_right, mul_one, Nat.sub_zero, Nat.add_sub_cancel]
            rw [hstep, mul_add]
          · rw [totalFaces_delete_contract_succ hr'm hV 0 s']
            have hdel_eq := ih (Nat.succ_pos r') hr'm hs hdel_gp
            have hcon_prev := ih hr'_pos (by omega) (by omega : s' < r') hcon_gp
            have hr1_sub : r' + 1 - (s' + 1) = r' - s' := by omega
            have hr1_sub' : r'.succ - (s' + 1) = r' - s' := hr1_sub
            rw [hr1_sub'] at hdel_eq
            by_cases hs'r' : s' + 1 < r'
            · rw [hdel_eq, ih hr'_pos (by omega) hs'r' hcon_gp, hcon_prev]
              have hm_sub : (m - (s' + 1) - 1) + 1 = m - s' - 1 := by omega
              have hr_sub : r' - s' = (r' - (s' + 1)) + 1 := by omega
              have hstep := sum_range_choose_succ (m - (s' + 1) - 1) (r' - (s' + 1))
              rw [hm_sub, ← hr_sub] at hstep
              have hn_sub : m + 1 - (s' + 1) - 1 = m - s' - 1 := by omega
              rw [hn_sub, hr1_sub, Nat.choose_succ_succ m s', hstep]; ring
            · have hs'eq : s' + 1 = r' := by omega
              subst hs'eq
              rw [totalFaces_eq_zero_of_le hcon_gp (le_refl (s' + 1)), add_zero, hdel_eq, hcon_prev]
              have hn_sub : m + 1 - (s' + 1) - 1 = m - s' - 1 := by omega
              have hr_sub : s' + 1 - s' = 1 := by omega
              rw [hn_sub, hr1_sub, hr_sub, Finset.sum_range_one, Finset.sum_range_one,
                Nat.choose_zero_right, Nat.choose_zero_right, Nat.choose_succ_succ m s']; ring
  · let m : Fin 2 →₀ ℕ := Finsupp.single 0 s
    have hpoly := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff m)
      (fPoly_eval_one_right hr hrn hV)
    change _ = _ at hpoly
    have hlhs :
        (MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, (1 : MvPolynomial (Fin 2) ℤ)]
          (fPoly V)).coeff m = (totalFaces V s : ℤ) := by
      rw [fPoly_eval_one_right_eq_sum_totalFaces hV, MvPolynomial.coeff_sum]
      have hterm : ∀ k : ℕ,
          (MvPolynomial.C (totalFaces V k : ℤ) *
            (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ k).coeff m =
          if k = s then (totalFaces V k : ℤ) else 0 := fun k ↦ by
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
        simp only [m, finsupp_single_zero_eq_iff]; split_ifs <;> simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_range, hs, ↓reduceIte]
    rw [hlhs, MvPolynomial.coeff_sum, ← Finset.sum_range_reflect] at hpoly
    rw [hpoly]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < r := Finset.mem_range.mp hi
    have hsub : r - 1 - (r - 1 - i) = i := by omega
    rw [hsub, MvPolynomial.coeff_C_mul]
    have hbinom : ((1 + MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^
        (r - 1 - i)).coeff m = (Nat.choose (r - 1 - i) s : ℤ) := by
      rw [add_comm, add_pow, MvPolynomial.coeff_sum]
      have hterm : ∀ k : ℕ,
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ k * 1 ^ (r - 1 - i - k) *
            ((r - 1 - i).choose k : MvPolynomial (Fin 2) ℤ)).coeff m =
          if k = s then (Nat.choose (r - 1 - i) s : ℤ) else 0 := fun k ↦ by
        have hcast : ((Nat.choose (r - 1 - i) k : MvPolynomial (Fin 2) ℤ)) =
            MvPolynomial.C (Nat.choose (r - 1 - i) k : ℤ) := by simp
        rw [one_pow, mul_one, hcast, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
        simp only [m, finsupp_single_zero_eq_iff]
        split_ifs with h1 <;> [subst h1; skip] <;> simp
      simp only [hterm]
      by_cases hle : s ≤ r - 1 - i
      · simp [Finset.mem_range, Nat.lt_succ_of_le hle]
      · have hnot : s ∉ Finset.range (r - 1 - i + 1) := by simp; omega
        rw [Finset.sum_ite_eq', ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    rw [hbinom]; ring

end TotalFacesAndTutte

end Papers.arxiv_2504_07752
