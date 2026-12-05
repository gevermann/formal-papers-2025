module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Topology.UnitInterval

/-!
# Non-Autonomous Iterated Function Systems, Nerve Towers, and Recursive Subcomplexes

Foundational definitions, symbolic coding maps, shifted self-similarity, nerve simplicial towers,
prefix-concatenation embeddings, recursive $(j, k, \ell)$-subcomplexes, and the alternating
two-symbol unit-interval example for `arXiv:2510.23255v2` (*On the topology of limit sets of
non-autonomous iterated function systems* by Yuto Nakajima and Takayuki Watanabe), formalized
under standard Lean axioms.

## Indexing convention

Stage indices use zero-based `j : ℕ`, so `I j` and `NonautonomousIFS.map j` represent the
$(j + 1)$-th stage alphabet $I^{(j+1)}$ and contraction family $\Phi^{(j+1)}$. Shifted systems
`NonautonomousIFS.shift Φ j` and shifted limit sets `NonautonomousIFS.shiftedLimitSet Φ j` match
zero-based $J_j$ ($J = J_0$), and `StageWord I j k` indexes $I^{(j+1)} \times \dots \times I^{(k)}$.

## Main declarations

- `Papers.arxiv_2510_23255.StageWord`, `phiVertex`, `xiVertex`, `stageWordSplitEquiv`:
  finite-stage words, truncation, concatenation, and splitting equivalences.
- `Papers.arxiv_2510_23255.NonautonomousIFS`, `stageMap`, `codingMap`, `continuous_codingMap`,
  `limitSet`: non-autonomous IFSs, stage compositions, continuous coding map, and limit set.
- `Papers.arxiv_2510_23255.NonautonomousIFS.ofAutonomous`, `limitSet_ofAutonomous`,
  `isCodingMap_codingMap_ofAutonomous`: autonomous bridge to `Dynamics.IsHyperbolicIFSWith`.
- `Papers.arxiv_2510_23255.NonautonomousIFS.shift`, `shiftedLimitSet`,
  `shiftedLimitSet_eq_iUnion`, `stagePiece`: shifted systems, Hutchinson decomposition, pieces.
- `Papers.arxiv_2510_23255.NonautonomousIFS.nerveComplex`, `nerveProj`, `xiSimplicialMap`,
  `subcomplexMjkl`: nerves $\mathcal{N}_{j,k}$, projections $\phi_{j,k}$, embeddings $\xi_u$,
  and $(j, k, \ell)$-subcomplexes $\mathcal{M}_{j,k,\ell}$.
- `Papers.arxiv_2510_23255.twoGeneratorIFS`: alternating unit-interval NIFS with exact $J_j$
  and exact face sets of $\mathcal{N}_{0,1}, \mathcal{N}_{0,2}, \mathcal{N}_{1,2},
  \mathcal{N}_{1,3}$.

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  - `\label{def:NIFS}` (Definition 1.1): `NonautonomousIFS`, `codingMap`,
    `iInter_stageMap_univ_eq_singleton`, `continuous_codingMap`, `limitSet`.
  - `\label{lem:Huchinson}` (Lemma 3.3): `shift`, `shiftedLimitSet`, `shiftedLimitSet_zero`,
    `shiftedLimitSet_eq_iUnion`, `shiftedLimitSet_eq_iUnion_of_lt`.
  - `\label{def:CechSumi}` (Definition 3.4): `nerveComplex`, `nerveProj`.
  - `\label{ex:twoGenerator}` (Example 3.5): `twoGeneratorIFS`,
    `image_val_twoGeneratorIFS_shiftedLimitSet_zero`,
    `image_val_twoGeneratorIFS_shiftedLimitSet_one`,
    `faces_twoGeneratorIFS_nerveComplex_zero_one`, `faces_twoGeneratorIFS_nerveComplex_zero_two`,
    `faces_twoGeneratorIFS_nerveComplex_one_two`, `faces_twoGeneratorIFS_nerveComplex_one_three`.
  - `\label{def:xi}` (Definition 5.1) & `\label{lem:xiSimplicial}` (Lemma 5.2): `xiVertex`,
    `xiVertex_injective`, `xiSimplicialMap`, `xiImageSubcomplex_le`.
  - `\label{def:subcomplex}` (Definition 5.7): `subcomplexMjkl`, `subcomplexMjkl_le`,
    `mem_subcomplexMjkl_iff`.
-/

public section

namespace Papers.arxiv_2510_23255

open Filter Topology
open scoped NNReal

universe u v

/-! ### 1. Finite-stage words, truncation, concatenation, and shift equivalences -/

private lemma dcongr_heq {α : Sort*} {β : α → Sort*} (f : ∀ a, β a) {a₁ a₂ : α} (h : a₁ = a₂) :
    HEq (f a₁) (f a₂) := by subst h; exact HEq.rfl
private lemma fin_mk_eq {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a = b) :
    (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩ := by subst h; rfl

/-- Finite-stage symbolic words from stage `j` to stage `k`, indexing products
$I^{(j+1)} \times \dots \times I^{(k)}$ via zero-based coordinates `r : Fin (k - j)`. -/
@[expose]
def StageWord (I : ℕ → Type v) (j k : ℕ) : Type v := ∀ r : Fin (k - j), I (j + r.1)

/-- Decidable equality on `StageWord I j k` from decidable equality on each stage alphabet. -/
instance instDecidableEqStageWord {I : ℕ → Type v} {j k : ℕ} [∀ r, DecidableEq (I r)] :
    DecidableEq (StageWord I j k) := inferInstanceAs (DecidableEq (∀ r : Fin (k - j), I (j + r.1)))
/-- Finiteness of `StageWord I j k` when each stage alphabet is finite. -/
instance instFiniteStageWord {I : ℕ → Type v} {j k : ℕ} [∀ r, Finite (I r)] :
    Finite (StageWord I j k) := inferInstanceAs (Finite (∀ r : Fin (k - j), I (j + r.1)))
/-- `Fintype` structure on `StageWord I j k` when each stage alphabet carries a `Fintype`. -/
instance instFintypeStageWord {I : ℕ → Type v} {j k : ℕ} [∀ r, Fintype (I r)] :
    Fintype (StageWord I j k) := inferInstanceAs (Fintype (∀ r : Fin (k - j), I (j + r.1)))
/-- Nonemptiness of `StageWord I j k` when each stage alphabet is nonempty. -/
instance instNonemptyStageWord {I : ℕ → Type v} {j k : ℕ} [∀ r, Nonempty (I r)] :
    Nonempty (StageWord I j k) := inferInstanceAs (Nonempty (∀ r : Fin (k - j), I (j + r.1)))

/-- Cardinality of `StageWord I j k` as the product of the stage alphabet cardinalities. -/
theorem card_stageWord (I : ℕ → Type v) (j k : ℕ) [∀ r, Fintype (I r)] :
    Fintype.card (StageWord I j k) = ∏ r : Fin (k - j), Fintype.card (I (j + r.1)) :=
  Fintype.card_pi

/-- The empty word in `StageWord I j j`. -/
def stageWordNil (I : ℕ → Type v) (j : ℕ) : StageWord I j j := fun ⟨_, hr⟩ ↦ False.elim (by omega)

/-- When `k ≤ j`, `StageWord I j k` has a unique (empty) element. -/
@[instance_reducible]
def uniqueStageWordOfLE {I : ℕ → Type v} {j k : ℕ} (hkj : k ≤ j) : Unique (StageWord I j k) where
  default := fun ⟨_, hr⟩ ↦ False.elim (by omega)
  uniq _ := funext fun ⟨_, hr⟩ ↦ False.elim (by omega)

/-- Unique element instance on `StageWord I j j`. -/
instance instUniqueStageWordSelf (I : ℕ → Type v) (j : ℕ) : Unique (StageWord I j j) :=
  uniqueStageWordOfLE le_rfl
/-- Subsingleton property of `StageWord I j k` whenever `k ≤ j`. -/
theorem subsingleton_stageWord_of_le {I : ℕ → Type v} {j k : ℕ} (hkj : k ≤ j) :
    Subsingleton (StageWord I j k) := (uniqueStageWordOfLE hkj).instSubsingleton

/-- Single-letter stage word from stage `j` to stage `j + 1`. -/
def stageWordSingle {I : ℕ → Type v} (j : ℕ) (i : I j) : StageWord I j (j + 1) :=
  fun ⟨r, hr⟩ ↦ cast (congrArg I (show j = j + r by omega)) i

/-- Equivalence between length-one words `StageWord I j (j + 1)` and `I j`. -/
def stageWordOneEquiv (I : ℕ → Type v) (j : ℕ) : StageWord I j (j + 1) ≃ I j where
  toFun v := v ⟨0, by omega⟩
  invFun := stageWordSingle j
  left_inv v := funext fun ⟨r, hr⟩ ↦
    eq_of_heq ((cast_heq _ _).trans (dcongr_heq v (fin_mk_eq (by omega))))
  right_inv _ := rfl

@[simp] theorem stageWordOneEquiv_symm_apply {I : ℕ → Type v} (j : ℕ) (i : I j) :
    (stageWordOneEquiv I j).symm i = stageWordSingle j i := by rfl
@[simp] theorem stageWordOneEquiv_stageWordSingle {I : ℕ → Type v} (j : ℕ) (i : I j) :
    stageWordOneEquiv I j (stageWordSingle j i) = i := by rfl
/-- Injectivity of `stageWordSingle j`. -/
theorem stageWordSingle_injective {I : ℕ → Type v} (j : ℕ) :
    Function.Injective (stageWordSingle (I := I) j) := (stageWordOneEquiv I j).symm.injective
@[simp] theorem stageWordSingle_inj {I : ℕ → Type v} {j : ℕ} {i₁ i₂ : I j} :
    stageWordSingle j i₁ = stageWordSingle j i₂ ↔ i₁ = i₂ :=
  (stageWordOneEquiv I j).symm.injective.eq_iff

/-- Two-letter stage word from stage `j` to stage `j + 2`. -/
def stageWordPair {I : ℕ → Type v} (j : ℕ) (i₀ : I j) (i₁ : I (j + 1)) : StageWord I j (j + 2) :=
  fun ⟨r, hr⟩ ↦
    if hr0 : r = 0 then cast (congrArg I (show j = j + r by omega)) i₀
    else cast (congrArg I (show j + 1 = j + r by omega)) i₁

/-- Equivalence between length-two words `StageWord I j (j + 2)` and `I j × I (j + 1)`. -/
def stageWordTwoEquiv (I : ℕ → Type v) (j : ℕ) : StageWord I j (j + 2) ≃ I j × I (j + 1) where
  toFun v := (v ⟨0, by omega⟩, v ⟨1, by omega⟩)
  invFun p := stageWordPair j p.1 p.2
  left_inv v := funext fun ⟨r, hr⟩ ↦ by
    dsimp only [stageWordPair]; split_ifs with hr0
    · exact eq_of_heq ((cast_heq _ _).trans (dcongr_heq v (fin_mk_eq hr0.symm)))
    · exact eq_of_heq ((cast_heq _ _).trans (dcongr_heq v (fin_mk_eq (by omega))))
  right_inv p := by rcases p with ⟨i₀, i₁⟩; rfl

@[simp] theorem stageWordTwoEquiv_symm_apply {I : ℕ → Type v} (j : ℕ) (p : I j × I (j + 1)) :
    (stageWordTwoEquiv I j).symm p = stageWordPair j p.1 p.2 := by rfl
@[simp] theorem stageWordTwoEquiv_stageWordPair {I : ℕ → Type v} (j : ℕ)
    (i₀ : I j) (i₁ : I (j + 1)) :
    stageWordTwoEquiv I j (stageWordPair j i₀ i₁) = (i₀, i₁) := by rfl
/-- Injectivity of `stageWordPair j` in both arguments. -/
@[simp] theorem stageWordPair_inj {I : ℕ → Type v} {j : ℕ} {a₁ a₂ : I j} {b₁ b₂ : I (j + 1)} :
    stageWordPair j a₁ b₁ = stageWordPair j a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  rw [← (stageWordTwoEquiv I j).apply_eq_iff_eq, stageWordTwoEquiv_stageWordPair,
    stageWordTwoEquiv_stageWordPair, Prod.mk.injEq]

/-- Truncation map $\phi_{j,k} : V(\mathcal{N}_{j,k+1}) \to V(\mathcal{N}_{j,k})$. -/
def phiVertex {I : ℕ → Type v} {j k : ℕ} (hjk : j ≤ k)
    (v : StageWord I j (k + 1)) : StageWord I j k := fun ⟨r, hr⟩ ↦ v ⟨r, by omega⟩
/-- Final coordinate $i_{k+1} \in I^{(k+1)}$ of $v \in V(\mathcal{N}_{j,k+1})$. -/
def lastCoord {I : ℕ → Type v} {j k : ℕ} (hjk : j ≤ k) (v : StageWord I j (k + 1)) : I k :=
  cast (congrArg I (show j + (k - j) = k by omega)) (v ⟨k - j, by omega⟩)

/-- Concatenation map $\xi_u : V(\mathcal{N}_{k,\ell}) \to V(\mathcal{N}_{j,\ell})$ prepending
`u : StageWord I j k` to `v : StageWord I k ℓ`. -/
def xiVertex {I : ℕ → Type v} {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (u : StageWord I j k) (v : StageWord I k ℓ) : StageWord I j ℓ :=
  fun ⟨r, hr⟩ ↦
    if hlt : r < k - j then u ⟨r, hlt⟩
    else cast (congrArg I (show k + (r - (k - j)) = j + r by omega)) (v ⟨r - (k - j), by omega⟩)

/-- Prefix component in `StageWord I j k` of `w : StageWord I j ℓ`. -/
def splitFst {I : ℕ → Type v} {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (w : StageWord I j ℓ) : StageWord I j k := fun ⟨r, hr⟩ ↦ w ⟨r, by omega⟩
/-- Suffix component in `StageWord I k ℓ` of `w : StageWord I j ℓ`. -/
def splitSnd {I : ℕ → Type v} {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (w : StageWord I j ℓ) : StageWord I k ℓ :=
  fun ⟨r, hr⟩ ↦
    cast (congrArg I (show j + (k - j + r) = k + r by omega)) (w ⟨k - j + r, by omega⟩)

@[simp] theorem splitFst_xiVertex {I : ℕ → Type v} {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (u : StageWord I j k) (v : StageWord I k ℓ) :
    splitFst hjk hkℓ (xiVertex hjk hkℓ u v) = u := by
  funext ⟨r, hr⟩; dsimp only [splitFst, xiVertex]; split_ifs; rfl
@[simp] theorem splitSnd_xiVertex {I : ℕ → Type v} {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (u : StageWord I j k) (v : StageWord I k ℓ) :
    splitSnd hjk hkℓ (xiVertex hjk hkℓ u v) = v := by
  funext ⟨r, hr⟩; dsimp only [splitSnd, xiVertex]; split_ifs with hlt
  · omega
  · exact eq_of_heq ((cast_heq _ _).trans
      ((cast_heq _ _).trans (dcongr_heq v (fin_mk_eq (by omega)))))
@[simp] theorem xiVertex_splitFst_splitSnd {I : ℕ → Type v} {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (w : StageWord I j ℓ) :
    xiVertex hjk hkℓ (splitFst hjk hkℓ w) (splitSnd hjk hkℓ w) = w := by
  funext ⟨r, hr⟩; dsimp only [xiVertex, splitFst, splitSnd]; split_ifs with hlt
  · rfl
  · exact eq_of_heq ((cast_heq _ _).trans
      ((cast_heq _ _).trans (dcongr_heq w (fin_mk_eq (by omega)))))

/-- Splitting equivalence `StageWord I j k × StageWord I k ℓ ≃ StageWord I j ℓ` via `xiVertex`. -/
def stageWordSplitEquiv {I : ℕ → Type v} {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ) :
    StageWord I j k × StageWord I k ℓ ≃ StageWord I j ℓ where
  toFun p := xiVertex hjk hkℓ p.1 p.2
  invFun w := (splitFst hjk hkℓ w, splitSnd hjk hkℓ w)
  left_inv p := Prod.ext (splitFst_xiVertex hjk hkℓ p.1 p.2) (splitSnd_xiVertex hjk hkℓ p.1 p.2)
  right_inv := xiVertex_splitFst_splitSnd hjk hkℓ

@[simp] theorem stageWordSplitEquiv_apply {I : ℕ → Type v} {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (p : StageWord I j k × StageWord I k ℓ) :
    stageWordSplitEquiv hjk hkℓ p = xiVertex hjk hkℓ p.1 p.2 := by rfl
@[simp] theorem stageWordSplitEquiv_symm_apply {I : ℕ → Type v} {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (w : StageWord I j ℓ) :
    (stageWordSplitEquiv hjk hkℓ).symm w = (splitFst hjk hkℓ w, splitSnd hjk hkℓ w) := by rfl
/-- Two concatenated words agree if and only if both their prefixes and suffixes agree. -/
@[simp] theorem xiVertex_eq_xiVertex_iff {I : ℕ → Type v} {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    {u₁ u₂ : StageWord I j k} {v₁ v₂ : StageWord I k ℓ} :
    xiVertex hjk hkℓ u₁ v₁ = xiVertex hjk hkℓ u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  rw [← (stageWordSplitEquiv hjk hkℓ).symm.apply_eq_iff_eq]; simp
/-- Injectivity of `xiVertex hjk hkℓ u` for every prefix `u : StageWord I j k`. -/
theorem xiVertex_injective {I : ℕ → Type v} {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (u : StageWord I j k) : Function.Injective (xiVertex hjk hkℓ u) :=
  fun _ _ h ↦ ((xiVertex_eq_xiVertex_iff hjk hkℓ).mp h).2

/-- Associativity of finite-stage word concatenation `xiVertex`. -/
theorem xiVertex_assoc {I : ℕ → Type v} {j k ℓ m : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (hℓm : ℓ ≤ m)
    (u : StageWord I j k) (v : StageWord I k ℓ) (w : StageWord I ℓ m) :
    xiVertex (hjk.trans hkℓ) hℓm (xiVertex hjk hkℓ u v) w =
      xiVertex hjk (hkℓ.trans hℓm) u (xiVertex hkℓ hℓm v w) := by
  funext ⟨r, hr⟩; dsimp only [xiVertex]; split_ifs <;> try omega
  · rfl
  · rfl
  · exact eq_of_heq ((cast_heq _ _).trans ((dcongr_heq w (fin_mk_eq (by omega))).trans
      ((cast_heq _ _).trans (cast_heq _ _)).symm))

/-- Appending a single stage-`k` symbol to `u : StageWord I j k`. -/
def stageWordSnoc {I : ℕ → Type v} {j k : ℕ} (hjk : j ≤ k)
    (u : StageWord I j k) (i : I k) : StageWord I j (k + 1) :=
  xiVertex hjk (Nat.le_succ k) u (stageWordSingle k i)
theorem stageWordSnoc_def {I : ℕ → Type v} {j k : ℕ} (hjk : j ≤ k)
    (u : StageWord I j k) (i : I k) :
    stageWordSnoc hjk u i = xiVertex hjk (Nat.le_succ k) u (stageWordSingle k i) := by rfl
@[simp] theorem phiVertex_stageWordSnoc {I : ℕ → Type v} {j k : ℕ} (hjk : j ≤ k)
    (u : StageWord I j k) (i : I k) : phiVertex hjk (stageWordSnoc hjk u i) = u :=
  splitFst_xiVertex hjk (Nat.le_succ k) u (stageWordSingle k i)
@[simp] theorem lastCoord_stageWordSnoc {I : ℕ → Type v} {j k : ℕ} (hjk : j ≤ k)
    (u : StageWord I j k) (i : I k) : lastCoord hjk (stageWordSnoc hjk u i) = i := by
  dsimp only [lastCoord, stageWordSnoc, xiVertex, stageWordSingle]; split_ifs with hlt
  · omega
  · exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)))
@[simp] theorem stageWordSnoc_phiVertex_lastCoord {I : ℕ → Type v} {j k : ℕ} (hjk : j ≤ k)
    (v : StageWord I j (k + 1)) : stageWordSnoc hjk (phiVertex hjk v) (lastCoord hjk v) = v := by
  have hsplit := xiVertex_splitFst_splitSnd hjk (Nat.le_succ k) v
  have hsnd : splitSnd hjk (Nat.le_succ k) v = stageWordSingle k (lastCoord hjk v) := by
    apply (stageWordOneEquiv I k).injective; rw [stageWordOneEquiv_stageWordSingle]
    dsimp only [stageWordOneEquiv, splitSnd, lastCoord]
    exact eq_of_heq ((cast_heq _ _).trans
      ((dcongr_heq v (fin_mk_eq (by omega))).trans (cast_heq _ _).symm))
  change xiVertex hjk (Nat.le_succ k) (splitFst hjk (Nat.le_succ k) v)
    (stageWordSingle k (lastCoord hjk v)) = v
  rw [← hsnd, hsplit]

/-- Surjectivity of vertex truncation `phiVertex hjk` when `I k` is nonempty. -/
theorem phiVertex_surjective {I : ℕ → Type v} {j k : ℕ} [Nonempty (I k)] (hjk : j ≤ k) :
    Function.Surjective (phiVertex (I := I) hjk) := fun u ↦
  let ⟨i⟩ := ‹Nonempty (I k)›; ⟨stageWordSnoc hjk u i, phiVertex_stageWordSnoc hjk u i⟩
/-- Truncation `phiVertex` commutes with prefix concatenation `xiVertex`. -/
@[simp] theorem phiVertex_xiVertex {I : ℕ → Type v} {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (u : StageWord I j k) (v : StageWord I k (ℓ + 1)) :
    phiVertex (hjk.trans hkℓ) (xiVertex hjk (Nat.le_succ_of_le hkℓ) u v) =
      xiVertex hjk hkℓ u (phiVertex hkℓ v) := by rfl

/-- Two-letter word expressed as concatenation of two single-letter words. -/
theorem stageWordPair_eq_xiVertex {I : ℕ → Type v} (j : ℕ) (i₀ : I j) (i₁ : I (j + 1)) :
    stageWordPair j i₀ i₁ =
      xiVertex (Nat.le_succ j) (Nat.le_succ (j + 1))
        (stageWordSingle j i₀) (stageWordSingle (j + 1) i₁) := by
  funext ⟨r, hr⟩; dsimp only [stageWordPair, xiVertex, stageWordSingle]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)

/-- Equivalence between `StageWord (fun m ↦ I (j + m)) a b` and `StageWord I (j + a) (j + b)`. -/
def stageWordShiftEquiv (I : ℕ → Type v) (j a b : ℕ) :
    StageWord (fun m ↦ I (j + m)) a b ≃ StageWord I (j + a) (j + b) where
  toFun u := fun ⟨r, hr⟩ ↦
    cast (congrArg I (show j + (a + r) = (j + a) + r by omega)) (u ⟨r, by omega⟩)
  invFun v := fun ⟨r, hr⟩ ↦
    cast (congrArg I (show (j + a) + r = j + (a + r) by omega)) (v ⟨r, by omega⟩)
  left_inv u := funext fun ⟨_, _⟩ ↦
    eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (dcongr_heq u (Fin.ext rfl))))
  right_inv v := funext fun ⟨_, _⟩ ↦
    eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (dcongr_heq v (Fin.ext rfl))))
/-- Equivalence between `StageWord (fun m ↦ I (j + m)) 0 (k - j)` and `StageWord I j k`. -/
def stageWordShiftZeroEquiv (I : ℕ → Type v) (j k : ℕ) :
    StageWord (fun m ↦ I (j + m)) 0 (k - j) ≃ StageWord I j k where
  toFun u := fun ⟨r, hr⟩ ↦
    cast (congrArg I (show j + (0 + r) = j + r by omega)) (u ⟨r, by omega⟩)
  invFun v := fun ⟨r, hr⟩ ↦
    cast (congrArg I (show j + r = j + (0 + r) by omega)) (v ⟨r, by omega⟩)
  left_inv u := funext fun ⟨_, _⟩ ↦
    eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (dcongr_heq u (Fin.ext rfl))))
  right_inv v := funext fun ⟨_, _⟩ ↦
    eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (dcongr_heq v (Fin.ext rfl))))

/-- Finite slice from `j` to `k` of an infinite symbolic sequence `ω : ∀ r : ℕ, I r`. -/
def sliceWord {I : ℕ → Type v} (ω : ∀ r : ℕ, I r) (j k : ℕ) : StageWord I j k := fun r ↦ ω (j + r.1)
/-- Length-`k` initial prefix of an infinite symbolic sequence `ω : ∀ r : ℕ, I r`. -/
def prefixWord {I : ℕ → Type v} (ω : ∀ r : ℕ, I r) (k : ℕ) : StageWord I 0 k := sliceWord ω 0 k
theorem prefixWord_def {I : ℕ → Type v} (ω : ∀ r : ℕ, I r) (k : ℕ) :
    prefixWord ω k = sliceWord ω 0 k := by rfl
@[simp] theorem phiVertex_sliceWord {I : ℕ → Type v} (ω : ∀ r : ℕ, I r) {j k : ℕ} (hjk : j ≤ k) :
    phiVertex hjk (sliceWord ω j (k + 1)) = sliceWord ω j k := by rfl
@[simp] theorem phiVertex_prefixWord {I : ℕ → Type v} (ω : ∀ r : ℕ, I r) (k : ℕ) :
    phiVertex (Nat.zero_le k) (prefixWord ω (k + 1)) = prefixWord ω k := by rfl
@[simp] theorem lastCoord_prefixWord {I : ℕ → Type v} (ω : ∀ r : ℕ, I r) (k : ℕ) :
    lastCoord (Nat.zero_le k) (prefixWord ω (k + 1)) = ω k := by
  dsimp only [lastCoord, prefixWord, sliceWord]
  exact eq_of_heq ((cast_heq _ _).trans (dcongr_heq ω (by omega)))
@[simp] theorem xiVertex_sliceWord {I : ℕ → Type v} (ω : ∀ r : ℕ, I r) {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) :
    xiVertex hjk hkℓ (sliceWord ω j k) (sliceWord ω k ℓ) = sliceWord ω j ℓ := by
  funext ⟨r, hr⟩; dsimp only [xiVertex, sliceWord]; split_ifs
  · rfl
  · exact eq_of_heq ((cast_heq _ _).trans (dcongr_heq ω (by omega)))

/-- Tail infinite sequence `(ω (k + m))_{m : ℕ}` starting at stage `k`. -/
def tailCode {I : ℕ → Type v} (ω : ∀ r : ℕ, I r) (k : ℕ) : ∀ m : ℕ, I (k + m) := fun m ↦ ω (k + m)
@[simp] theorem tailCode_apply {I : ℕ → Type v} (ω : ∀ r : ℕ, I r) (k m : ℕ) :
    tailCode ω k m = ω (k + m) := by rfl

/-- Prepend a finite prefix `u : StageWord I 0 k` to a tail sequence `τ : ∀ m : ℕ, I (k + m)`. -/
def prependCode {I : ℕ → Type v} (k : ℕ) (u : StageWord I 0 k)
    (τ : ∀ m : ℕ, I (k + m)) : ∀ r : ℕ, I r :=
  fun r ↦
    if hr : r < k then cast (congrArg I (Nat.zero_add r)) (u ⟨r, by omega⟩)
    else cast (congrArg I (show k + (r - k) = r by omega)) (τ (r - k))
@[simp] theorem prefixWord_prependCode {I : ℕ → Type v} (k : ℕ) (u : StageWord I 0 k)
    (τ : ∀ m : ℕ, I (k + m)) : prefixWord (prependCode k u τ) k = u := by
  funext ⟨r, hr⟩; dsimp only [prefixWord, sliceWord, prependCode]; split_ifs with hlt
  · exact eq_of_heq ((cast_heq _ _).trans (dcongr_heq u (fin_mk_eq (by omega))))
  · omega
@[simp] theorem tailCode_prependCode {I : ℕ → Type v} (k : ℕ) (u : StageWord I 0 k)
    (τ : ∀ m : ℕ, I (k + m)) : tailCode (prependCode k u τ) k = τ := by
  funext m; dsimp only [tailCode, prependCode]; split_ifs with hlt
  · omega
  · exact eq_of_heq ((cast_heq _ _).trans (dcongr_heq τ (by omega)))

/-! ### 2. Non-autonomous IFS, finite-stage maps, coding map, and limit set -/

/-- A non-autonomous iterated function system $(\Phi^{(j)})_{j=1}^\infty$ on a metric space `X`
with zero-based stage index sets `I : ℕ → Type v` and uniform contraction factor `< 1`. -/
@[ext]
structure NonautonomousIFS (X : Type u) [MetricSpace X] (I : ℕ → Type v) where
  /-- Uniform Lipschitz contraction upper bound $c \in \mathbb{R}_{\ge 0}$. -/
  contractionFactor : ℝ≥0
  /-- Strict contraction condition $c < 1$. -/
  contractionFactor_lt_one : contractionFactor < 1
  /-- Stage-$j$ contraction maps $f_i^{(j+1)} : X \to X$ for $i \in I^{(j+1)}$. -/
  map : (j : ℕ) → I j → X → X
  /-- Uniform Lipschitz bound $\mathrm{Lip}(f_i^{(j+1)}) \le c$ across all stages and indices. -/
  lipschitz : ∀ (j : ℕ) (i : I j), LipschitzWith contractionFactor (map j i)

namespace NonautonomousIFS

section GeneralMetric

variable {X : Type u} [MetricSpace X] {I : ℕ → Type v} (Φ : NonautonomousIFS X I)

private lemma coe_contractionFactor_lt_one : (Φ.contractionFactor : ℝ) < 1 :=
  NNReal.coe_lt_one.mpr Φ.contractionFactor_lt_one
private lemma coe_contractionFactor_nonneg : (0 : ℝ) ≤ Φ.contractionFactor :=
  Φ.contractionFactor.coe_nonneg
/-- Continuity of each stage map `Φ.map j i`. -/
theorem continuous_map (j : ℕ) (i : I j) : Continuous (Φ.map j i) := (Φ.lipschitz j i).continuous
/-- Distance contraction estimate for each stage map `Φ.map j i`. -/
theorem dist_map_le (j : ℕ) (i : I j) (x y : X) :
    dist (Φ.map j i x) (Φ.map j i y) ≤ Φ.contractionFactor * dist x y :=
  (Φ.lipschitz j i).dist_le_mul x y

private lemma map_heq {a b : ℕ} {x : I a} {y : I b} (hab : a = b) (hxy : HEq x y) :
    Φ.map a x = Φ.map b y := by subst hab; cases eq_of_heq hxy; rfl

private def stageMapAux (Φ : NonautonomousIFS X I) (j : ℕ) :
    (m : ℕ) → (∀ r : Fin m, I (j + r.1)) → X → X
  | 0, _ => id
  | m + 1, w => stageMapAux Φ j m (fun r ↦ w r.castSucc) ∘ Φ.map (j + m) (w (Fin.last m))

private lemma stageMapAux_congr {I₁ I₂ : ℕ → Type v}
    {Φ₁ : NonautonomousIFS X I₁} {Φ₂ : NonautonomousIFS X I₂} {j₁ j₂ m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {w₁ : ∀ r : Fin m₁, I₁ (j₁ + r.1)} {w₂ : ∀ r : Fin m₂, I₂ (j₂ + r.1)}
    (hmap : ∀ r : Fin m₁, Φ₁.map (j₁ + r.1) (w₁ r) = Φ₂.map (j₂ + r.1) (w₂ ⟨r.1, hm ▸ r.2⟩)) :
    stageMapAux Φ₁ j₁ m₁ w₁ = stageMapAux Φ₂ j₂ m₂ w₂ := by
  subst hm; induction m₁ with
  | zero => rfl
  | succ m ih =>
    simp only [stageMapAux]
    rw [ih (w₁ := fun r ↦ w₁ r.castSucc) (w₂ := fun r ↦ w₂ r.castSucc) fun r ↦ hmap r.castSucc]
    exact congrArg (stageMapAux Φ₂ j₂ m (fun r ↦ w₂ r.castSucc) ∘ ·) (hmap (Fin.last m))

private lemma stageMapAux_append (Φ : NonautonomousIFS X I) (j m₁ : ℕ) :
    ∀ (m₂ : ℕ) (w₁ : ∀ r : Fin m₁, I (j + r.1)) (w₂ : ∀ r : Fin m₂, I ((j + m₁) + r.1)),
      stageMapAux Φ j (m₁ + m₂)
        (fun ⟨r, hr⟩ ↦
          if hlt : r < m₁ then w₁ ⟨r, hlt⟩
          else cast (congrArg I (show (j + m₁) + (r - m₁) = j + r by omega))
            (w₂ ⟨r - m₁, by omega⟩)) =
        stageMapAux Φ j m₁ w₁ ∘ stageMapAux Φ (j + m₁) m₂ w₂
  | 0, w₁, _ => by
    change stageMapAux Φ j (m₁ + 0) _ = stageMapAux Φ j m₁ w₁
    refine stageMapAux_congr rfl fun ⟨r, hr⟩ ↦ ?_
    dsimp only; split_ifs with hlt
    · rfl
    · omega
  | m₂ + 1, w₁, w₂ => by
    let catWord : ∀ r : Fin (m₁ + m₂ + 1), I (j + r.1) := fun ⟨r, hr⟩ ↦
      if hlt : r < m₁ then w₁ ⟨r, hlt⟩
      else cast (congrArg I (show (j + m₁) + (r - m₁) = j + r by omega)) (w₂ ⟨r - m₁, by omega⟩)
    change stageMapAux Φ j (m₁ + m₂) (fun r ↦ catWord r.castSucc) ∘
      Φ.map (j + (m₁ + m₂)) (catWord (Fin.last (m₁ + m₂))) =
      stageMapAux Φ j m₁ w₁ ∘ (stageMapAux Φ (j + m₁) m₂ (fun r ↦ w₂ r.castSucc) ∘
        Φ.map ((j + m₁) + m₂) (w₂ (Fin.last m₂)))
    have hlast : Φ.map (j + (m₁ + m₂)) (catWord (Fin.last (m₁ + m₂))) =
        Φ.map ((j + m₁) + m₂) (w₂ (Fin.last m₂)) := by
      dsimp only [catWord, Fin.last]; split_ifs with hlt
      · omega
      · exact Φ.map_heq (by omega) ((cast_heq _ _).trans (dcongr_heq w₂ (fin_mk_eq (by omega))))
    rw [hlast, ← Function.comp_assoc,
      ← stageMapAux_append Φ j m₁ m₂ w₁ (fun r ↦ w₂ r.castSucc)]
    rfl

private lemma lipschitzWith_stageMapAux (j m : ℕ) (w : ∀ r : Fin m, I (j + r.1)) :
    LipschitzWith (Φ.contractionFactor ^ m) (stageMapAux Φ j m w) := by
  induction m with
  | zero => rw [pow_zero]; exact LipschitzWith.id
  | succ m ih =>
    rw [pow_succ]; exact (ih (fun r ↦ w r.castSucc)).comp (Φ.lipschitz (j + m) (w (Fin.last m)))

/-- Finite-stage composition $f_v = f^{(j+1)}_{v_0} \circ \dots \circ f^{(k)}_{v_{k-j-1}} : X \to X$
for `v : StageWord I j k`. -/
def stageMap {j k : ℕ} (v : StageWord I j k) : X → X := stageMapAux Φ j (k - j) v
/-- For `k ≤ j`, `stageMap` on any word in `StageWord I j k` is the identity map. -/
theorem stageMap_of_le {j k : ℕ} (hkj : k ≤ j) (v : StageWord I j k) : Φ.stageMap v = id :=
  stageMapAux_congr (Φ₁ := Φ) (Φ₂ := Φ) (j₁ := j) (j₂ := j)
    (w₂ := fun ⟨_, hr⟩ ↦ False.elim (by omega)) (Nat.sub_eq_zero_of_le hkj)
    fun ⟨_, hr⟩ ↦ False.elim (by omega)
@[simp] theorem stageMap_zero (j : ℕ) (v : StageWord I j j) : Φ.stageMap v = id :=
  Φ.stageMap_of_le le_rfl v
/-- On a single-letter word `stageWordSingle j i`, `stageMap` equals `Φ.map j i`. -/
@[simp] theorem stageMap_stageWordSingle (j : ℕ) (i : I j) :
    Φ.stageMap (stageWordSingle j i) = Φ.map j i :=
  stageMapAux_congr (Φ₁ := Φ) (Φ₂ := Φ) (j₁ := j) (j₂ := j) (show j + 1 - j = 1 by omega)
    (w₁ := stageWordSingle j i)
    (w₂ := fun ⟨r, _⟩ ↦ cast (congrArg I (show j = j + r by omega)) i) fun ⟨_, _⟩ ↦ rfl

/-- Right-step decomposition $f_v = f_{\phi(v)} \circ f^{(k+1)}_{v_{k-j}}$ for `j ≤ k`. -/
theorem stageMap_succ_right {j k : ℕ} (hjk : j ≤ k) (v : StageWord I j (k + 1)) :
    Φ.stageMap v = Φ.stageMap (phiVertex hjk v) ∘ Φ.map k (lastCoord hjk v) := by
  let w₂ : ∀ r : Fin ((k - j) + 1), I (j + r.1) := fun ⟨r, hr⟩ ↦ v ⟨r, by omega⟩
  have h1 : Φ.stageMap v = stageMapAux Φ j ((k - j) + 1) w₂ :=
    stageMapAux_congr (by omega) fun ⟨_, _⟩ ↦ rfl
  rw [h1]; dsimp only [stageMapAux, stageMap, phiVertex, lastCoord, w₂, Fin.last]
  exact congrArg (_ ∘ ·) (Φ.map_heq (by omega) (cast_heq _ _).symm)

/-- Functoriality $f_{\xi_u(v)} = f_u \circ f_v$ of `stageMap` under `xiVertex`. -/
theorem stageMap_xiVertex {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (u : StageWord I j k) (v : StageWord I k ℓ) :
    Φ.stageMap (xiVertex hjk hkℓ u v) = Φ.stageMap u ∘ Φ.stageMap v := by
  let v' : ∀ r : Fin (ℓ - k), I ((j + (k - j)) + r.1) :=
    fun ⟨r, hr⟩ ↦ cast (congrArg I (show k + r = (j + (k - j)) + r by omega)) (v ⟨r, hr⟩)
  have hv' : stageMapAux Φ (j + (k - j)) (ℓ - k) v' = Φ.stageMap v :=
    stageMapAux_congr rfl fun ⟨r, hr⟩ ↦ Φ.map_heq (by dsimp; omega) (cast_heq _ _)
  change stageMapAux Φ j (ℓ - j) (xiVertex hjk hkℓ u v) =
    stageMapAux Φ j (k - j) u ∘ Φ.stageMap v
  rw [← hv', ← stageMapAux_append Φ j (k - j) (ℓ - k) u v']
  refine stageMapAux_congr (by omega) fun ⟨r, hr⟩ ↦ ?_
  dsimp only [xiVertex]; split_ifs with hlt
  · rfl
  · have h₁ : HEq (cast (congrArg I (show k + (r - (k - j)) = j + r by omega))
        (v ⟨r - (k - j), by omega⟩)) (v ⟨r - (k - j), by omega⟩) := cast_heq _ _
    have h₂ : HEq (v' ⟨r - (k - j), by omega⟩) (v ⟨r - (k - j), by omega⟩) := cast_heq _ _
    have h₃ : HEq (cast (congrArg I (show (j + (k - j)) + (r - (k - j)) = j + r by omega))
        (v' ⟨r - (k - j), by omega⟩)) (v' ⟨r - (k - j), by omega⟩) := cast_heq _ _
    exact Φ.map_heq rfl (h₁.trans (h₃.trans h₂).symm)

/-- Left-step decomposition of `stageMap` at stage `j` when `j < k`. -/
theorem stageMap_succ_left {j k : ℕ} (hjk : j < k) (v : StageWord I j k) :
    Φ.stageMap v =
      Φ.map j (stageWordOneEquiv I j (splitFst (Nat.le_succ j) (Nat.succ_le_of_lt hjk) v)) ∘
        Φ.stageMap (splitSnd (Nat.le_succ j) (Nat.succ_le_of_lt hjk) v) := by
  have hsk : j + 1 ≤ k := Nat.succ_le_of_lt hjk
  conv_lhs => rw [← xiVertex_splitFst_splitSnd (Nat.le_succ j) hsk v]
  rw [Φ.stageMap_xiVertex (Nat.le_succ j) hsk]; congr 1
  conv_lhs =>
    rw [← (stageWordOneEquiv I j).symm_apply_apply (splitFst (Nat.le_succ j) hsk v),
      stageWordOneEquiv_symm_apply, Φ.stageMap_stageWordSingle]

/-- `stageMap` on `v : StageWord I j k` is Lipschitz with constant `c ^ (k - j)`. -/
theorem lipschitzWith_stageMap {j k : ℕ} (v : StageWord I j k) :
    LipschitzWith (Φ.contractionFactor ^ (k - j)) (Φ.stageMap v) :=
  Φ.lipschitzWith_stageMapAux j (k - j) v
/-- Continuity of `stageMap` on every finite-stage word. -/
theorem continuous_stageMap {j k : ℕ} (v : StageWord I j k) : Continuous (Φ.stageMap v) :=
  (Φ.lipschitzWith_stageMap v).continuous
/-- Diameter contraction bound for `Φ.stageMap v '' S` for any bounded set `S`. -/
theorem diam_image_stageMap_le_of_isBounded {j k : ℕ} (v : StageWord I j k)
    {S : Set X} (hS : Bornology.IsBounded S) :
    Metric.diam (Φ.stageMap v '' S) ≤ (Φ.contractionFactor : ℝ) ^ (k - j) * Metric.diam S := by
  simpa only [NNReal.coe_pow] using (Φ.lipschitzWith_stageMap v).diam_image_le S hS
/-- Diameter contraction bound for `Φ.stageMap v '' S` on a compact metric space `X`. -/
theorem diam_image_stageMap_le [CompactSpace X] {j k : ℕ} (v : StageWord I j k) (S : Set X) :
    Metric.diam (Φ.stageMap v '' S) ≤ (Φ.contractionFactor : ℝ) ^ (k - j) * Metric.diam S :=
  Φ.diam_image_stageMap_le_of_isBounded v (Bornology.IsBounded.all S)

end GeneralMetric

section CodingAndLimitSet

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)

omit [CompactSpace X] [Nonempty X] in
private lemma stageMap_prefixWord_univ_antitone (ω : ∀ j : ℕ, I j) :
    Antitone (fun k : ℕ ↦ Φ.stageMap (prefixWord ω k) '' (Set.univ : Set X)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [Φ.stageMap_succ_right (Nat.zero_le k) (prefixWord ω (k + 1)), phiVertex_prefixWord,
      Set.image_comp]
    exact Set.image_mono (Set.subset_univ _)

private lemma nonempty_iInter_stageMap_univ (ω : ∀ j : ℕ, I j) :
    (⋂ k : ℕ, Φ.stageMap (prefixWord ω k) '' (Set.univ : Set X)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ Φ.stageMap (prefixWord ω k) '' (Set.univ : Set X))
    (fun k ↦ Φ.stageMap_prefixWord_univ_antitone ω (Nat.le_succ k))
    (fun _ ↦ Set.univ_nonempty.image _) (isCompact_univ.image (Φ.continuous_stageMap _))
    (fun _ ↦ (isCompact_univ.image (Φ.continuous_stageMap _)).isClosed)

omit [CompactSpace X] [Nonempty X] in
private lemma tendsto_pow_diam_univ :
    Tendsto (fun k : ℕ ↦ (Φ.contractionFactor : ℝ) ^ k * Metric.diam (Set.univ : Set X))
      atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    Φ.coe_contractionFactor_nonneg Φ.coe_contractionFactor_lt_one).mul_const
    (Metric.diam (Set.univ : Set X))

omit [Nonempty X] in
private lemma subsingleton_iInter_stageMap_univ (ω : ∀ j : ℕ, I j) :
    (⋂ k : ℕ, Φ.stageMap (prefixWord ω k) '' (Set.univ : Set X)).Subsingleton := fun x hx y hy ↦
  dist_le_zero.mp <| ge_of_tendsto' Φ.tendsto_pow_diam_univ fun k ↦ by
    have hd := Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _)
      (Set.mem_iInter.mp hx k) (Set.mem_iInter.mp hy k)
    simpa using hd.trans (Φ.diam_image_stageMap_le (prefixWord ω k) Set.univ)

/-- Symbolic coding map $\Pi : \prod_{j=0}^\infty I_j \to X$ sending $\omega$ to the unique point
in $\bigcap_{k=0}^\infty f_{\omega|_k}(X)$. -/
noncomputable def codingMap (ω : ∀ j : ℕ, I j) : X := (Φ.nonempty_iInter_stageMap_univ ω).choose
/-- Singleton intersection identity $\bigcap_{k=0}^\infty f_{\omega|_k}(X) = \{\Pi(\omega)\}$. -/
theorem iInter_stageMap_univ_eq_singleton (ω : ∀ j : ℕ, I j) :
    (⋂ k : ℕ, Φ.stageMap (prefixWord ω k) '' (Set.univ : Set X)) = {Φ.codingMap ω} :=
  Set.Subsingleton.eq_singleton_of_mem (Φ.subsingleton_iInter_stageMap_univ ω)
    (Φ.nonempty_iInter_stageMap_univ ω).choose_spec
/-- Singleton intersection over positive lengths $k \ge 1$. -/
theorem iInter_succ_stageMap_univ_eq_singleton (ω : ∀ j : ℕ, I j) :
    (⋂ k : ℕ, Φ.stageMap (prefixWord ω (k + 1)) '' (Set.univ : Set X)) = {Φ.codingMap ω} := by
  rw [← Φ.iInter_stageMap_univ_eq_singleton ω]; ext x; simp only [Set.mem_iInter]
  refine ⟨fun h k ↦ ?_, fun h k ↦ h (k + 1)⟩
  cases k with
  | zero => exact Φ.stageMap_prefixWord_univ_antitone ω (Nat.zero_le 1) (h 0)
  | succ k => exact h k
/-- Every finite-stage image $f_{\omega|_k}(X)$ contains $\Pi(\omega)$. -/
theorem codingMap_mem_stageMap_univ (ω : ∀ j : ℕ, I j) (k : ℕ) :
    Φ.codingMap ω ∈ Φ.stageMap (prefixWord ω k) '' (Set.univ : Set X) := by
  have hmem : Φ.codingMap ω ∈ ⋂ n : ℕ, Φ.stageMap (prefixWord ω n) '' (Set.univ : Set X) := by
    rw [Φ.iInter_stageMap_univ_eq_singleton ω]; exact Set.mem_singleton _
  exact Set.mem_iInter.mp hmem k
/-- Pointwise characterization of `codingMap` by membership in all cylinder images. -/
theorem eq_codingMap_iff {ω : ∀ j : ℕ, I j} {x : X} :
    x = Φ.codingMap ω ↔ ∀ k : ℕ, x ∈ Φ.stageMap (prefixWord ω k) '' (Set.univ : Set X) := by
  rw [← Set.mem_singleton_iff, ← Φ.iInter_stageMap_univ_eq_singleton ω, Set.mem_iInter]

/-- Distance bound between `codingMap` values of infinite sequences sharing a length-`k` prefix. -/
theorem dist_codingMap_le_of_prefixWord_eq {ω₁ ω₂ : ∀ j : ℕ, I j} {k : ℕ}
    (h : prefixWord ω₁ k = prefixWord ω₂ k) :
    dist (Φ.codingMap ω₁) (Φ.codingMap ω₂) ≤
      (Φ.contractionFactor : ℝ) ^ k * Metric.diam (Set.univ : Set X) := by
  have h₁ := Φ.codingMap_mem_stageMap_univ ω₁ k
  have h₂ : Φ.codingMap ω₂ ∈ Φ.stageMap (prefixWord ω₁ k) '' (Set.univ : Set X) :=
    h ▸ Φ.codingMap_mem_stageMap_univ ω₂ k
  have hd := Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) h₁ h₂
  simpa using hd.trans (Φ.diam_image_stageMap_le (prefixWord ω₁ k) Set.univ)

/-- Continuity of $\Pi : \prod_{j=0}^\infty I_j \to X$ under discrete stage topologies. -/
theorem continuous_codingMap [∀ j, TopologicalSpace (I j)] [∀ j, DiscreteTopology (I j)] :
    Continuous Φ.codingMap := by
  rw [continuous_iff_continuousAt]; intro ω; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨k, hk⟩ := (Φ.tendsto_pow_diam_univ.eventually (gt_mem_nhds hε)).exists
  let U : Set (∀ j : ℕ, I j) := ⋂ r : Fin k, {ω' | ω' r.1 = ω r.1}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun r ↦
    (isOpen_discrete ({ω r.1} : Set (I r.1))).preimage (continuous_apply r.1)
  refine Filter.mem_of_superset (hU_open.mem_nhds (Set.mem_iInter.mpr fun _ ↦ rfl)) fun ω' hω' ↦ ?_
  have hpref : prefixWord ω' k = prefixWord ω k := funext fun ⟨r, hr⟩ ↦ by
    dsimp only [prefixWord, sliceWord]; rw [Nat.zero_add]
    exact Set.mem_iInter.mp hω' ⟨r, by omega⟩
  exact (Φ.dist_codingMap_le_of_prefixWord_eq hpref).trans_lt hk

/-- The limit set $J = \Pi(\prod_{j=0}^\infty I_j)$ of a non-autonomous IFS. -/
noncomputable def limitSet : Set X := Set.range Φ.codingMap
theorem limitSet_def : Φ.limitSet = Set.range Φ.codingMap := by rfl
@[simp] theorem mem_limitSet_iff {x : X} :
    x ∈ Φ.limitSet ↔ ∃ ω : ∀ j : ℕ, I j, Φ.codingMap ω = x := by rfl
/-- Every coding map value belongs to `Φ.limitSet`. -/
theorem codingMap_mem_limitSet (ω : ∀ j : ℕ, I j) : Φ.codingMap ω ∈ Φ.limitSet :=
  Set.mem_range_self ω
/-- Nonemptiness of `Φ.limitSet` when all stage alphabets are nonempty. -/
theorem limitSet_nonempty [∀ j, Nonempty (I j)] : Φ.limitSet.Nonempty :=
  Set.range_nonempty Φ.codingMap
/-- Compactness of `Φ.limitSet` when all stage alphabets are finite. -/
theorem isCompact_limitSet [∀ j, Finite (I j)] : IsCompact Φ.limitSet := by
  let _ : ∀ j, TopologicalSpace (I j) := fun _ ↦ ⊥
  have _ : ∀ j, DiscreteTopology (I j) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ j, CompactSpace (I j) := fun _ ↦ Finite.compactSpace
  exact isCompact_range Φ.continuous_codingMap

end CodingAndLimitSet

/-! ### 3. Shifted systems, Hutchinson decomposition, and autonomous specialization -/

section ShiftAndHutchinson

variable {X : Type u} [MetricSpace X] {I : ℕ → Type v} (Φ : NonautonomousIFS X I)

/-- Shifted non-autonomous IFS $(\Phi^{(j+m+1)})_{m=0}^\infty$ starting at stage `j`. -/
def shift (j : ℕ) : NonautonomousIFS X (fun m ↦ I (j + m)) where
  contractionFactor := Φ.contractionFactor
  contractionFactor_lt_one := Φ.contractionFactor_lt_one
  map m := Φ.map (j + m)
  lipschitz m := Φ.lipschitz (j + m)

@[simp] theorem shift_contractionFactor (j : ℕ) :
    (Φ.shift j).contractionFactor = Φ.contractionFactor := by rfl
@[simp] theorem shift_map (j m : ℕ) (i : I (j + m)) :
    (Φ.shift j).map m i = Φ.map (j + m) i := by rfl
/-- Compatibility of `stageMap` on `Φ.shift j` with `stageWordShiftEquiv`. -/
theorem stageMap_shift (j a b : ℕ) (u : StageWord (fun m ↦ I (j + m)) a b) :
    (Φ.shift j).stageMap u = Φ.stageMap (stageWordShiftEquiv I j a b u) :=
  stageMapAux_congr (by omega) fun ⟨r, hr⟩ ↦ by
    dsimp only [shift, stageWordShiftEquiv, Equiv.coe_fn_mk]
    exact Φ.map_heq (by omega) ((dcongr_heq u (fin_mk_eq rfl)).trans (cast_heq _ _).symm)
/-- Compatibility of `stageMap` on `Φ.shift j` from `0` to `k - j` with
`stageWordShiftZeroEquiv`. -/
theorem stageMap_shift_zero (j k : ℕ) (u : StageWord (fun m ↦ I (j + m)) 0 (k - j)) :
    (Φ.shift j).stageMap u = Φ.stageMap (stageWordShiftZeroEquiv I j k u) :=
  stageMapAux_congr (by omega) fun ⟨r, hr⟩ ↦ by
    dsimp only [shift, stageWordShiftZeroEquiv, Equiv.coe_fn_mk]
    exact Φ.map_heq (by omega) ((dcongr_heq u (fin_mk_eq rfl)).trans (cast_heq _ _).symm)

variable [CompactSpace X] [Nonempty X]

/-- Shifted limit set $J_j$, defined as the limit set of `Φ.shift j`. -/
noncomputable def shiftedLimitSet (j : ℕ) : Set X := (Φ.shift j).limitSet
theorem shiftedLimitSet_def (j : ℕ) : Φ.shiftedLimitSet j = (Φ.shift j).limitSet := by rfl
/-- Compactness of `Φ.shiftedLimitSet j` when each stage alphabet is finite. -/
theorem isCompact_shiftedLimitSet [∀ r, Finite (I r)] (j : ℕ) : IsCompact (Φ.shiftedLimitSet j) :=
  (Φ.shift j).isCompact_limitSet
/-- Closedness of `Φ.shiftedLimitSet j` when each stage alphabet is finite. -/
theorem isClosed_shiftedLimitSet [∀ r, Finite (I r)] (j : ℕ) : IsClosed (Φ.shiftedLimitSet j) :=
  (Φ.isCompact_shiftedLimitSet j).isClosed
/-- Nonemptiness of `Φ.shiftedLimitSet j` when each stage alphabet is nonempty. -/
theorem shiftedLimitSet_nonempty [∀ r, Nonempty (I r)] (j : ℕ) :
    (Φ.shiftedLimitSet j).Nonempty := (Φ.shift j).limitSet_nonempty

/-- Coding-map factorization $\Pi(\omega) = f_{\omega|_k}(\Pi^{(k)}(\mathrm{tail}_k(\omega)))$. -/
theorem codingMap_eq_stageMap_shift (ω : ∀ r : ℕ, I r) (k : ℕ) :
    Φ.codingMap ω = Φ.stageMap (prefixWord ω k) ((Φ.shift k).codingMap (tailCode ω k)) := by
  symm; rw [Φ.eq_codingMap_iff]; intro n
  have hmem_tail := (Φ.shift k).codingMap_mem_stageMap_univ (tailCode ω k) n
  have hk_le : k ≤ k + n := Nat.le_add_right k n
  have hshift_eq :
      (Φ.shift k).stageMap (prefixWord (tailCode ω k) n) = Φ.stageMap (sliceWord ω k (k + n)) := by
    rw [Φ.stageMap_shift k 0 n (prefixWord (tailCode ω k) n)]; congr 1; funext ⟨r, hr⟩
    dsimp only [stageWordShiftEquiv, Equiv.coe_fn_mk, prefixWord, sliceWord, tailCode]
    exact eq_of_heq ((cast_heq _ _).trans (dcongr_heq ω (show k + (0 + r) = k + r by omega)))
  rw [hshift_eq] at hmem_tail
  have himg : Φ.stageMap (prefixWord ω k) ((Φ.shift k).codingMap (tailCode ω k)) ∈
      Φ.stageMap (prefixWord ω (k + n)) '' (Set.univ : Set X) := by
    rw [prefixWord_def ω (k + n), prefixWord_def ω k,
      ← xiVertex_sliceWord ω (Nat.zero_le k) hk_le, Φ.stageMap_xiVertex (Nat.zero_le k) hk_le,
      Set.image_comp]
    exact Set.mem_image_of_mem _ hmem_tail
  exact Φ.stageMap_prefixWord_univ_antitone ω (Nat.le_add_left n k) himg

/-- Applying `codingMap` to `prependCode k u τ` applies `stageMap u` to the shifted coding map. -/
theorem codingMap_prependCode (k : ℕ) (u : StageWord I 0 k) (τ : ∀ m : ℕ, I (k + m)) :
    Φ.codingMap (prependCode k u τ) = Φ.stageMap u ((Φ.shift k).codingMap τ) := by
  rw [Φ.codingMap_eq_stageMap_shift (prependCode k u τ) k,
    prefixWord_prependCode, tailCode_prependCode]
/-- Base Hutchinson decomposition $J = \bigcup_{u} f_u(J_k)$. -/
theorem limitSet_eq_iUnion_shiftedLimitSet (k : ℕ) :
    Φ.limitSet = ⋃ u : StageWord I 0 k, Φ.stageMap u '' Φ.shiftedLimitSet k := by
  ext x; simp only [mem_limitSet_iff, Set.mem_iUnion, Set.mem_image, shiftedLimitSet_def]
  exact ⟨fun ⟨ω, hω⟩ ↦ ⟨prefixWord ω k, (Φ.shift k).codingMap (tailCode ω k),
      ⟨tailCode ω k, rfl⟩, (Φ.codingMap_eq_stageMap_shift ω k).symm.trans hω⟩,
    fun ⟨u, _, ⟨τ, rfl⟩, hx⟩ ↦ ⟨prependCode k u τ, (Φ.codingMap_prependCode k u τ).trans hx⟩⟩
private lemma limitSet_eq_of_equiv {I₁ I₂ : ℕ → Type v}
    (Φ₁ : NonautonomousIFS X I₁) (Φ₂ : NonautonomousIFS X I₂)
    (e : (∀ n : ℕ, I₁ n) ≃ (∀ n : ℕ, I₂ n))
    (hmap : ∀ (ω : ∀ n : ℕ, I₁ n) (r : ℕ), Φ₁.map r (ω r) = Φ₂.map r (e ω r)) :
    Φ₁.limitSet = Φ₂.limitSet := by
  have hcode : ∀ ω, Φ₁.codingMap ω = Φ₂.codingMap (e ω) := fun ω ↦ by
    rw [eq_codingMap_iff]; intro n
    have hstage : Φ₁.stageMap (prefixWord ω n) = Φ₂.stageMap (prefixWord (e ω) n) :=
      stageMapAux_congr rfl fun ⟨r, _⟩ ↦ hmap ω (0 + r)
    exact hstage ▸ Φ₁.codingMap_mem_stageMap_univ ω n
  ext x; simp only [mem_limitSet_iff]
  exact ⟨fun ⟨ω, hω⟩ ↦ ⟨e ω, (hcode ω).symm.trans hω⟩,
    fun ⟨ω', hω'⟩ ↦ ⟨e.symm ω', (hcode _).trans ((congrArg _ (e.apply_symm_apply ω')).trans hω')⟩⟩
/-- Iterated shift identity `(Φ.shift j).shiftedLimitSet m = Φ.shiftedLimitSet (j + m)`. -/
theorem shiftedLimitSet_shift (j m : ℕ) :
    (Φ.shift j).shiftedLimitSet m = Φ.shiftedLimitSet (j + m) :=
  limitSet_eq_of_equiv ((Φ.shift j).shift m) (Φ.shift (j + m))
    { toFun := fun ω n ↦ cast (congrArg I (by omega)) (ω n)
      invFun := fun ω n ↦ cast (congrArg I (by omega)) (ω n)
      left_inv := fun ω ↦ funext fun _ ↦ by simp
      right_inv := fun ω ↦ funext fun _ ↦ by simp }
    fun ω r ↦ Φ.map_heq (by omega) (cast_heq _ _).symm
/-- At shift `0`, `shiftedLimitSet 0` coincides with `limitSet` ($J_0 = J$). -/
@[simp] theorem shiftedLimitSet_zero : Φ.shiftedLimitSet 0 = Φ.limitSet :=
  limitSet_eq_of_equiv (Φ.shift 0) Φ
    { toFun := fun ω n ↦ cast (congrArg I (Nat.zero_add n)) (ω n)
      invFun := fun ω n ↦ cast (congrArg I (Nat.zero_add n).symm) (ω n)
      left_inv := fun ω ↦ funext fun _ ↦ by simp
      right_inv := fun ω ↦ funext fun _ ↦ by simp }
    fun ω r ↦ Φ.map_heq (Nat.zero_add r) (cast_heq _ _).symm
/-- Non-autonomous Hutchinson decomposition $J_j = \bigcup_{v} f_v(J_k)$ for all $j \le k$. -/
theorem shiftedLimitSet_eq_iUnion {j k : ℕ} (hjk : j ≤ k) :
    Φ.shiftedLimitSet j = ⋃ v : StageWord I j k, Φ.stageMap v '' Φ.shiftedLimitSet k := by
  rw [shiftedLimitSet_def, (Φ.shift j).limitSet_eq_iUnion_shiftedLimitSet (k - j),
    Φ.shiftedLimitSet_shift j (k - j), show j + (k - j) = k by omega]
  ext x; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨u, hx⟩ ↦ ?_, fun ⟨v, hx⟩ ↦ ⟨(stageWordShiftZeroEquiv I j k).symm v, ?_⟩⟩
  · rw [Φ.stageMap_shift_zero j k] at hx; exact ⟨stageWordShiftZeroEquiv I j k u, hx⟩
  · rwa [Φ.stageMap_shift_zero j k, (stageWordShiftZeroEquiv I j k).apply_symm_apply]
/-- Strict-inequality specialization of `shiftedLimitSet_eq_iUnion` for $j < k$. -/
theorem shiftedLimitSet_eq_iUnion_of_lt {j k : ℕ} (hjk : j < k) :
    Φ.shiftedLimitSet j = ⋃ v : StageWord I j k, Φ.stageMap v '' Φ.shiftedLimitSet k :=
  Φ.shiftedLimitSet_eq_iUnion hjk.le
/-- Single-step shifted self-similarity $J_j = \bigcup_{i \in I^{(j+1)}} f_i^{(j+1)}(J_{j+1})$. -/
theorem shiftedLimitSet_eq_iUnion_succ (j : ℕ) :
    Φ.shiftedLimitSet j = ⋃ i : I j, Φ.map j i '' Φ.shiftedLimitSet (j + 1) := by
  rw [Φ.shiftedLimitSet_eq_iUnion (Nat.le_succ j)]; ext x; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨v, hx⟩ ↦ ⟨stageWordOneEquiv I j v, ?_⟩,
    fun ⟨i, hx⟩ ↦ ⟨stageWordSingle j i, by rwa [Φ.stageMap_stageWordSingle]⟩⟩
  have hv : stageWordSingle j (stageWordOneEquiv I j v) = v := by
    rw [← stageWordOneEquiv_symm_apply, (stageWordOneEquiv I j).symm_apply_apply]
  rwa [← hv, Φ.stageMap_stageWordSingle] at hx
end ShiftAndHutchinson

section AutonomousBridge
variable {X : Type u} [MetricSpace X] {Sigma : Type v}
/-- View `hr : Dynamics.IsHyperbolicIFSWith r F` as a constant-stage `NonautonomousIFS`. -/
def ofAutonomous {r : ℝ≥0} {F : Sigma → X → X} (hr : Dynamics.IsHyperbolicIFSWith r F) :
    NonautonomousIFS X (fun _ ↦ Sigma) where
  contractionFactor := r
  contractionFactor_lt_one := hr.lt_one
  map _ := F
  lipschitz _ := hr.lipschitzWith
@[simp] theorem ofAutonomous_contractionFactor {r : ℝ≥0} {F : Sigma → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) : (ofAutonomous hr).contractionFactor = r := by rfl
@[simp] theorem ofAutonomous_map {r : ℝ≥0} {F : Sigma → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (j : ℕ) (i : Sigma) :
    (ofAutonomous hr).map j i = F i := by rfl
@[simp] theorem shift_ofAutonomous {r : ℝ≥0} {F : Sigma → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (j : ℕ) :
    (ofAutonomous hr).shift j = ofAutonomous hr := by rfl
@[simp] theorem shiftedLimitSet_ofAutonomous [CompactSpace X] [Nonempty X] {r : ℝ≥0}
    {F : Sigma → X → X} (hr : Dynamics.IsHyperbolicIFSWith r F) (j : ℕ) :
    (ofAutonomous hr).shiftedLimitSet j = (ofAutonomous hr).limitSet := by rfl
/-- On `ofAutonomous hr`, `stageMap` on `prefixWord ω n` agrees with `Dynamics.wordMap`. -/
theorem stageMap_ofAutonomous_prefixWord {r : ℝ≥0} {F : Sigma → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (ω : ℕ → Sigma) (n : ℕ) :
    (ofAutonomous hr).stageMap (prefixWord ω n) =
      Dynamics.wordMap F (Dynamics.seqRestrict ω n) := by
  induction n with
  | zero => rw [(ofAutonomous hr).stageMap_zero, Dynamics.seqRestrict_zero, Dynamics.wordMap_nil]
  | succ n ih =>
    rw [(ofAutonomous hr).stageMap_succ_right (Nat.zero_le n), phiVertex_prefixWord,
      lastCoord_prefixWord, ih, Dynamics.seqRestrict_succ_append, Dynamics.wordMap_append,
      Dynamics.wordMap_singleton, ofAutonomous_map]
/-- The limit set of `ofAutonomous hr` coincides with `(hr.attractor : Set X)`. -/
theorem limitSet_ofAutonomous [CompactSpace X] [Nonempty X] [Finite Sigma] [Nonempty Sigma]
    {r : ℝ≥0} {F : Sigma → X → X} (hr : Dynamics.IsHyperbolicIFSWith r F) :
    (ofAutonomous hr).limitSet = (hr.attractor : Set X) := by
  let B : TopologicalSpace.NonemptyCompacts X :=
    ⟨⟨(ofAutonomous hr).limitSet, (ofAutonomous hr).isCompact_limitSet⟩,
      (ofAutonomous hr).limitSet_nonempty⟩
  have hfix : (⋃ i : Sigma, F i '' (B : Set X)) = (B : Set X) := by
    simpa [B] using ((ofAutonomous hr).shiftedLimitSet_eq_iUnion_succ 0).symm
  rw [hr.attractor_eq]
  exact congrArg SetLike.coe (Dynamics.eq_attractor_of_iUnion_image_eq hr.isHyperbolicIFS hfix)
/-- `(ofAutonomous hr).codingMap` satisfies `Dynamics.IsCodingMap` for `(F, hr.attractor)`. -/
theorem isCodingMap_codingMap_ofAutonomous [CompactSpace X] [Nonempty X]
    [Finite Sigma] [Nonempty Sigma] {r : ℝ≥0} {F : Sigma → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) :
    Dynamics.IsCodingMap F (hr.attractor : Set X) (ofAutonomous hr).codingMap := by
  refine ⟨limitSet_ofAutonomous hr, fun i ω ↦ ?_, fun ω ↦ ?_⟩
  · rw [(ofAutonomous hr).codingMap_eq_stageMap_shift (Dynamics.seqPrepend i ω) 1,
      shift_ofAutonomous]
    have htail : tailCode (Dynamics.seqPrepend i ω) 1 = ω := by
      funext m; simp [tailCode, Nat.add_comm 1 m, Dynamics.seqPrepend_succ]
    have hpref : prefixWord (Dynamics.seqPrepend i ω) 1 = stageWordSingle 0 i :=
      (stageWordOneEquiv (fun _ ↦ Sigma) 0).injective <| by
        rw [stageWordOneEquiv_stageWordSingle]; exact Dynamics.seqPrepend_zero i ω
    rw [htail, hpref, (ofAutonomous hr).stageMap_stageWordSingle, ofAutonomous_map]
  · ext x; simp only [Set.mem_iInter, Set.mem_singleton_iff, Dynamics.ifsCell_def,
      ← stageMap_ofAutonomous_prefixWord hr ω]
    refine ⟨fun hx ↦ (ofAutonomous hr).eq_codingMap_iff.mpr
        fun n ↦ Set.image_mono (Set.subset_univ _) (hx n), ?_⟩
    rintro rfl n
    rw [(ofAutonomous hr).codingMap_eq_stageMap_shift ω n, shift_ofAutonomous,
      ← limitSet_ofAutonomous hr]
    exact Set.mem_image_of_mem _ ((ofAutonomous hr).codingMap_mem_limitSet _)
end AutonomousBridge

/-! ### 4. Stage pieces, nerve complexes, projections, embeddings, and subcomplexes -/

section NerveAndSubcomplex
variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)
/-- Finite-stage piece $f_v(J_k) \subseteq X$ indexed by `v : StageWord I j k`. -/
noncomputable def stagePiece (j k : ℕ) (v : StageWord I j k) : Set X :=
  Φ.stageMap v '' Φ.shiftedLimitSet k
theorem stagePiece_def (j k : ℕ) (v : StageWord I j k) :
    Φ.stagePiece j k v = Φ.stageMap v '' Φ.shiftedLimitSet k := by rfl
@[simp] theorem mem_stagePiece_iff {j k : ℕ} {v : StageWord I j k} {x : X} :
    x ∈ Φ.stagePiece j k v ↔ ∃ y ∈ Φ.shiftedLimitSet k, Φ.stageMap v y = x := by rfl
/-- Nonemptiness of every piece `Φ.stagePiece j k v` when all stage alphabets are nonempty. -/
theorem stagePiece_nonempty [∀ r, Nonempty (I r)] (j k : ℕ) (v : StageWord I j k) :
    (Φ.stagePiece j k v).Nonempty := (Φ.shiftedLimitSet_nonempty k).image (Φ.stageMap v)
/-- Compactness of `Φ.stagePiece j k v` when all stage alphabets are finite. -/
theorem isCompact_stagePiece [∀ r, Finite (I r)] (j k : ℕ) (v : StageWord I j k) :
    IsCompact (Φ.stagePiece j k v) :=
  (Φ.isCompact_shiftedLimitSet k).image (Φ.continuous_stageMap v)
/-- Closedness of `Φ.stagePiece j k v` when all stage alphabets are finite. -/
theorem isClosed_stagePiece [∀ r, Finite (I r)] (j k : ℕ) (v : StageWord I j k) :
    IsClosed (Φ.stagePiece j k v) := (Φ.isCompact_stagePiece j k v).isClosed
/-- Diameter bound $\mathrm{diam}(f_v(J_k)) \le c^{k-j}\,\mathrm{diam}(X)$. -/
theorem diam_stagePiece_le_univ (j k : ℕ) (v : StageWord I j k) :
    Metric.diam (Φ.stagePiece j k v) ≤
      (Φ.contractionFactor : ℝ) ^ (k - j) * Metric.diam (Set.univ : Set X) :=
  (Metric.diam_mono (Set.image_mono (Set.subset_univ _)) (Bornology.IsBounded.all _)).trans
    (Φ.diam_image_stageMap_le v Set.univ)
/-- Each piece `Φ.stagePiece j k v` is contained in `Φ.shiftedLimitSet j` for `j ≤ k`. -/
theorem stagePiece_subset_shiftedLimitSet {j k : ℕ} (hjk : j ≤ k) (v : StageWord I j k) :
    Φ.stagePiece j k v ⊆ Φ.shiftedLimitSet j := by
  rw [Φ.shiftedLimitSet_eq_iUnion hjk]; exact Set.subset_iUnion (Φ.stagePiece j k) v
/-- Decomposition of `Φ.shiftedLimitSet j` as the union of all `Φ.stagePiece j k v` for `j ≤ k`. -/
theorem shiftedLimitSet_eq_iUnion_stagePiece {j k : ℕ} (hjk : j ≤ k) :
    Φ.shiftedLimitSet j = ⋃ v : StageWord I j k, Φ.stagePiece j k v :=
  Φ.shiftedLimitSet_eq_iUnion hjk
/-- One-step refinement $f_u(J_k) = \bigcup_{i \in I^{(k+1)}} f_{(u,i)}(J_{k+1})$ of pieces. -/
theorem stagePiece_eq_iUnion_stageWordSnoc {j k : ℕ} (hjk : j ≤ k) (u : StageWord I j k) :
    Φ.stagePiece j k u = ⋃ i : I k, Φ.stagePiece j (k + 1) (stageWordSnoc hjk u i) := by
  rw [stagePiece_def, Φ.shiftedLimitSet_eq_iUnion_succ k, Set.image_iUnion]; congr 1; ext i
  rw [stagePiece_def, Φ.stageMap_succ_right hjk (stageWordSnoc hjk u i),
    phiVertex_stageWordSnoc, lastCoord_stageWordSnoc, Set.image_comp]
/-- Refinement monotonicity $f_v(J_{k+1}) \subseteq f_{\phi(v)}(J_k)$ under vertex truncation. -/
theorem stagePiece_subset_phiVertex {j k : ℕ} (hjk : j ≤ k) (v : StageWord I j (k + 1)) :
    Φ.stagePiece j (k + 1) v ⊆ Φ.stagePiece j k (phiVertex hjk v) := by
  rw [Φ.stagePiece_eq_iUnion_stageWordSnoc hjk (phiVertex hjk v)]
  conv_lhs => rw [← stageWordSnoc_phiVertex_lastCoord hjk v]
  exact Set.subset_iUnion (fun i ↦ Φ.stagePiece j (k + 1) (stageWordSnoc hjk (phiVertex hjk v) i))
    (lastCoord hjk v)
/-- Action of `xiVertex` on stage pieces: $f_{\xi_u(v)}(J_\ell) = f_u(f_v(J_\ell))$. -/
theorem stagePiece_xiVertex {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (u : StageWord I j k) (v : StageWord I k ℓ) :
    Φ.stagePiece j ℓ (xiVertex hjk hkℓ u v) = Φ.stageMap u '' Φ.stagePiece k ℓ v := by
  rw [stagePiece_def, stagePiece_def, Φ.stageMap_xiVertex hjk hkℓ u v, Set.image_comp]
/-- Compatibility of `stagePiece` under `Φ.shift j`. -/
theorem stagePiece_shift (j a b : ℕ) (u : StageWord (fun m ↦ I (j + m)) a b) :
    (Φ.shift j).stagePiece a b u =
      Φ.stagePiece (j + a) (j + b) (stageWordShiftEquiv I j a b u) := by
  rw [stagePiece_def, stagePiece_def, Φ.stageMap_shift, Φ.shiftedLimitSet_shift]
/-- Nerve simplicial complex $\mathcal{N}_{j,k}$ of the covering $\{f_v(J_k)\}$ of $J_j$. -/
noncomputable def nerveComplex [∀ r, Nonempty (I r)] (j k : ℕ) :
    AbstractSimplicialComplex (StageWord I j k) :=
  AbstractSimplicialComplex.nerve (Φ.stagePiece j k) (fun v ↦ Φ.stagePiece_nonempty j k v)
theorem nerveComplex_def [∀ r, Nonempty (I r)] (j k : ℕ) :
    Φ.nerveComplex j k = AbstractSimplicialComplex.nerve (Φ.stagePiece j k)
      (fun v ↦ Φ.stagePiece_nonempty j k v) := by rfl
@[simp] theorem mem_nerveComplex_iff [∀ r, Nonempty (I r)] {j k : ℕ}
    {σ : Finset (StageWord I j k)} :
    σ ∈ Φ.nerveComplex j k ↔ σ.Nonempty ∧ (⋂ v ∈ σ, Φ.stagePiece j k v).Nonempty := by rfl
/-- Every element of `StageWord I j k` is an active vertex of `Φ.nerveComplex j k`. -/
@[simp] theorem vertices_nerveComplex [∀ r, Nonempty (I r)] (j k : ℕ) :
    (Φ.nerveComplex j k).toPreAbstractSimplicialComplex.vertices = Set.univ :=
  Set.eq_univ_of_forall fun v ↦ (Φ.nerveComplex j k).singleton_mem v
/-- Pair membership in `Φ.nerveComplex j k` is equivalent to nonempty pairwise overlap. -/
theorem pair_mem_nerveComplex_iff [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k : ℕ}
    {u v : StageWord I j k} :
    ({u, v} : Finset (StageWord I j k)) ∈ Φ.nerveComplex j k ↔
      (Φ.stagePiece j k u ∩ Φ.stagePiece j k v).Nonempty := by
  rw [mem_nerveComplex_iff]
  simp only [Finset.insert_nonempty, true_and, Finset.mem_insert, Finset.mem_singleton,
    Set.Nonempty, Set.mem_iInter, Set.mem_inter_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx u (Or.inl rfl), hx v (Or.inr rfl)⟩,
    fun ⟨x, hxu, hxv⟩ ↦ ⟨x, by rintro w (rfl | rfl) <;> assumption⟩⟩
/-- Adjacency in `Φ.nerveComplex j k` is equivalent to nonempty pairwise overlap of `stagePiece`. -/
theorem adj_nerveComplex_iff [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k : ℕ}
    {u v : StageWord I j k} :
    (Φ.nerveComplex j k).toPreAbstractSimplicialComplex.Adj u v ↔
      (Φ.stagePiece j k u ∩ Φ.stagePiece j k v).Nonempty := by
  rw [PreAbstractSimplicialComplex.adj_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, Φ.pair_mem_nerveComplex_iff]
/-- Simplicial projection $\phi_{j,k} : \mathcal{N}_{j,k+1} \to \mathcal{N}_{j,k}$. -/
noncomputable def nerveProj [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k : ℕ}
    (hjk : j ≤ k) :
    PreAbstractSimplicialComplex.SimplicialMap
      (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex
      (Φ.nerveComplex j k).toPreAbstractSimplicialComplex where
  toFun := phiVertex hjk
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_nerveComplex_iff] at hσ ⊢
    rcases hσ with ⟨hσ_ne, x, hx⟩
    refine ⟨hσ_ne.image _, x, Set.mem_iInter₂.mpr fun u hu ↦ ?_⟩
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    exact Φ.stagePiece_subset_phiVertex hjk v (Set.mem_iInter₂.mp hx v hv)
theorem coe_nerveProj [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k : ℕ} (hjk : j ≤ k) :
    ⇑(Φ.nerveProj hjk) = phiVertex hjk := by rfl
@[simp] theorem nerveProj_apply [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k : ℕ}
    (hjk : j ≤ k) (v : StageWord I j (k + 1)) : Φ.nerveProj hjk v = phiVertex hjk v := by rfl
/-- Simplicial prefix-concatenation map $\xi_u : \mathcal{N}_{k,\ell} \to \mathcal{N}_{j,\ell}$. -/
noncomputable def xiSimplicialMap [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (u : StageWord I j k) :
    PreAbstractSimplicialComplex.SimplicialMap
      (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex
      (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex where
  toFun := xiVertex hjk hkℓ u
  map_face' τ hτ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_nerveComplex_iff] at hτ ⊢
    rcases hτ with ⟨hτ_ne, y, hy⟩
    refine ⟨hτ_ne.image _, Φ.stageMap u y, Set.mem_iInter₂.mpr fun w hw ↦ ?_⟩
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    rw [Φ.stagePiece_xiVertex hjk hkℓ u v]
    exact Set.mem_image_of_mem _ (Set.mem_iInter₂.mp hy v hv)
theorem coe_xiSimplicialMap [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (u : StageWord I j k) :
    ⇑(Φ.xiSimplicialMap hjk hkℓ u) = xiVertex hjk hkℓ u := by rfl
@[simp] theorem xiSimplicialMap_apply [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (u : StageWord I j k) (v : StageWord I k ℓ) :
    Φ.xiSimplicialMap hjk hkℓ u v = xiVertex hjk hkℓ u v := by rfl
/-- Commutativity $\phi_{j,\ell} \circ \xi_u = \xi_u \circ \phi_{k,\ell}$. -/
theorem nerveProj_comp_xiSimplicialMap [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (u : StageWord I j k) :
    (Φ.nerveProj (hjk.trans hkℓ)).comp (Φ.xiSimplicialMap hjk (Nat.le_succ_of_le hkℓ) u) =
      (Φ.xiSimplicialMap hjk hkℓ u).comp (Φ.nerveProj hkℓ) :=
  DFunLike.ext _ _ fun _ ↦ by
    rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      nerveProj_apply, xiSimplicialMap_apply, xiSimplicialMap_apply, nerveProj_apply,
      phiVertex_xiVertex]
/-- The image $\xi_u(\mathcal{N}_{k,\ell})$ is a subcomplex of $\mathcal{N}_{j,\ell}$. -/
theorem xiImageSubcomplex_le [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (u : StageWord I j k) :
    (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk hkℓ u) ≤
      (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex :=
  (Φ.xiSimplicialMap hjk hkℓ u).map_le
/-- Injectivity and subcomplex property of $\xi_u$ for $j < k < \ell$. -/
theorem xiVertex_injective_and_map_le_of_lt [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    {j k ℓ : ℕ} (hjk : j < k) (hkℓ : k < ℓ) (u : StageWord I j k) :
    Function.Injective (xiVertex hjk.le hkℓ.le u) ∧
      (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk.le hkℓ.le u) ≤
        (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex :=
  ⟨xiVertex_injective hjk.le hkℓ.le u, Φ.xiImageSubcomplex_le hjk.le hkℓ.le u⟩
/-- Recursive $(j, k, \ell)$-subcomplex
$\mathcal{M}_{j,k,\ell} = \bigcup_{u \in V(\mathcal{N}_{j,k})} \xi_u(\mathcal{N}_{k,\ell})$. -/
noncomputable def subcomplexMjkl [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) : PreAbstractSimplicialComplex (StageWord I j ℓ) :=
  ⨆ u : StageWord I j k,
    (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk hkℓ u)
theorem subcomplexMjkl_def [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) :
    Φ.subcomplexMjkl hjk hkℓ = ⨆ u : StageWord I j k,
      (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk hkℓ u) := by rfl
/-- Inclusion $\mathcal{M}_{j,k,\ell} \le \mathcal{N}_{j,\ell}$ of the $(j,k,\ell)$-subcomplex. -/
theorem subcomplexMjkl_le [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) :
    Φ.subcomplexMjkl hjk hkℓ ≤ (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex :=
  iSup_le fun u ↦ Φ.xiImageSubcomplex_le hjk hkℓ u
/-- Each component $\xi_u(\mathcal{N}_{k,\ell})$ is a subcomplex of $\mathcal{M}_{j,k,\ell}$. -/
theorem xiImageSubcomplex_le_subcomplexMjkl [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (u : StageWord I j k) :
    (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk hkℓ u) ≤
      Φ.subcomplexMjkl hjk hkℓ :=
  le_iSup (fun u ↦ (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk hkℓ u)) u

/-- Explicit face characterization of `subcomplexMjkl`: a simplex belongs to
$\mathcal{M}_{j,k,\ell}$ iff it is the $\xi_u$-image of a simplex in $\mathcal{N}_{k,\ell}$. -/
@[simp] theorem mem_subcomplexMjkl_iff [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) {σ : Finset (StageWord I j ℓ)} :
    σ ∈ Φ.subcomplexMjkl hjk hkℓ ↔
      ∃ u : StageWord I j k, ∃ τ ∈ Φ.nerveComplex k ℓ, τ.image (xiVertex hjk hkℓ u) = σ := by
  change σ ∈ (⨆ u : StageWord I j k,
    (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk hkℓ u)).faces ↔ _
  simp only [iSup, sSup, Set.mem_iUnion, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, rfl⟩, hσ⟩
    rcases PreAbstractSimplicialComplex.mem_map_iff.mp hσ with ⟨τ, hτ, rfl⟩
    exact ⟨u, τ, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mp hτ, rfl⟩
  · rintro ⟨u, τ, hτ, rfl⟩
    exact ⟨_, ⟨u, rfl⟩, PreAbstractSimplicialComplex.mem_map_iff.mpr
      ⟨τ, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr hτ, rfl⟩⟩

/-- Every singleton `{w}` belongs to `Φ.subcomplexMjkl hjk hkℓ`. -/
theorem singleton_mem_subcomplexMjkl [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (w : StageWord I j ℓ) :
    ({w} : Finset (StageWord I j ℓ)) ∈ Φ.subcomplexMjkl hjk hkℓ := by
  rw [Φ.mem_subcomplexMjkl_iff hjk hkℓ]
  refine ⟨splitFst hjk hkℓ w, {splitSnd hjk hkℓ w}, (Φ.nerveComplex k ℓ).singleton_mem _, ?_⟩
  rw [Finset.image_singleton, xiVertex_splitFst_splitSnd]
/-- The vertex set of `Φ.subcomplexMjkl hjk hkℓ` is all of `StageWord I j ℓ`. -/
@[simp] theorem vertices_subcomplexMjkl [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)] {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) : (Φ.subcomplexMjkl hjk hkℓ).vertices = Set.univ :=
  Set.eq_univ_of_forall fun w ↦ Φ.singleton_mem_subcomplexMjkl hjk hkℓ w

/-- Distinct prefixes `u₁ ≠ u₂` yield vertex-disjoint summands $\xi_{u_1}(\mathcal{N}_{k,\ell})$
and $\xi_{u_2}(\mathcal{N}_{k,\ell})$. -/
theorem disjoint_vertices_xiImageSubcomplex [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ) {u₁ u₂ : StageWord I j k} (hu : u₁ ≠ u₂) :
    Disjoint
      ((Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk hkℓ u₁)).vertices
      ((Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk hkℓ u₂)).vertices := by
  rw [Set.disjoint_left]; intro w hw₁ hw₂
  rw [PreAbstractSimplicialComplex.mem_vertices, PreAbstractSimplicialComplex.mem_map_iff]
    at hw₁ hw₂
  rcases hw₁ with ⟨τ₁, hτ₁, himg₁⟩; rcases hw₂ with ⟨τ₂, hτ₂, himg₂⟩
  rcases ((Φ.nerveComplex k ℓ).isRelLowerSet_faces hτ₁).1 with ⟨v₁, hv₁⟩
  rcases ((Φ.nerveComplex k ℓ).isRelLowerSet_faces hτ₂).1 with ⟨v₂, hv₂⟩
  have heq₁ : xiVertex hjk hkℓ u₁ v₁ = w :=
    Finset.mem_singleton.mp (himg₁ ▸ Finset.mem_image_of_mem _ hv₁)
  have heq₂ : xiVertex hjk hkℓ u₂ v₂ = w :=
    Finset.mem_singleton.mp (himg₂ ▸ Finset.mem_image_of_mem _ hv₂)
  exact hu (((xiVertex_eq_xiVertex_iff hjk hkℓ).mp (heq₁.trans heq₂.symm)).1)

end NerveAndSubcomplex

end NonautonomousIFS

/-! ### 5. Alternating two-generator unit-interval example -/

/-- Stage maps on `[0, 1]` for the alternating two-symbol IFS (`false` = $a$, `true` = $b$): at
even zero-based `j` (odd 1-based stage) the maps are $5x/7$ and $5x/7 + 2/7$; at odd zero-based
`j` (even 1-based stage) the maps are $2x/5$ and $2x/5 + 3/5$. -/
noncomputable def twoGeneratorMap (j : ℕ) (b : Bool)
    (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if j % 2 = 0 then
    match b with
    | false => ⟨5 * (x : ℝ) / 7, by constructor <;> linarith [x.2.1, x.2.2]⟩
    | true => ⟨5 * (x : ℝ) / 7 + 2 / 7, by constructor <;> linarith [x.2.1, x.2.2]⟩
  else
    match b with
    | false => ⟨2 * (x : ℝ) / 5, by constructor <;> linarith [x.2.1, x.2.2]⟩
    | true => ⟨2 * (x : ℝ) / 5 + 3 / 5, by constructor <;> linarith [x.2.1, x.2.2]⟩

@[simp] theorem coe_twoGeneratorMap_even_false {j : ℕ} (hj : j % 2 = 0) (x : Set.Icc (0 : ℝ) 1) :
    (twoGeneratorMap j false x : ℝ) = 5 * (x : ℝ) / 7 := by simp [twoGeneratorMap, hj]
@[simp] theorem coe_twoGeneratorMap_even_true {j : ℕ} (hj : j % 2 = 0) (x : Set.Icc (0 : ℝ) 1) :
    (twoGeneratorMap j true x : ℝ) = 5 * (x : ℝ) / 7 + 2 / 7 := by simp [twoGeneratorMap, hj]
@[simp] theorem coe_twoGeneratorMap_odd_false {j : ℕ} (hj : j % 2 = 1) (x : Set.Icc (0 : ℝ) 1) :
    (twoGeneratorMap j false x : ℝ) = 2 * (x : ℝ) / 5 := by
  have hne : j % 2 ≠ 0 := by omega
  simp [twoGeneratorMap, hne]
@[simp] theorem coe_twoGeneratorMap_odd_true {j : ℕ} (hj : j % 2 = 1) (x : Set.Icc (0 : ℝ) 1) :
    (twoGeneratorMap j true x : ℝ) = 2 * (x : ℝ) / 5 + 3 / 5 := by
  have hne : j % 2 ≠ 0 := by omega
  simp [twoGeneratorMap, hne]
private lemma twoGeneratorMap_even_eq (n : ℕ) : twoGeneratorMap (2 * n) = twoGeneratorMap 0 := by
  funext b x; simp [twoGeneratorMap]
private lemma twoGeneratorMap_odd_eq (n : ℕ) : twoGeneratorMap (2 * n + 1) = twoGeneratorMap 1 := by
  funext b x; simp [twoGeneratorMap]

/-- Alternating two-generator non-autonomous IFS on `[0, 1]` with contraction factor `5 / 7`. -/
noncomputable def twoGeneratorIFS : NonautonomousIFS (Set.Icc (0 : ℝ) 1) (fun _ ↦ Bool) where
  contractionFactor := ⟨5 / 7, by norm_num⟩
  contractionFactor_lt_one := by change (5 / 7 : ℝ) < 1; norm_num
  map := twoGeneratorMap
  lipschitz j b := LipschitzWith.of_dist_le_mul fun x y ↦ by
    change |(twoGeneratorMap j b x : ℝ) - (twoGeneratorMap j b y : ℝ)| ≤
      (5 / 7 : ℝ) * |(x : ℝ) - (y : ℝ)|
    dsimp only [twoGeneratorMap]; split_ifs <;> cases b
    · rw [show 5 * (x : ℝ) / 7 - 5 * (y : ℝ) / 7 = (5 / 7 : ℝ) * ((x : ℝ) - (y : ℝ)) by ring,
        abs_mul, abs_of_nonneg (by norm_num)]
    · rw [show (5 * (x : ℝ) / 7 + 2 / 7) - (5 * (y : ℝ) / 7 + 2 / 7) =
          (5 / 7 : ℝ) * ((x : ℝ) - (y : ℝ)) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    · rw [show 2 * (x : ℝ) / 5 - 2 * (y : ℝ) / 5 = (2 / 5 : ℝ) * ((x : ℝ) - (y : ℝ)) by ring,
        abs_mul, abs_of_nonneg (by norm_num)]; nlinarith [abs_nonneg ((x : ℝ) - (y : ℝ))]
    · rw [show (2 * (x : ℝ) / 5 + 3 / 5) - (2 * (y : ℝ) / 5 + 3 / 5) =
          (2 / 5 : ℝ) * ((x : ℝ) - (y : ℝ)) by ring, abs_mul, abs_of_nonneg (by norm_num)]
      nlinarith [abs_nonneg ((x : ℝ) - (y : ℝ))]

@[simp] theorem twoGeneratorIFS_map (j : ℕ) (b : Bool) :
    twoGeneratorIFS.map j b = twoGeneratorMap j b := by rfl
/-- Period-two shift invariance of `twoGeneratorIFS`. -/
@[simp] theorem shift_two_twoGeneratorIFS : twoGeneratorIFS.shift 2 = twoGeneratorIFS := by
  ext : 1
  · rfl
  · funext m b x; simp [NonautonomousIFS.shift_map, twoGeneratorIFS_map, twoGeneratorMap]

private def oddTargetSet : Set (Set.Icc (0 : ℝ) 1) :=
  {x | (x : ℝ) ∈ Set.Icc (0 : ℝ) (2 / 5) ∪ Set.Icc (3 / 5) 1}
private lemma image_stage1_univ :
    (⋃ b : Bool, twoGeneratorMap 1 b '' (Set.univ : Set (Set.Icc (0 : ℝ) 1))) = oddTargetSet := by
  ext x; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and, oddTargetSet,
    Set.mem_ofPred, Set.mem_union, Set.mem_Icc]
  refine ⟨fun ⟨b, y, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hy; cases b
    · left; rw [coe_twoGeneratorMap_odd_false rfl]; exact ⟨by linarith [y.2.1], by linarith [y.2.2]⟩
    · right; rw [coe_twoGeneratorMap_odd_true rfl]; exact ⟨by linarith [y.2.1], by linarith [y.2.2]⟩
  · rcases h with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · refine ⟨false, ⟨5 * (x : ℝ) / 2, by constructor <;> linarith⟩, Subtype.ext ?_⟩
      rw [coe_twoGeneratorMap_odd_false rfl]; ring
    · refine ⟨true, ⟨5 * ((x : ℝ) - 3 / 5) / 2, by constructor <;> linarith⟩, Subtype.ext ?_⟩
      rw [coe_twoGeneratorMap_odd_true rfl]; ring
private lemma image_stage0_oddTargetSet :
    (⋃ b : Bool, twoGeneratorMap 0 b '' oddTargetSet) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true, oddTargetSet,
    Set.mem_ofPred, Set.mem_union, Set.mem_Icc]
  by_cases hx : (x : ℝ) ≤ 2 / 7
  · refine ⟨false, ⟨7 * (x : ℝ) / 5, by constructor <;> linarith [x.2.1]⟩,
      Or.inl ⟨by linarith [x.2.1], by linarith⟩, Subtype.ext ?_⟩
    rw [coe_twoGeneratorMap_even_false rfl]; ring
  · by_cases hx2 : (x : ℝ) ≤ 4 / 7
    · refine ⟨true, ⟨7 * ((x : ℝ) - 2 / 7) / 5, by constructor <;> linarith⟩,
        Or.inl ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
      rw [coe_twoGeneratorMap_even_true rfl]; ring
    · by_cases hx3 : (x : ℝ) ≤ 5 / 7
      · refine ⟨false, ⟨7 * (x : ℝ) / 5, by constructor <;> linarith⟩,
          Or.inr ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
        rw [coe_twoGeneratorMap_even_false rfl]; ring
      · refine ⟨true, ⟨7 * ((x : ℝ) - 2 / 7) / 5, by constructor <;> linarith [x.2.2]⟩,
          Or.inr ⟨by linarith, by linarith [x.2.2]⟩, Subtype.ext ?_⟩
        rw [coe_twoGeneratorMap_even_true rfl]; ring
private lemma exists_twoStep_preimage (x : Set.Icc (0 : ℝ) 1) :
    ∃ (b₀ b₁ : Bool) (z : Set.Icc (0 : ℝ) 1),
      twoGeneratorMap 0 b₀ (twoGeneratorMap 1 b₁ z) = x := by
  have hx : x ∈ ⋃ b₀ : Bool, twoGeneratorMap 0 b₀ '' oddTargetSet := by
    rw [image_stage0_oddTargetSet]; exact Set.mem_univ x
  rcases Set.mem_iUnion.mp hx with ⟨b₀, y, hy, rfl⟩
  rw [← image_stage1_univ] at hy; rcases Set.mem_iUnion.mp hy with ⟨b₁, z, _, rfl⟩
  exact ⟨b₀, b₁, z, rfl⟩

/-- The limit set $J_0 = J$ of `twoGeneratorIFS` is the entire unit interval `[0, 1]`. -/
theorem twoGeneratorIFS_limitSet_eq_univ : twoGeneratorIFS.limitSet = Set.univ := by
  refine Set.eq_univ_of_forall fun x₀ ↦ ?_
  choose f₀ f₁ g hg using exists_twoStep_preimage
  let seqPt : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ g^[n] x₀
  let ω : ℕ → Bool := fun r ↦ if r % 2 = 0 then f₀ (seqPt (r / 2)) else f₁ (seqPt (r / 2))
  have hstep : ∀ n : ℕ, twoGeneratorIFS.stageMap (prefixWord ω (2 * n)) (seqPt n) = x₀ := by
    intro n; induction n with
    | zero => simp [seqPt]
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
        twoGeneratorIFS.stageMap_succ_right (Nat.zero_le (2 * n + 1)), phiVertex_prefixWord,
        lastCoord_prefixWord, twoGeneratorIFS.stageMap_succ_right (Nat.zero_le (2 * n)),
        phiVertex_prefixWord, lastCoord_prefixWord]
      have hω0 : ω (2 * n) = f₀ (seqPt n) := by
        have hmod : (2 * n) % 2 = 0 := by omega
        have hdiv : (2 * n) / 2 = n := by omega
        dsimp only [ω]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmod), hdiv]
      have hω1 : ω (2 * n + 1) = f₁ (seqPt n) := by
        have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        dsimp only [ω]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hmod h), hdiv]
      have hseq : seqPt (n + 1) = g (seqPt n) := Function.iterate_succ_apply' g n x₀
      simp only [Function.comp_apply, twoGeneratorIFS_map, twoGeneratorMap_even_eq,
        twoGeneratorMap_odd_eq, hω0, hω1, hseq, hg (seqPt n), ih]
  exact ⟨ω, (twoGeneratorIFS.eq_codingMap_iff.mpr fun k ↦
    twoGeneratorIFS.stageMap_prefixWord_univ_antitone ω (by omega : k ≤ 2 * k)
      ⟨seqPt k, Set.mem_univ _, hstep k⟩).symm⟩
/-- Shifted limit set $J_0$ of `twoGeneratorIFS` on `[0, 1]`. -/
theorem twoGeneratorIFS_shiftedLimitSet_zero :
    twoGeneratorIFS.shiftedLimitSet 0 = Set.univ := by
  rw [twoGeneratorIFS.shiftedLimitSet_zero, twoGeneratorIFS_limitSet_eq_univ]
/-- Shifted limit set $J_2$ of `twoGeneratorIFS` on `[0, 1]`. -/
@[simp] theorem twoGeneratorIFS_shiftedLimitSet_two :
    twoGeneratorIFS.shiftedLimitSet 2 = Set.univ := by
  rw [NonautonomousIFS.shiftedLimitSet_def, shift_two_twoGeneratorIFS,
    twoGeneratorIFS_limitSet_eq_univ]
/-- Shifted limit set $J_1 = [0, 2/5] \cup [3/5, 1]$ of `twoGeneratorIFS` inside `[0, 1]`. -/
theorem twoGeneratorIFS_shiftedLimitSet_one :
    twoGeneratorIFS.shiftedLimitSet 1 =
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Icc (0 : ℝ) (2 / 5) ∪ Set.Icc (3 / 5) 1} := by
  rw [twoGeneratorIFS.shiftedLimitSet_eq_iUnion_succ 1, twoGeneratorIFS_shiftedLimitSet_two]
  exact image_stage1_univ
/-- For every even `j`, `twoGeneratorIFS.shiftedLimitSet j` is all of `[0, 1]`. -/
theorem twoGeneratorIFS_shiftedLimitSet_of_even {j : ℕ} (hj : Even j) :
    twoGeneratorIFS.shiftedLimitSet j = Set.univ := by
  rcases hj with ⟨m, rfl⟩; induction m with
  | zero => exact twoGeneratorIFS_shiftedLimitSet_zero
  | succ m ih =>
    rw [show m + 1 + (m + 1) = 2 + (m + m) by omega,
      ← twoGeneratorIFS.shiftedLimitSet_shift 2 (m + m), shift_two_twoGeneratorIFS, ih]
/-- For every odd `j`, `twoGeneratorIFS.shiftedLimitSet j` is `[0, 2/5] ∪ [3/5, 1]`. -/
theorem twoGeneratorIFS_shiftedLimitSet_of_odd {j : ℕ} (hj : Odd j) :
    twoGeneratorIFS.shiftedLimitSet j =
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Icc (0 : ℝ) (2 / 5) ∪ Set.Icc (3 / 5) 1} := by
  rcases hj with ⟨m, rfl⟩; induction m with
  | zero => exact twoGeneratorIFS_shiftedLimitSet_one
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega,
      ← twoGeneratorIFS.shiftedLimitSet_shift 2 (2 * m + 1), shift_two_twoGeneratorIFS, ih]
/-- In `ℝ`, the limit set $J_0$ of `twoGeneratorIFS` equals `Set.Icc (0 : ℝ) 1`. -/
theorem image_val_twoGeneratorIFS_shiftedLimitSet_zero :
    Subtype.val '' twoGeneratorIFS.shiftedLimitSet 0 = Set.Icc (0 : ℝ) 1 := by
  rw [twoGeneratorIFS_shiftedLimitSet_zero, Set.image_univ, Subtype.range_coe_subtype]; rfl
/-- In `ℝ`, `twoGeneratorIFS.shiftedLimitSet 1` equals `Icc 0 (2 / 5) ∪ Icc (3 / 5) 1`. -/
theorem image_val_twoGeneratorIFS_shiftedLimitSet_one :
    Subtype.val '' twoGeneratorIFS.shiftedLimitSet 1 =
      Set.Icc (0 : ℝ) (2 / 5) ∪ Set.Icc (3 / 5) 1 := by
  rw [twoGeneratorIFS_shiftedLimitSet_one]
  ext r; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_union, Set.mem_Icc]
  exact ⟨fun ⟨_, hx, hxr⟩ ↦ hxr ▸ hx, fun h ↦ by
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> exact ⟨⟨r, by linarith, by linarith⟩, by tauto, rfl⟩⟩

/-- Length-one vertex constructor for `twoGeneratorIFS` (`false` = $a$, `true` = $b$). -/
def twoGenVertex1 (j : ℕ) (b : Bool) : StageWord (fun _ ↦ Bool) j (j + 1) := stageWordSingle j b
theorem twoGenVertex1_def (j : ℕ) (b : Bool) : twoGenVertex1 j b = stageWordSingle j b := by rfl
/-- Length-two vertex constructor for `twoGeneratorIFS` (`false` = $a$, `true` = $b$). -/
def twoGenVertex2 (j : ℕ) (b₀ b₁ : Bool) : StageWord (fun _ ↦ Bool) j (j + 2) :=
  stageWordPair j b₀ b₁
theorem twoGenVertex2_def (j : ℕ) (b₀ b₁ : Bool) :
    twoGenVertex2 j b₀ b₁ = stageWordPair j b₀ b₁ := by rfl
private lemma stageMap_twoGenVertex2 (j : ℕ) (b₀ b₁ : Bool) :
    twoGeneratorIFS.stageMap (twoGenVertex2 j b₀ b₁) =
      twoGeneratorMap j b₀ ∘ twoGeneratorMap (j + 1) b₁ := by
  rw [twoGenVertex2_def, stageWordPair_eq_xiVertex,
    twoGeneratorIFS.stageMap_xiVertex (Nat.le_succ j) (Nat.le_succ (j + 1)),
    twoGeneratorIFS.stageMap_stageWordSingle, twoGeneratorIFS.stageMap_stageWordSingle,
    twoGeneratorIFS_map, twoGeneratorIFS_map]
private lemma subset_insert_cases {α : Type*} [DecidableEq α] {a : α} {s σ : Finset α}
    (h : σ ⊆ insert a s) : σ ⊆ s ∨ ∃ τ, τ ⊆ s ∧ σ = insert a τ := by
  by_cases ha : a ∈ σ
  · refine Or.inr ⟨σ.erase a, fun x hx ↦ ?_, (Finset.insert_erase ha).symm⟩
    rcases Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hx)) with rfl | hxs
    · exact False.elim ((Finset.ne_of_mem_erase hx) rfl)
    · exact hxs
  · refine Or.inl fun x hx ↦ ?_
    rcases Finset.mem_insert.mp (h hx) with rfl | hxs
    · exact False.elim (ha hx)
    · exact hxs
private lemma nonempty_subset_pair {α : Type*} [DecidableEq α] {a b : α} {σ : Finset α}
    (h : σ ⊆ {a, b}) (hne : σ.Nonempty) : σ = {a} ∨ σ = {b} ∨ σ = {a, b} := by
  rcases subset_insert_cases h with h₁ | ⟨τ, h₁, rfl⟩ <;>
    rcases Finset.subset_singleton_iff.mp h₁ with rfl | rfl
  · exact False.elim (Finset.not_nonempty_empty hne)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
private lemma twoGenVertex1_sub (j : ℕ) (σ : Finset (StageWord (fun _ ↦ Bool) j (j + 1))) :
    σ ⊆ {twoGenVertex1 j false, twoGenVertex1 j true} := fun v _ ↦ by
  have hv : twoGenVertex1 j (stageWordOneEquiv (fun _ ↦ Bool) j v) = v := by
    rw [twoGenVertex1_def, ← stageWordOneEquiv_symm_apply,
      (stageWordOneEquiv (fun _ ↦ Bool) j).symm_apply_apply]
  cases h : stageWordOneEquiv (fun _ ↦ Bool) j v <;> rw [h] at hv <;> subst hv <;> simp
private lemma twoGenVertex2_cases (j : ℕ) (v : StageWord (fun _ ↦ Bool) j (j + 2)) :
    v = twoGenVertex2 j false false ∨ v = twoGenVertex2 j false true ∨
      v = twoGenVertex2 j true false ∨ v = twoGenVertex2 j true true := by
  have hv := (stageWordTwoEquiv (fun _ ↦ Bool) j).symm_apply_apply v
  rcases h : stageWordTwoEquiv (fun _ ↦ Bool) j v with ⟨b₀, b₁⟩
  rw [h, stageWordTwoEquiv_symm_apply, ← twoGenVertex2_def] at hv
  cases b₀ <;> cases b₁ <;> subst hv <;> simp
private lemma twoGen2_pair_mem {j : ℕ} {a₀ a₁ b₀ b₁ : Bool}
    {x ya yb : Set.Icc (0 : ℝ) 1} (hya : ya ∈ twoGeneratorIFS.shiftedLimitSet (j + 2))
    (hyb : yb ∈ twoGeneratorIFS.shiftedLimitSet (j + 2))
    (hxa : (twoGeneratorMap j a₀ (twoGeneratorMap (j + 1) a₁ ya) : ℝ) = (x : ℝ))
    (hxb : (twoGeneratorMap j b₀ (twoGeneratorMap (j + 1) b₁ yb) : ℝ) = (x : ℝ)) :
    ({twoGenVertex2 j a₀ a₁, twoGenVertex2 j b₀ b₁} : Finset _) ∈
      twoGeneratorIFS.nerveComplex j (j + 2) := by
  rw [twoGeneratorIFS.pair_mem_nerveComplex_iff]
  exact ⟨x, ⟨ya, hya, by rw [stageMap_twoGenVertex2]; exact Subtype.ext hxa⟩,
    ⟨yb, hyb, by rw [stageMap_twoGenVertex2]; exact Subtype.ext hxb⟩⟩

/-- Exact face set of $\mathcal{N}_{0,1} = \{\{a\}, \{b\}, \{a, b\}\}$ for `twoGeneratorIFS`. -/
theorem faces_twoGeneratorIFS_nerveComplex_zero_one :
    (twoGeneratorIFS.nerveComplex 0 1).faces = {{twoGenVertex1 0 false}, {twoGenVertex1 0 true},
      {twoGenVertex1 0 false, twoGenVertex1 0 true}} := by
  have hedge : ({twoGenVertex1 0 false, twoGenVertex1 0 true} : Finset _) ∈
      twoGeneratorIFS.nerveComplex 0 1 := by
    rw [twoGeneratorIFS.pair_mem_nerveComplex_iff]; refine ⟨⟨2 / 7, by norm_num⟩, ?_, ?_⟩
    · rw [NonautonomousIFS.mem_stagePiece_iff, twoGenVertex1_def,
        twoGeneratorIFS.stageMap_stageWordSingle, twoGeneratorIFS_map,
        twoGeneratorIFS_shiftedLimitSet_one]
      refine ⟨⟨2 / 5, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩, Subtype.ext ?_⟩
      rw [coe_twoGeneratorMap_even_false rfl]; norm_num
    · rw [NonautonomousIFS.mem_stagePiece_iff, twoGenVertex1_def,
        twoGeneratorIFS.stageMap_stageWordSingle, twoGeneratorIFS_map,
        twoGeneratorIFS_shiftedLimitSet_one]
      refine ⟨⟨0, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩, Subtype.ext ?_⟩
      rw [coe_twoGeneratorMap_even_true rfl]; norm_num
  ext σ; change σ ∈ twoGeneratorIFS.nerveComplex 0 1 ↔ σ = {twoGenVertex1 0 false} ∨
    σ = {twoGenVertex1 0 true} ∨ σ = {twoGenVertex1 0 false, twoGenVertex1 0 true}
  refine ⟨fun hσ ↦ nonempty_subset_pair (twoGenVertex1_sub 0 σ)
      ((twoGeneratorIFS.nerveComplex 0 1).isRelLowerSet_faces hσ).1, ?_⟩
  rintro (rfl | rfl | rfl)
  all_goals first | exact (twoGeneratorIFS.nerveComplex 0 1).singleton_mem _ | exact hedge

/-- Exact face set of $\mathcal{N}_{1,2} = \{\{a\}, \{b\}\}$ for `twoGeneratorIFS`. -/
theorem faces_twoGeneratorIFS_nerveComplex_one_two :
    (twoGeneratorIFS.nerveComplex 1 2).faces =
      {{twoGenVertex1 1 false}, {twoGenVertex1 1 true}} := by
  have hdisj : ¬ (twoGeneratorIFS.stagePiece 1 2 (twoGenVertex1 1 false) ∩
      twoGeneratorIFS.stagePiece 1 2 (twoGenVertex1 1 true)).Nonempty := by
    rintro ⟨x, ⟨ya, _, hya⟩, ⟨yb, _, hyb⟩⟩
    rw [twoGenVertex1_def, twoGeneratorIFS.stageMap_stageWordSingle,
      twoGeneratorIFS_map] at hya hyb
    have hc1 := congrArg Subtype.val hya.symm; have hc2 := congrArg Subtype.val hyb.symm
    rw [coe_twoGeneratorMap_odd_false rfl] at hc1; rw [coe_twoGeneratorMap_odd_true rfl] at hc2
    linarith [ya.2.2, yb.2.1]
  ext σ; change σ ∈ twoGeneratorIFS.nerveComplex 1 2 ↔
    σ = {twoGenVertex1 1 false} ∨ σ = {twoGenVertex1 1 true}
  refine ⟨fun hσ ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl <;> exact (twoGeneratorIFS.nerveComplex 1 2).singleton_mem _⟩
  rcases nonempty_subset_pair (twoGenVertex1_sub 1 σ)
      ((twoGeneratorIFS.nerveComplex 1 2).isRelLowerSet_faces hσ).1 with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (hdisj ((twoGeneratorIFS.pair_mem_nerveComplex_iff).mp hσ))

/-- Exact face set of $\mathcal{N}_{0,2}$ for `twoGeneratorIFS`. -/
theorem faces_twoGeneratorIFS_nerveComplex_zero_two :
    (twoGeneratorIFS.nerveComplex 0 2).faces =
      {{twoGenVertex2 0 false false}, {twoGenVertex2 0 false true},
        {twoGenVertex2 0 true false}, {twoGenVertex2 0 true true},
        {twoGenVertex2 0 false false, twoGenVertex2 0 true false},
        {twoGenVertex2 0 true false, twoGenVertex2 0 false true},
        {twoGenVertex2 0 false true, twoGenVertex2 0 true true}} := by
  have huniv_pt : ∀ y : Set.Icc (0 : ℝ) 1, y ∈ twoGeneratorIFS.shiftedLimitSet 2 :=
    fun y ↦ by rw [twoGeneratorIFS_shiftedLimitSet_two]; exact Set.mem_univ y
  have he1 := twoGen2_pair_mem (j := 0) (x := ⟨2 / 7, by norm_num⟩)
    (huniv_pt ⟨1, by norm_num⟩) (huniv_pt ⟨0, by norm_num⟩)
    (by rw [coe_twoGeneratorMap_even_false rfl, coe_twoGeneratorMap_odd_false rfl]; norm_num)
    (by rw [coe_twoGeneratorMap_even_true rfl, coe_twoGeneratorMap_odd_false rfl]; norm_num)
  have he2 := twoGen2_pair_mem (j := 0) (x := ⟨3 / 7, by norm_num⟩)
    (huniv_pt ⟨1 / 2, by norm_num⟩) (huniv_pt ⟨0, by norm_num⟩)
    (by rw [coe_twoGeneratorMap_even_true rfl, coe_twoGeneratorMap_odd_false rfl]; norm_num)
    (by rw [coe_twoGeneratorMap_even_false rfl, coe_twoGeneratorMap_odd_true rfl]; norm_num)
  have he3 := twoGen2_pair_mem (j := 0) (x := ⟨5 / 7, by norm_num⟩)
    (huniv_pt ⟨1, by norm_num⟩) (huniv_pt ⟨0, by norm_num⟩)
    (by rw [coe_twoGeneratorMap_even_false rfl, coe_twoGeneratorMap_odd_true rfl]; norm_num)
    (by rw [coe_twoGeneratorMap_even_true rfl, coe_twoGeneratorMap_odd_true rfl]; norm_num)
  have hb00 : ∀ x ∈ twoGeneratorIFS.stagePiece 0 2 (twoGenVertex2 0 false false),
      (x : ℝ) ≤ 2 / 7 := by
    rintro x ⟨y, _, rfl⟩; rw [stageMap_twoGenVertex2]; dsimp only [Function.comp_apply]
    rw [coe_twoGeneratorMap_even_false rfl, coe_twoGeneratorMap_odd_false rfl]; linarith [y.2.2]
  have hb01 : ∀ x ∈ twoGeneratorIFS.stagePiece 0 2 (twoGenVertex2 0 false true),
      3 / 7 ≤ (x : ℝ) := by
    rintro x ⟨y, _, rfl⟩; rw [stageMap_twoGenVertex2]; dsimp only [Function.comp_apply]
    rw [coe_twoGeneratorMap_even_false rfl, coe_twoGeneratorMap_odd_true rfl]; linarith [y.2.1]
  have hb10 : ∀ x ∈ twoGeneratorIFS.stagePiece 0 2 (twoGenVertex2 0 true false),
      (x : ℝ) ≤ 4 / 7 := by
    rintro x ⟨y, _, rfl⟩; rw [stageMap_twoGenVertex2]; dsimp only [Function.comp_apply]
    rw [coe_twoGeneratorMap_even_true rfl, coe_twoGeneratorMap_odd_false rfl]; linarith [y.2.2]
  have hb11 : ∀ x ∈ twoGeneratorIFS.stagePiece 0 2 (twoGenVertex2 0 true true),
      5 / 7 ≤ (x : ℝ) := by
    rintro x ⟨y, _, rfl⟩; rw [stageMap_twoGenVertex2]; dsimp only [Function.comp_apply]
    rw [coe_twoGeneratorMap_even_true rfl, coe_twoGeneratorMap_odd_true rfl]; linarith [y.2.1]
  ext σ; change σ ∈ twoGeneratorIFS.nerveComplex 0 2 ↔
    σ = {twoGenVertex2 0 false false} ∨ σ = {twoGenVertex2 0 false true} ∨
      σ = {twoGenVertex2 0 true false} ∨ σ = {twoGenVertex2 0 true true} ∨
      σ = {twoGenVertex2 0 false false, twoGenVertex2 0 true false} ∨
      σ = {twoGenVertex2 0 true false, twoGenVertex2 0 false true} ∨
      σ = {twoGenVertex2 0 false true, twoGenVertex2 0 true true}
  refine ⟨fun hσ ↦ ?_, ?_⟩
  · rcases (twoGeneratorIFS.mem_nerveComplex_iff).mp hσ with ⟨hne, x, hx⟩
    have hmem : ∀ v ∈ σ, x ∈ twoGeneratorIFS.stagePiece 0 2 v :=
      fun v hv ↦ Set.mem_iInter₂.mp hx v hv
    by_cases h00 : twoGenVertex2 0 false false ∈ σ
    · have hsub : σ ⊆ {twoGenVertex2 0 false false, twoGenVertex2 0 true false} := fun w hw ↦ by
        rcases twoGenVertex2_cases 0 w with rfl | rfl | rfl | rfl
        · simp
        · linarith [hb00 x (hmem _ h00), hb01 x (hmem _ hw)]
        · simp
        · linarith [hb00 x (hmem _ h00), hb11 x (hmem _ hw)]
      rcases nonempty_subset_pair hsub hne with rfl | rfl | rfl <;> tauto
    · by_cases h11 : twoGenVertex2 0 true true ∈ σ
      · have hsub : σ ⊆ {twoGenVertex2 0 false true, twoGenVertex2 0 true true} := fun w hw ↦ by
          rcases twoGenVertex2_cases 0 w with rfl | rfl | rfl | rfl
          · exact False.elim (h00 hw)
          · simp
          · linarith [hb10 x (hmem _ hw), hb11 x (hmem _ h11)]
          · simp
        rcases nonempty_subset_pair hsub hne with rfl | rfl | rfl <;> tauto
      · have hsub : σ ⊆ {twoGenVertex2 0 true false, twoGenVertex2 0 false true} := fun w hw ↦ by
          rcases twoGenVertex2_cases 0 w with rfl | rfl | rfl | rfl
          · exact False.elim (h00 hw)
          · simp
          · simp
          · exact False.elim (h11 hw)
        rcases nonempty_subset_pair hsub hne with rfl | rfl | rfl <;> tauto
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first | exact (twoGeneratorIFS.nerveComplex 0 2).singleton_mem _ | assumption

/-- Exact face set of $\mathcal{N}_{1,3}$ for `twoGeneratorIFS`. -/
theorem faces_twoGeneratorIFS_nerveComplex_one_three :
    (twoGeneratorIFS.nerveComplex 1 3).faces =
      {{twoGenVertex2 1 false false}, {twoGenVertex2 1 false true},
        {twoGenVertex2 1 true false}, {twoGenVertex2 1 true true},
        {twoGenVertex2 1 false false, twoGenVertex2 1 false true},
        {twoGenVertex2 1 true false, twoGenVertex2 1 true true}} := by
  have hJ3 := twoGeneratorIFS_shiftedLimitSet_of_odd (j := 3) ⟨1, rfl⟩
  have hy_tf : (⟨2 / 5, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈
      twoGeneratorIFS.shiftedLimitSet 3 := by rw [hJ3]; exact Or.inl ⟨by norm_num, by norm_num⟩
  have hy_z : (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈
      twoGeneratorIFS.shiftedLimitSet 3 := by rw [hJ3]; exact Or.inl ⟨by norm_num, by norm_num⟩
  have he_a := twoGen2_pair_mem (j := 1) (x := ⟨4 / 35, by norm_num⟩) hy_tf hy_z
    (by rw [coe_twoGeneratorMap_odd_false rfl, coe_twoGeneratorMap_even_false rfl]; norm_num)
    (by rw [coe_twoGeneratorMap_odd_false rfl, coe_twoGeneratorMap_even_true rfl]; norm_num)
  have he_b := twoGen2_pair_mem (j := 1) (x := ⟨5 / 7, by norm_num⟩) hy_tf hy_z
    (by rw [coe_twoGeneratorMap_odd_true rfl, coe_twoGeneratorMap_even_false rfl]; norm_num)
    (by rw [coe_twoGeneratorMap_odd_true rfl, coe_twoGeneratorMap_even_true rfl]; norm_num)
  have hlo : ∀ (b : Bool) (x : Set.Icc (0 : ℝ) 1),
      x ∈ twoGeneratorIFS.stagePiece 1 3 (twoGenVertex2 1 false b) → (x : ℝ) ≤ 2 / 5 := by
    rintro b x ⟨y, _, rfl⟩; rw [stageMap_twoGenVertex2]; dsimp only [Function.comp_apply]
    rw [coe_twoGeneratorMap_odd_false rfl]; linarith [(twoGeneratorMap 2 b y).2.2]
  have hhi : ∀ (b : Bool) (x : Set.Icc (0 : ℝ) 1),
      x ∈ twoGeneratorIFS.stagePiece 1 3 (twoGenVertex2 1 true b) → 3 / 5 ≤ (x : ℝ) := by
    rintro b x ⟨y, _, rfl⟩; rw [stageMap_twoGenVertex2]; dsimp only [Function.comp_apply]
    rw [coe_twoGeneratorMap_odd_true rfl]; linarith [(twoGeneratorMap 2 b y).2.1]
  ext σ; change σ ∈ twoGeneratorIFS.nerveComplex 1 3 ↔
    σ = {twoGenVertex2 1 false false} ∨ σ = {twoGenVertex2 1 false true} ∨
      σ = {twoGenVertex2 1 true false} ∨ σ = {twoGenVertex2 1 true true} ∨
      σ = {twoGenVertex2 1 false false, twoGenVertex2 1 false true} ∨
      σ = {twoGenVertex2 1 true false, twoGenVertex2 1 true true}
  refine ⟨fun hσ ↦ ?_, ?_⟩
  · rcases (twoGeneratorIFS.mem_nerveComplex_iff).mp hσ with ⟨hne, x, hx⟩
    have hmem : ∀ v ∈ σ, x ∈ twoGeneratorIFS.stagePiece 1 3 v :=
      fun v hv ↦ Set.mem_iInter₂.mp hx v hv
    by_cases hx_half : (x : ℝ) ≤ 1 / 2
    · have hsub : σ ⊆ {twoGenVertex2 1 false false, twoGenVertex2 1 false true} := fun w hw ↦ by
        rcases twoGenVertex2_cases 1 w with rfl | rfl | rfl | rfl
        · simp
        · simp
        · linarith [hhi false x (hmem _ hw)]
        · linarith [hhi true x (hmem _ hw)]
      rcases nonempty_subset_pair hsub hne with rfl | rfl | rfl <;> tauto
    · have hsub : σ ⊆ {twoGenVertex2 1 true false, twoGenVertex2 1 true true} := fun w hw ↦ by
        rcases twoGenVertex2_cases 1 w with rfl | rfl | rfl | rfl
        · linarith [hlo false x (hmem _ hw)]
        · linarith [hlo true x (hmem _ hw)]
        · simp
        · simp
      rcases nonempty_subset_pair hsub hne with rfl | rfl | rfl <;> tauto
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals first | exact (twoGeneratorIFS.nerveComplex 1 3).singleton_mem _ | assumption

end Papers.arxiv_2510_23255
