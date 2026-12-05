module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai,
   Yu-Liang Wu, "Projected Spread Models", arXiv:2501.01091, https://arxiv.org/abs/2501.01091.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01091.Examples
public import Papers.arxiv_2501_01091.Topological

/-!
# Higher-Order Topological Spread Models and Block-Code Spread Rates

This module formalizes the higher-order topological projected spread-rate theory from Sections
2.2–2.4 of *Projected Spread Models* (`arXiv:2501.01091v1`) under standard Lean axioms, together
with end-to-end instantiations of the `(m, k) = (1, 1)` and `(m, k) = (2, 0)` `TreePattern` models
from Subsections 4.1.2 and 4.1.3.

## Main declarations

* `iterXiMatrix`, `patternOfRoot`, `rootEquivIterAlphabet`, `card_eq_card_inducedIterAlphabet`,
  `reindex_xiMatrix_eq_iterXiMatrix`, `isPrimitive_iterXiMatrix_of_isPrimitive`,
  `hasProjectedKSpreadRate_oneSpread_kBlock`: `1`-spread models with `k`-block codes
  (`\label{Lma: 1}`, `\label{Thm: 4}`).
* `TreePattern.liftMOne`, `inducedMOneSpread`, `mSpreadXiMatrix`, `isSpreadModel_inducedMOneSpread`,
  `prefixInjective_and_existsUnique_of_isPrimitive_mSpreadXiMatrix`, `hasSpreadRate_mSpread`,
  `hasProjectedSpreadRate_mSpread_zeroBlock`: `m`-spread models with `0`-block codes
  (`\label{Thm: 1}`, `\label{Thm: 3}`).
* `hasProjectedKSpreadRate_mSpread_eq`, `hasProjectedKSpreadRate_succSpread_eq`,
  `hasProjectedKSpreadRate_mSpread_lt`, `hasProjectedKSpreadRate_mSpread_gt`: general `(m, k)`
  regimes `m - 1 = k` (`\label{Thm: 2.4-1}`), `m - 1 < k` (§2.4.2), and `m - 1 > k` (§2.4.3).
* `witnessS412`, `witnessS412Code`, `witnessS412_xiMatrix_eq`, `witnessS412_iterXiMatrix_eq`,
  `witnessS412_hasProjectedKSpreadRate`, `witnessS413`, `witnessS413Equiv`,
  `witnessS413_mSpreadXiMatrix_eq`, `witnessS413_hasSpreadRate_0`, `witnessS413_hasSpreadRate_1`,
  `witnessS413_hasProjectedSpreadRate`: worked `(1, 1)` and `(2, 0)` models (§4.1.2–4.1.3).

## Source correspondence and errata

Corresponds to `main.tex` (`arXiv:2501.01091v1`, lines 348–703 and
1265–1360). See `README.md#formalization-notes` and `Papers/arxiv-2501.01091/Errata.lean`.
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2501_01091

/-! ### `1`-spread models and `k`-block codes -/

section OneSpreadKBlock

private lemma inducedInf_eq_map {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (g : FreeMonoid (Fin d)) :
    inducedInf S p g = (inducedWalk S p g).map TreePattern.root := rfl

private lemma kBlockMap_eq_dite {d k : ℕ} {B A : Type*} (Φk : TreePattern d k B → A)
    (τ : FreeMonoid (Fin d) → Option B)
    (hclosed : ∀ u i, (τ (u * FreeMonoid.of i)).isSome → (τ u).isSome) (g : FreeMonoid (Fin d)) :
    kBlockMap Φk τ hclosed g =
      if hh : (τ g).isSome then some (Φk (infSubpattern τ hclosed g hh k)) else none := rfl

private lemma spreadRateRatio_eq {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) (p : TreePattern d m B) (a : B) (k : ℕ → ℕ) (n : ℕ) :
    spreadRateRatio S p a k n =
      (occCount (inducedInf S p) (deltaAnnulus d (partialSum k n) (partialSum k (n + 1))) a : ℝ) /
        (suppOn (inducedInf S p) (deltaAnnulus d (partialSum k n) (partialSum k (n + 1)))).card :=
  rfl

private lemma projectedSpreadRateRatio_eq {d m : ℕ} {B A : Type*} [DecidableEq A]
    (S : Finset (TreePattern d m B)) (Φ : B → A) (p : TreePattern d m B) (a : A)
    (k : ℕ → ℕ) (n : ℕ) : projectedSpreadRateRatio S Φ p a k n =
      (occCount (projectedTree Φ (inducedInf S p))
          (deltaAnnulus d (partialSum k n) (partialSum k (n + 1))) a : ℝ) /
        (suppOn (projectedTree Φ (inducedInf S p))
          (deltaAnnulus d (partialSum k n) (partialSum k (n + 1)))).card := rfl

private lemma projectedKSpreadRateRatio_eq {d m k : ℕ} {B A : Type*} [DecidableEq A]
    (S : Finset (TreePattern d m B)) (Φk : TreePattern d k B → A) (p : TreePattern d m B)
    (a : A) (kseq : ℕ → ℕ) (n : ℕ) : projectedKSpreadRateRatio S Φk p a kseq n =
      (occCount (kBlockMap Φk (inducedInf S p) (inducedInf_prefix_closed S p))
          (deltaAnnulus d (partialSum kseq n) (partialSum kseq (n + 1))) a : ℝ) /
        (suppOn (kBlockMap Φk (inducedInf S p) (inducedInf_prefix_closed S p))
          (deltaAnnulus d (partialSum kseq n) (partialSum kseq (n + 1)))).card := rfl

/-- Subtype-indexed `\xi`-matrix `M^{[k+1]}` of `S^{[k+1]}` over `inducedIterAlphabet S k`. -/
def iterXiMatrix {d m : ℕ} {B : Type*} [DecidableEq B] (S : Finset (TreePattern d m B)) (k : ℕ) :
    Matrix ↥(inducedIterAlphabet S k) ↥(inducedIterAlphabet S k) ℝ :=
  Matrix.of fun x y ↦ xiMatrix (inducedOneSpread S k) x.1 y.1

/-- Definitional unfolding of `iterXiMatrix` as an entrywise matrix over `inducedIterAlphabet`. -/
theorem iterXiMatrix_def {d m : ℕ} {B : Type*} [DecidableEq B] (S : Finset (TreePattern d m B))
    (k : ℕ) : iterXiMatrix S k = Matrix.of fun x y ↦ xiMatrix (inducedOneSpread S k) x.1 y.1 := by
  rfl

/-- Entrywise evaluation of `iterXiMatrix`. -/
@[simp] theorem iterXiMatrix_apply {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) (k : ℕ) (x y : ↥(inducedIterAlphabet S k)) :
    iterXiMatrix S k x y = xiMatrix (inducedOneSpread S k) x.1 y.1 := by rfl

/-- Unique pattern in `S` having root `b` when `RootBijective S` holds. -/
def patternOfRoot {d m : ℕ} {B : Type*} {S : Finset (TreePattern d m B)}
    (hBij : RootBijective S) (b : B) : TreePattern d m B := Classical.choose (hBij b).exists

/-- For every `b : B`, `patternOfRoot hBij b` belongs to `S`. -/
theorem patternOfRoot_mem {d m : ℕ} {B : Type*} {S : Finset (TreePattern d m B)}
    (hBij : RootBijective S) (b : B) : patternOfRoot hBij b ∈ S := by
  exact (Classical.choose_spec (hBij b).exists).1

/-- The root of `patternOfRoot hBij b` equals `b`. -/
@[simp] theorem patternOfRoot_root {d m : ℕ} {B : Type*} {S : Finset (TreePattern d m B)}
    (hBij : RootBijective S) (b : B) : (patternOfRoot hBij b).root = b := by
  exact (Classical.choose_spec (hBij b).exists).2

/-- Any `p ∈ S` with `p.root = b` equals `patternOfRoot hBij b`. -/
theorem patternOfRoot_eq_of_mem {d m : ℕ} {B : Type*} {S : Finset (TreePattern d m B)}
    (hBij : RootBijective S) {p : TreePattern d m B} (hp : p ∈ S) {b : B} (hb : p.root = b) :
    patternOfRoot hBij b = p := by
  exact (hBij b).unique ⟨patternOfRoot_mem hBij b, patternOfRoot_root hBij b⟩ ⟨hp, hb⟩

/-- Canonical root bijection `B ≃ ↥(inducedIterAlphabet S k)` sending `b` to `\tau_p^k` for the
unique `p ∈ S` with `p.root = b`. -/
def rootEquivIterAlphabet {d m : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hBij : RootBijective S) (k : ℕ) :
    B ≃ ↥(inducedIterAlphabet S k) where
  toFun b := ⟨inducedIter S (patternOfRoot hBij b) k,
    Finset.mem_image_of_mem _ (patternOfRoot_mem hBij b)⟩
  invFun x := x.1.root
  left_inv b := by simp
  right_inv x := by
    rcases Finset.mem_image.mp x.2 with ⟨p, hpS, hx⟩
    ext1; dsimp only
    rw [patternOfRoot_eq_of_mem hBij hpS (by rw [← hx, inducedIter_root]), hx]

/-- The inverse of `rootEquivIterAlphabet` returns the root symbol of an iterated pattern. -/
@[simp] theorem rootEquivIterAlphabet_symm_apply {d m : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hBij : RootBijective S) (k : ℕ)
    (x : ↥(inducedIterAlphabet S k)) :
    (rootEquivIterAlphabet hBij k).symm x = x.1.root := by rfl

/-- The root of `(rootEquivIterAlphabet hBij k b).1` equals `b`. -/
@[simp] theorem rootEquivIterAlphabet_root {d m : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hBij : RootBijective S) (k : ℕ) (b : B) :
    ((rootEquivIterAlphabet hBij k b).1).root = b := by simp [rootEquivIterAlphabet]

/-- For any root-bijective spread model `S` over `B`, `|B| = |B^{[k]}|`. -/
theorem card_eq_card_inducedIterAlphabet {d m : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hBij : RootBijective S) (k : ℕ) :
    Fintype.card B = (inducedIterAlphabet S k).card := by
  rw [Fintype.card_congr (rootEquivIterAlphabet hBij k), Fintype.card_coe]

/-- Reindexing `xiMatrix S` along `rootEquivIterAlphabet hBij k` yields `iterXiMatrix S k`. -/
theorem reindex_xiMatrix_eq_iterXiMatrix {d : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d 1 B)} (hS : IsSpreadModel 1 S) (hBij : RootBijective S) (k : ℕ) :
    Matrix.reindex (rootEquivIterAlphabet hBij k) (rootEquivIterAlphabet hBij k) (xiMatrix S) =
      iterXiMatrix S k := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, rootEquivIterAlphabet_symm_apply,
    iterXiMatrix_apply]
  rcases Finset.mem_image.mp x.2 with ⟨p, hpS, hpx⟩
  rcases Finset.mem_image.mp y.2 with ⟨q, hqS, hqy⟩
  rw [← hpx, ← hqy, inducedIter_root, inducedIter_root]
  exact (xiMatrix_inducedOneSpread_eq hS hBij.rootInjective hpS hqS k).symm

/-- Primitivity of `xiMatrix S` implies primitivity of `iterXiMatrix S k`. -/
theorem isPrimitive_iterXiMatrix_of_isPrimitive {d : ℕ} {B : Type*}
    [Fintype B] [DecidableEq B] [Nonempty B] {S : Finset (TreePattern d 1 B)}
    (hS : IsSpreadModel 1 S) (hprim : (xiMatrix S).IsPrimitive) (k : ℕ) :
    (iterXiMatrix S k).IsPrimitive := by
  have hBij := hS.rootBijective_of_isPrimitive hprim
  rw [← reindex_xiMatrix_eq_iterXiMatrix hS hBij k]
  exact (isPrimitive_reindex_iff (rootEquivIterAlphabet hBij k) (xiMatrix S)).mpr hprim

private lemma liftOne_inducedIter_isSome_iff {d m : ℕ} {B : Type*}
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S) {p : TreePattern d m B}
    (hp : p ∈ S) (k : ℕ) (i : Fin d) :
    ((inducedIter S p (k + 1)).liftOne.label (FreeMonoid.of i)).isSome ↔
      (p.label (FreeMonoid.of i)).isSome := by
  rw [TreePattern.liftOne_of_isSome, inducedIter_label]
  split_ifs with hlen
  · rw [inducedInf_eq_label_of_le hS hp (by rw [wordLen_of]; exact hS.1)]
  · simp at hlen

private lemma liftOne_inducedIter_of_step {d m : ℕ} {B : Type*}
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S) {p q : TreePattern d m B}
    (hp : p ∈ S) (k : ℕ) (i : Fin d) (hstep : inducedStep S p i = some q) :
    (inducedIter S p (k + 1)).liftOne.label (FreeMonoid.of i) = some (inducedIter S q k) := by
  obtain ⟨_, hi, _⟩ := (inducedStep_eq_some_iff hS hp i).mp hstep
  have hi_iter : ((inducedIter S p (k + 1)).label (FreeMonoid.of i)).isSome := by
    rw [inducedIter_label]; split_ifs with hlen
    · rwa [inducedInf_eq_label_of_le hS hp (by rw [wordLen_of]; exact hS.1)]
    · simp at hlen
  change (TreePattern.ofChildren _ _).label (FreeMonoid.of i) = _
  simp only [TreePattern.ofChildren_of, hi_iter, ↓reduceDIte, Option.some.injEq]
  refine TreePattern.ext (funext fun u ↦ ?_)
  have hwu : wordLen (FreeMonoid.of i * u) ≤ k + 1 ↔ wordLen u ≤ k := by
    rw [wordLen_mul, wordLen_of]; omega
  simp only [TreePattern.subpattern_label, inducedIter_label, hwu]
  split_ifs
  · rw [inducedInf_of_mul, hstep]; rfl
  · rfl

private lemma inducedOneSpread_root_and_child_mem {d m : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S) (k : ℕ) :
    (∀ p' ∈ inducedOneSpread S k, p'.root ∈ inducedIterAlphabet S k) ∧
      (∀ p' ∈ inducedOneSpread S k, ∀ i : Fin d, ∀ c : TreePattern d k B,
        p'.label (FreeMonoid.of i) = some c → c ∈ inducedIterAlphabet S k) := by
  refine ⟨fun p' hp' ↦ ?_, fun p' hp' i c hc ↦ ?_⟩
  · rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
    rw [TreePattern.liftOne_root, inducedIter_truncate S p (Nat.le_succ k)]
    exact Finset.mem_image_of_mem _ hpS
  · rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
    have hi := (liftOne_inducedIter_isSome_iff hS hpS k i).mp (by rw [hc]; rfl)
    obtain ⟨q, ⟨hqS, hqtr⟩, _⟩ := hS.2 p hpS i hi
    have hstep := (inducedStep_eq_some_iff hS hpS i).mpr ⟨hqS, hi, hqtr⟩
    rw [Option.some.inj (hc.symm.trans (liftOne_inducedIter_of_step hS hpS k i hstep))]
    exact Finset.mem_image_of_mem _ hqS

/-- Projected `k`-block spread rate formula for a primitive `1`-spread model `S`, proving:
1. `HasProjectedKSpreadRate S Φk p a kseq` equals `∑_{Φk c = a} w_iter c`;
2. each summand `w_iter c` is `HasSpreadRate` in `inducedOneSpread S k` and their sum is
   `HasProjectedSpreadRate` of `(inducedOneSpread S k, Φk)`;
3. the sum equals `∑_{c ∈ Γ_a^k} w c` over the base Perron eigenvector `w` of `xiMatrix S`. -/
theorem hasProjectedKSpreadRate_oneSpread_kBlock {d k : ℕ} {B A : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq A]
    {S : Finset (TreePattern d 1 B)} (hS : IsSpreadModel 1 S)
    (hprim : (xiMatrix S).IsPrimitive) {w : B → ℝ}
    (hw_pos : ∀ b, 0 < w b) (hw_sum : ∑ b, w b = 1)
    (hw_eig : w ᵥ* xiMatrix S = (xiMatrix S).perronRoot • w)
    {w_iter : ↥(inducedIterAlphabet S k) → ℝ}
    (hwi_pos : ∀ x, 0 < w_iter x) (hwi_sum : ∑ x, w_iter x = 1)
    (hwi_eig : w_iter ᵥ* iterXiMatrix S k = (iterXiMatrix S k).perronRoot • w_iter)
    (Φk : TreePattern d k B → A) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq)
    {p : TreePattern d 1 B} (hp : p ∈ S) (a : A) :
    HasProjectedKSpreadRate S Φk p a kseq
        (∑ c ∈ Finset.univ.filter (fun c : ↥(inducedIterAlphabet S k) ↦ Φk c.1 = a), w_iter c) ∧
      ((∀ c : ↥(inducedIterAlphabet S k),
          HasSpreadRate (inducedOneSpread S k) ((inducedIter S p (k + 1)).liftOne) c.1 kseq
            (w_iter c)) ∧
        HasProjectedSpreadRate (inducedOneSpread S k) Φk ((inducedIter S p (k + 1)).liftOne) a kseq
          (∑ c ∈ Finset.univ.filter (fun c : ↥(inducedIterAlphabet S k) ↦ Φk c.1 = a),
            w_iter c)) ∧
      (∑ c ∈ Finset.univ.filter (fun c : ↥(inducedIterAlphabet S k) ↦ Φk c.1 = a), w_iter c) =
        ∑ c ∈ Finset.univ.filter (fun c : B ↦ ∃ q ∈ S, q.root = c ∧ Φk (inducedIter S q k) = a),
          w c := by
  let _ : Nonempty B := ⟨p.root⟩
  have hBij := hS.rootBijective_of_isPrimitive hprim
  have hInj := hBij.rootInjective
  let e := rootEquivIterAlphabet hBij k
  let _ : Nonempty ↥(inducedIterAlphabet S k) := Nonempty.map e ‹Nonempty B›
  have hprim_iter := isPrimitive_iterXiMatrix_of_isPrimitive hS hprim k
  obtain ⟨_, hw'_pos, hw'_sum, hw'_eig⟩ := perronRoot_and_vec_reindex e hprim hw_pos hw_sum hw_eig
  rw [reindex_xiMatrix_eq_iterXiMatrix hS hBij k] at hw'_eig
  have hwi_eq := eq_of_perronLeftVec hprim_iter hwi_pos hwi_sum hwi_eig hw'_pos hw'_sum hw'_eig
  have hsum_eq :
      (∑ c ∈ Finset.univ.filter (fun c : ↥(inducedIterAlphabet S k) ↦ Φk c.1 = a), w_iter c) =
        ∑ c ∈ Finset.univ.filter (fun c : B ↦ ∃ q ∈ S, q.root = c ∧ Φk (inducedIter S q k) = a),
          w c := by
    rw [hwi_eq, Finset.sum_filter, Finset.sum_filter, ← e.sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hiff : Φk (e b).1 = a ↔ ∃ q ∈ S, q.root = b ∧ Φk (inducedIter S q k) = a :=
      ⟨fun hb ↦ ⟨patternOfRoot hBij b, patternOfRoot_mem hBij b, patternOfRoot_root hBij b, hb⟩,
        fun ⟨q, hqS, hqr, hqa⟩ ↦ by
          simpa [e, rootEquivIterAlphabet, patternOfRoot_eq_of_mem hBij hqS hqr] using hqa⟩
    simp [hiff]
  obtain ⟨hroot, hchild⟩ := inducedOneSpread_root_and_child_mem hS k
  have hp_one : (inducedIter S p (k + 1)).liftOne ∈ inducedOneSpread S k :=
    Finset.mem_image_of_mem _ hp
  have h1 := isSpreadModel_inducedOneSpread hS hInj k
  have hrate_each := hasSpreadRate_of_isPrimitive_finset h1 hroot hchild hprim_iter hwi_pos
    hwi_sum hwi_eig hk hp_one
  have hproj_one := hasProjectedSpreadRate_of_isPrimitive_finset h1 hroot hchild hprim_iter
    hwi_pos hwi_sum hwi_eig Φk hk hp_one a
  refine ⟨hproj_one.congr fun n ↦ ?_, ⟨hrate_each, hproj_one⟩, hsum_eq⟩
  have hfun := funext (kBlockMap_eq_projectedTree_of_inducedInf_eq
    (inducedInf_inducedOneSpread hS hInj hp k) Φk)
  rw [projectedKSpreadRateRatio_eq, projectedSpreadRateRatio_eq, hfun]

end OneSpreadKBlock

/-! ### `m`-spread models and `0`-block codes -/

section MSpreadZeroBlock

/-- Lift an `m`-pattern `p` directly to a `1`-pattern over `(m - 1)`-patterns (`p.truncate (m - 1)`
at the root and `p.subpattern (FreeMonoid.of i) _ (m - 1)` at supported children). -/
def TreePattern.liftMOne {d m : ℕ} {B : Type*} (p : TreePattern d m B) :
    TreePattern d 1 (TreePattern d (m - 1) B) :=
  TreePattern.ofChildren (p.truncate (m - 1)) fun i ↦
    if hi : (p.label (FreeMonoid.of i)).isSome then some (p.subpattern (FreeMonoid.of i) hi (m - 1))
    else none

/-- The root of `p.liftMOne` is `p.truncate (m - 1)`. -/
@[simp] theorem TreePattern.liftMOne_root {d m : ℕ} {B : Type*} (p : TreePattern d m B) :
    p.liftMOne.root = p.truncate (m - 1) := by
  change (TreePattern.ofChildren (p.truncate (m - 1)) _).root = _; simp

/-- Child label of `p.liftMOne` at generator `i`. -/
@[simp] theorem TreePattern.liftMOne_of {d m : ℕ} {B : Type*} (p : TreePattern d m B)
    (i : Fin d) : p.liftMOne.label (FreeMonoid.of i) =
      if hi : (p.label (FreeMonoid.of i)).isSome then
        some (p.subpattern (FreeMonoid.of i) hi (m - 1)) else none := by
  change (TreePattern.ofChildren (p.truncate (m - 1)) _).label (FreeMonoid.of i) = _; simp

/-- When `1 ≤ m`, `TreePattern.liftMOne` is injective on `m`-patterns. -/
theorem TreePattern.liftMOne_injective {d m : ℕ} {B : Type*} (hm : 1 ≤ m) :
    Function.Injective (TreePattern.liftMOne (d := d) (m := m) (B := B)) := by
  intro p q hpq
  have hroot : p.truncate (m - 1) = q.truncate (m - 1) := by
    simpa using congrArg TreePattern.root hpq
  refine TreePattern.ext_deltaLe fun g hg ↦ ?_
  have hglen : wordLen g ≤ m := mem_deltaLe.mp hg
  cases hgl : g.toList with
  | nil => rw [FreeMonoid.ext_iff.mpr hgl]; simpa using congrArg (fun t ↦ t.label 1) hroot
  | cons i l =>
    have hgmul : g = FreeMonoid.of i * FreeMonoid.ofList l := by
      rw [← FreeMonoid.ofList_cons, ← hgl, FreeMonoid.ofList_toList]
    have hllen : wordLen (FreeMonoid.ofList l) ≤ m - 1 := by
      rw [hgmul, wordLen_mul, wordLen_of] at hglen; omega
    have hchild := congrArg (fun t ↦ t.label (FreeMonoid.of i)) hpq
    simp only [TreePattern.liftMOne_of] at hchild
    by_cases hip : (p.label (FreeMonoid.of i)).isSome <;>
      by_cases hiq : (q.label (FreeMonoid.of i)).isSome
    · simp only [hip, hiq, ↓reduceDIte, Option.some.injEq] at hchild
      have hsub := congrArg (fun t ↦ t.label (FreeMonoid.ofList l)) hchild
      rw [TreePattern.subpattern_label, TreePattern.subpattern_label,
        ite_eq_left_iff.mpr fun h ↦ absurd hllen h,
        ite_eq_left_iff.mpr fun h ↦ absurd hllen h] at hsub
      rwa [hgmul]
    · simp [hip, hiq] at hchild
    · simp [hip, hiq] at hchild
    · have no_ext : ∀ (r : TreePattern d m B), ¬ (r.label (FreeMonoid.of i)).isSome →
          r.label (FreeMonoid.of i * FreeMonoid.ofList l) = none := fun r hno ↦ by
        cases hrl : r.label (FreeMonoid.of i * FreeMonoid.ofList l) with
        | none => rfl
        | some _ =>
          have hcl := SymbolicDynamics.FullShift.isPrefixClosed_iff.mp r.isPrefixClosed_support
          exact absurd (TreePattern.mem_support.mp
            (hcl (TreePattern.mem_support.mpr (by rw [hrl]; rfl)) rfl)) hno
      rw [hgmul, no_ext p hip, no_ext q hiq]

/-- Induced `1`-spread model `S^{[m]}` over `TreePattern d (m - 1) B` obtained by lifting each
`p ∈ S` via `TreePattern.liftMOne`. -/
def inducedMOneSpread {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) : Finset (TreePattern d 1 (TreePattern d (m - 1) B)) :=
  S.image TreePattern.liftMOne

/-- Definitional unfolding of `inducedMOneSpread` as the image of `TreePattern.liftMOne`. -/
theorem inducedMOneSpread_def {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) : inducedMOneSpread S = S.image TreePattern.liftMOne := by rfl

/-- Subtype-indexed `\xi`-matrix of `inducedMOneSpread S` on `↥(inducedLowerAlphabet S (m - 1))`. -/
def mSpreadXiMatrix {d m : ℕ} {B : Type*} [DecidableEq B] (S : Finset (TreePattern d m B)) :
    Matrix ↥(inducedLowerAlphabet S (m - 1)) ↥(inducedLowerAlphabet S (m - 1)) ℝ :=
  Matrix.of fun x y ↦ xiMatrix (inducedMOneSpread S) x.1 y.1

/-- Definitional unfolding of `mSpreadXiMatrix` over `inducedLowerAlphabet S (m - 1)`. -/
theorem mSpreadXiMatrix_def {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) :
    mSpreadXiMatrix S = Matrix.of fun x y ↦ xiMatrix (inducedMOneSpread S) x.1 y.1 := by rfl

/-- Entrywise evaluation of `mSpreadXiMatrix`. -/
@[simp] theorem mSpreadXiMatrix_apply {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) (x y : ↥(inducedLowerAlphabet S (m - 1))) :
    mSpreadXiMatrix S x y = xiMatrix (inducedMOneSpread S) x.1 y.1 := by rfl

private lemma inducedLowerAlphabet_eq {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) (k : ℕ) :
    inducedLowerAlphabet S k =
      S.biUnion fun p ↦ (deltaLe d (m - k)).image fun g ↦
        if hh : (p.label g).isSome then p.subpattern g hh k else p.truncate k := rfl

private lemma truncate_mem_inducedLowerAlphabet {d m : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} {p : TreePattern d m B} (hp : p ∈ S) (k : ℕ) :
    p.truncate k ∈ inducedLowerAlphabet S k := by
  rw [inducedLowerAlphabet_eq]
  exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨1, one_mem_deltaLe d (m - k), by simp⟩⟩

private lemma inducedMOneSpread_root_and_child_mem {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) :
    (∀ p' ∈ inducedMOneSpread S, p'.root ∈ inducedLowerAlphabet S (m - 1)) ∧
      (∀ p' ∈ inducedMOneSpread S, ∀ i : Fin d, ∀ c : TreePattern d (m - 1) B,
        p'.label (FreeMonoid.of i) = some c → c ∈ inducedLowerAlphabet S (m - 1)) := by
  refine ⟨fun p' hp' ↦ ?_, fun p' hp' i c hc ↦ ?_⟩
  · rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
    simpa using truncate_mem_inducedLowerAlphabet hpS (m - 1)
  · rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
    rw [TreePattern.liftMOne_of] at hc; split_ifs at hc with hi
    simp only [Option.some.injEq] at hc
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hi
    have hm1 : 1 ≤ m := by simpa using p.depth_le (FreeMonoid.of i) b hb
    rw [← hc, inducedLowerAlphabet_eq]
    exact Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_image.mpr
      ⟨FreeMonoid.of i, mem_deltaLe.mpr (by rw [wordLen_of]; omega), by simp [hi]⟩⟩

/-- If `S` is an `m`-spread model, then `inducedMOneSpread S` is a `1`-spread model. -/
theorem isSpreadModel_inducedMOneSpread {d m : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S) :
    IsSpreadModel 1 (inducedMOneSpread S) := by
  refine ⟨le_rfl, fun p' hp' i hi' ↦ ?_⟩
  rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
  have hi : (p.label (FreeMonoid.of i)).isSome := by
    rw [TreePattern.liftMOne_of] at hi'; split_ifs at hi' with hi <;> simp [hi] at hi' ⊢
  obtain ⟨q, ⟨hqS, hqtr⟩, hq_uniq⟩ := hS.2 p hpS i hi
  have hmatch : q.liftMOne.truncate 0 = p.liftMOne.subpattern (FreeMonoid.of i) hi' 0 := by
    refine TreePattern.ext_zero ?_
    rw [TreePattern.truncate_root, TreePattern.liftMOne_root, ← Option.some_inj,
      TreePattern.subpattern_root_eq, TreePattern.liftMOne_of]; simp [hi, hqtr]
  refine ⟨q.liftMOne, ⟨Finset.mem_image_of_mem _ hqS, hmatch⟩, fun r' ⟨hr', hrm⟩ ↦ ?_⟩
  rcases Finset.mem_image.mp hr' with ⟨r, hrS, rfl⟩
  have h0 := congrArg (fun t ↦ some t.root) hrm
  rw [hq_uniq r ⟨hrS, by simpa [TreePattern.truncate_root, TreePattern.subpattern_root_eq, hi]
    using h0⟩]

/-- If `S` is a nonempty `m`-spread model with primitive `mSpreadXiMatrix S`, then `PrefixInjective
m S` holds and every `x ∈ inducedLowerAlphabet S (m - 1)` is the `(m - 1)`-truncation of a unique
pattern in `S` (and the root of a unique pattern in `inducedMOneSpread S`). -/
theorem prefixInjective_and_existsUnique_of_isPrimitive_mSpreadXiMatrix {d m : ℕ} {B : Type*}
    [DecidableEq B] {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S)
    (hSne : S.Nonempty) (hprim : (mSpreadXiMatrix S).IsPrimitive) :
    PrefixInjective m S ∧
      (∀ x ∈ inducedLowerAlphabet S (m - 1), ∃! q ∈ S, q.truncate (m - 1) = x) ∧
      (∀ x ∈ inducedLowerAlphabet S (m - 1), ∃! p' ∈ inducedMOneSpread S, p'.root = x) := by
  obtain ⟨hr, hc⟩ := inducedMOneSpread_root_and_child_mem S
  have hex_one := existsUnique_root_of_isPrimitive_finset
    (isSpreadModel_inducedMOneSpread hS) hr hc (hSne.image TreePattern.liftMOne) hprim
  have hex_S : ∀ x ∈ inducedLowerAlphabet S (m - 1), ∃! q ∈ S, q.truncate (m - 1) = x :=
    fun x hx ↦ by
      obtain ⟨p', ⟨hp', hpr⟩, hp'_uniq⟩ := hex_one x hx
      rcases Finset.mem_image.mp hp' with ⟨q, hqS, rfl⟩
      exact ⟨q, ⟨hqS, by simpa using hpr⟩, fun r ⟨hrS, hr_tr⟩ ↦ TreePattern.liftMOne_injective hS.1
        (hp'_uniq r.liftMOne ⟨Finset.mem_image_of_mem _ hrS, by simpa using hr_tr⟩)⟩
  have hPre : PrefixInjective m S := fun p hp q hq hpq ↦ by
    obtain ⟨_, _, huniq⟩ := hex_S (p.truncate (m - 1)) (truncate_mem_inducedLowerAlphabet hp _)
    exact (huniq p ⟨hp, rfl⟩).trans (huniq q ⟨hq, hpq.symm⟩).symm
  exact ⟨hPre, hex_S, hex_one⟩

private lemma inducedInf_inducedMOneSpread {d m : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S)
    {p : TreePattern d m B} (hp : p ∈ S) (g : FreeMonoid (Fin d)) :
    inducedInf (inducedMOneSpread S) p.liftMOne g =
      (inducedWalk S p g).map fun q ↦ q.truncate (m - 1) := by
  have h1 := isSpreadModel_inducedMOneSpread hS
  have aux : ∀ (l : List (Fin d)) (p : TreePattern d m B), p ∈ S →
      (inducedWalkList (inducedMOneSpread S) p.liftMOne l).map TreePattern.root =
        (inducedWalkList S p l).map fun q ↦ q.truncate (m - 1) := by
    intro l; induction l with
    | nil => intro p _; change (some p.liftMOne).map _ = (some p).map _; simp
    | cons i l ih =>
      intro p hp
      change ((inducedStep (inducedMOneSpread S) p.liftMOne i).bind _).map _ =
        ((inducedStep S p i).bind _).map _
      cases hstep : inducedStep S p i with
      | none =>
        have hnone := (inducedStep_eq_none_iff hS hp i).mp hstep
        have hnone' : inducedStep (inducedMOneSpread S) p.liftMOne i = none := by
          rw [inducedStep_eq_none_iff h1 (Finset.mem_image_of_mem _ hp)]; simp [hnone]
        rw [hnone']; rfl
      | some q =>
        obtain ⟨hqS, hi, hqtr⟩ := (inducedStep_eq_some_iff hS hp i).mp hstep
        have hstep' : inducedStep (inducedMOneSpread S) p.liftMOne i = some q.liftMOne := by
          rw [inducedStep_one_eq_some_iff h1 (Finset.mem_image_of_mem _ hp)]
          exact ⟨Finset.mem_image_of_mem _ hqS, by simp [hi, hqtr]⟩
        rw [hstep']; exact ih q hqS
  exact aux g.toList p hp

/-- Spread rate formula for a primitive `m`-spread model: for any `p ∈ S` and hidden symbol
`c : B`, the spread rate of `c` in `\tau_p^\infty` equals `∑_{x ∈ θ_c} w x`. -/
theorem hasSpreadRate_mSpread {d m : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S) (hSne : S.Nonempty)
    (hprim : (mSpreadXiMatrix S).IsPrimitive) {w : ↥(inducedLowerAlphabet S (m - 1)) → ℝ}
    (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1)
    (hw_eig : w ᵥ* mSpreadXiMatrix S = (mSpreadXiMatrix S).perronRoot • w)
    {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq) {p : TreePattern d m B} (hp : p ∈ S) (c : B) :
    HasSpreadRate S p c kseq
      (∑ x ∈ Finset.univ.filter (fun x : ↥(inducedLowerAlphabet S (m - 1)) ↦ x.1.root = c),
        w x) := by
  let _ := hSne
  obtain ⟨hr, hc⟩ := inducedMOneSpread_root_and_child_mem S
  have hproj := hasProjectedSpreadRate_of_isPrimitive_finset (isSpreadModel_inducedMOneSpread hS)
    hr hc hprim hw_pos hw_sum hw_eig TreePattern.root hk (Finset.mem_image_of_mem _ hp) c
  refine hproj.congr fun n ↦ ?_
  have htree : projectedTree TreePattern.root (inducedInf (inducedMOneSpread S) p.liftMOne) =
      inducedInf S p := by
    funext g; rw [projectedTree_apply, inducedInf_inducedMOneSpread hS hp g, Option.map_map,
      inducedInf_eq_map]; rfl
  rw [projectedSpreadRateRatio_eq, spreadRateRatio_eq, htree]

/-- Projected spread rate formula for a primitive `m`-spread model and `0`-block code `\Phi`. -/
theorem hasProjectedSpreadRate_mSpread_zeroBlock {d m : ℕ} {B A : Type*}
    [Fintype B] [DecidableEq B] [DecidableEq A]
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S) (hSne : S.Nonempty)
    (hprim : (mSpreadXiMatrix S).IsPrimitive) {w : ↥(inducedLowerAlphabet S (m - 1)) → ℝ}
    (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1)
    (hw_eig : w ᵥ* mSpreadXiMatrix S = (mSpreadXiMatrix S).perronRoot • w)
    (Φ : B → A) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq)
    {p : TreePattern d m B} (hp : p ∈ S) (a : A) :
    HasProjectedSpreadRate S Φ p a kseq
      (∑ c ∈ Finset.univ.filter (fun c : B ↦ Φ c = a),
        ∑ x ∈ Finset.univ.filter (fun x : ↥(inducedLowerAlphabet S (m - 1)) ↦ x.1.root = c),
          w x) := by
  exact hasProjectedSpreadRate_of_mem_finset (C₀ := Finset.univ) (fun _ c _ ↦ Finset.mem_univ c)
    (fun c _ ↦ hasSpreadRate_mSpread hS hSne hprim hw_pos hw_sum hw_eig hk hp c) Φ a

end MSpreadZeroBlock

/-! ### General `m`-spread models and `k`-block codes (`m - 1 = k`, `m - 1 < k`, `m - 1 > k`) -/

section GeneralMSpreadKBlock

/-- General `(m, k)` spread-rate theorem in the diagonal regime `m - 1 = k`, reducing `(S, Φk)` to
the `1`-spread model `inducedMOneSpread S`. -/
theorem hasProjectedKSpreadRate_mSpread_eq {d m k : ℕ} {B A : Type*}
    [DecidableEq B] [DecidableEq A]
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S) (hSne : S.Nonempty)
    (hprim : (mSpreadXiMatrix S).IsPrimitive) (hmk : m - 1 = k)
    {w : ↥(inducedLowerAlphabet S (m - 1)) → ℝ}
    (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1)
    (hw_eig : w ᵥ* mSpreadXiMatrix S = (mSpreadXiMatrix S).perronRoot • w)
    (Φk : TreePattern d k B → A) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq)
    {p : TreePattern d m B} (hp : p ∈ S) (a : A) :
    (∀ x : ↥(inducedLowerAlphabet S (m - 1)),
        HasSpreadRate (inducedMOneSpread S) p.liftMOne x.1 kseq (w x)) ∧
      HasProjectedSpreadRate (inducedMOneSpread S) (fun y ↦ Φk (y.truncate k)) p.liftMOne a kseq
        (∑ x ∈ Finset.univ.filter
          (fun x : ↥(inducedLowerAlphabet S (m - 1)) ↦ Φk (x.1.truncate k) = a), w x) ∧
      HasProjectedKSpreadRate S Φk p a kseq
        (∑ x ∈ Finset.univ.filter
          (fun x : ↥(inducedLowerAlphabet S (m - 1)) ↦ Φk (x.1.truncate k) = a), w x) := by
  let _ := hSne
  obtain ⟨hr, hc⟩ := inducedMOneSpread_root_and_child_mem S
  have h1 := isSpreadModel_inducedMOneSpread hS
  have hp' : p.liftMOne ∈ inducedMOneSpread S := Finset.mem_image_of_mem _ hp
  have hrate_each := hasSpreadRate_of_isPrimitive_finset h1 hr hc hprim hw_pos hw_sum hw_eig hk hp'
  have hproj := hasProjectedSpreadRate_of_isPrimitive_finset h1 hr hc hprim hw_pos hw_sum hw_eig
    (fun y ↦ Φk (y.truncate k)) hk hp' a
  refine ⟨hrate_each, hproj, hproj.congr fun n ↦ ?_⟩
  have htree : kBlockMap Φk (inducedInf S p) (inducedInf_prefix_closed S p) =
      projectedTree (fun y ↦ Φk (y.truncate k)) (inducedInf (inducedMOneSpread S) p.liftMOne) := by
    funext g; rw [projectedTree_apply, inducedInf_inducedMOneSpread hS hp g, Option.map_map,
      kBlockMap_eq_dite]
    cases hwalk : inducedWalk S p g with
    | none => simp [show inducedInf S p g = none by rw [inducedInf_eq_map, hwalk]; rfl]
    | some q =>
      have hqS := inducedWalk_mem hp g hwalk
      have hsome : (inducedInf S p g).isSome = true := by rw [inducedInf_eq_map, hwalk]; rfl
      simp only [hsome, ↓reduceDIte, Option.map_some, Function.comp_apply, Option.some.injEq]
      congr 1; rw [infSubpattern_inducedInf S p g hwalk hsome k,
        ← inducedIter_truncate S q (by omega : k ≤ m), inducedIter_eq_self hS hqS,
        TreePattern.truncate_truncate q (by omega : k ≤ m - 1)]
  rw [projectedKSpreadRateRatio_eq, projectedSpreadRateRatio_eq, htree]

/-- Direct `m = k + 1` form of the `m - 1 = k` theorem without truncation casts on `Φk`. -/
theorem hasProjectedKSpreadRate_succSpread_eq {d k : ℕ} {B A : Type*}
    [DecidableEq B] [DecidableEq A]
    {S : Finset (TreePattern d (k + 1) B)} (hS : IsSpreadModel (k + 1) S) (hSne : S.Nonempty)
    (hprim : (mSpreadXiMatrix S).IsPrimitive) {w : ↥(inducedLowerAlphabet S k) → ℝ}
    (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1)
    (hw_eig : w ᵥ* mSpreadXiMatrix S = (mSpreadXiMatrix S).perronRoot • w)
    (Φk : TreePattern d k B → A) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq)
    {p : TreePattern d (k + 1) B} (hp : p ∈ S) (a : A) :
    (∀ x : ↥(inducedLowerAlphabet S k),
        HasSpreadRate (inducedMOneSpread S) p.liftMOne x.1 kseq (w x)) ∧
      HasProjectedSpreadRate (inducedMOneSpread S) Φk p.liftMOne a kseq
        (∑ x ∈ Finset.univ.filter (fun x : ↥(inducedLowerAlphabet S k) ↦ Φk x.1 = a), w x) ∧
      HasProjectedKSpreadRate S Φk p a kseq
        (∑ x ∈ Finset.univ.filter (fun x : ↥(inducedLowerAlphabet S k) ↦ Φk x.1 = a), w x) := by
  obtain ⟨h1, h2, h3⟩ :=
    hasProjectedKSpreadRate_mSpread_eq hS hSne hprim rfl hw_pos hw_sum hw_eig Φk hk hp a
  have htrunc : (fun y : TreePattern d (k + 1 - 1) B ↦ Φk (y.truncate (k + 1 - 1))) = Φk :=
    funext fun y ↦ congrArg Φk (TreePattern.truncate_self y)
  have hfilt : (Finset.univ.filter
      (fun x : ↥(inducedLowerAlphabet S (k + 1 - 1)) ↦ Φk (x.1.truncate (k + 1 - 1)) = a)) =
      Finset.univ.filter (fun x : ↥(inducedLowerAlphabet S k) ↦ Φk x.1 = a) := by
    ext x; simp [TreePattern.truncate_self]
  rw [htrunc, hfilt] at h2; rw [hfilt] at h3; exact ⟨h1, h2, h3⟩

private lemma isSpreadModel_inducedOneSpread_of_prefixInjective {d m k : ℕ} {B : Type*}
    [DecidableEq B] {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S)
    (hPre : PrefixInjective m S) (hmk : m - 1 ≤ k) :
    IsSpreadModel 1 (inducedOneSpread S k) ∧ RootInjective (inducedOneSpread S k) := by
  have hInj : RootInjective (inducedOneSpread S k) := by
    rintro p' hp' q' hq' hpq
    rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨q, hqS, rfl⟩
    have htr := congrArg (fun t : TreePattern d k B ↦ t.truncate (m - 1))
      (by simpa [inducedIter_truncate S _ (Nat.le_succ k)] using hpq)
    rw [inducedIter_truncate S p hmk, inducedIter_truncate S q hmk,
      ← inducedIter_truncate S p (Nat.sub_le m 1), ← inducedIter_truncate S q (Nat.sub_le m 1),
      inducedIter_eq_self hS hpS, inducedIter_eq_self hS hqS] at htr
    rw [hPre p hpS q hqS htr]
  refine ⟨⟨le_rfl, fun p' hp' i hi' ↦ ?_⟩, hInj⟩
  rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
  have hi := (liftOne_inducedIter_isSome_iff hS hpS k i).mp hi'
  obtain ⟨q, ⟨hqS, hqtr⟩, _⟩ := hS.2 p hpS i hi
  have hstep := (inducedStep_eq_some_iff hS hpS i).mpr ⟨hqS, hi, hqtr⟩
  let q' := (inducedIter S q (k + 1)).liftOne
  have hmatch : q'.truncate 0 =
      (inducedIter S p (k + 1)).liftOne.subpattern (FreeMonoid.of i) hi' 0 := by
    refine TreePattern.ext_zero ?_
    rw [TreePattern.truncate_root, ← Option.some_inj, TreePattern.subpattern_root_eq,
      liftOne_inducedIter_of_step hS hpS k i hstep]
    simp [q', inducedIter_truncate S q (Nat.le_succ k)]
  refine ⟨q', ⟨Finset.mem_image_of_mem _ hqS, hmatch⟩, fun r' ⟨hr', hrm⟩ ↦ ?_⟩
  exact hInj r' hr' q' (Finset.mem_image_of_mem _ hqS)
    (by simpa using congrArg TreePattern.root (hrm.trans hmatch.symm))

private lemma inducedInf_inducedOneSpread_of_isSpreadModel {d m k : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S)
    (h1 : IsSpreadModel 1 (inducedOneSpread S k))
    {p : TreePattern d m B} (hp : p ∈ S) (g : FreeMonoid (Fin d)) :
    inducedInf (inducedOneSpread S k) ((inducedIter S p (k + 1)).liftOne) g =
      (inducedWalk S p g).map fun q ↦ inducedIter S q k := by
  have aux : ∀ (l : List (Fin d)) (p₀ : TreePattern d m B), p₀ ∈ S →
      (inducedWalkList (inducedOneSpread S k) ((inducedIter S p₀ (k + 1)).liftOne) l).map
        TreePattern.root = (inducedWalkList S p₀ l).map fun q ↦ inducedIter S q k := by
    intro l; induction l with
    | nil =>
      intro p₀ _
      change (some ((inducedIter S p₀ (k + 1)).liftOne)).map _ = (some p₀).map _
      simp [inducedIter_truncate S p₀ (Nat.le_succ k)]
    | cons i l ih =>
      intro p₀ hp₀
      change ((inducedStep (inducedOneSpread S k) ((inducedIter S p₀ (k + 1)).liftOne) i).bind
        _).map _ = ((inducedStep S p₀ i).bind _).map _
      cases hstep : inducedStep S p₀ i with
      | none =>
        have hnone := (inducedStep_eq_none_iff hS hp₀ i).mp hstep
        have hnone' : inducedStep (inducedOneSpread S k)
            ((inducedIter S p₀ (k + 1)).liftOne) i = none := by
          rw [inducedStep_eq_none_iff h1 (Finset.mem_image_of_mem _ hp₀),
            ← Option.not_isSome_iff_eq_none, liftOne_inducedIter_isSome_iff hS hp₀ k i]
          simp [hnone]
        rw [hnone']; rfl
      | some q =>
        obtain ⟨hqS, _, _⟩ := (inducedStep_eq_some_iff hS hp₀ i).mp hstep
        have hstep' : inducedStep (inducedOneSpread S k)
            ((inducedIter S p₀ (k + 1)).liftOne) i = some ((inducedIter S q (k + 1)).liftOne) := by
          rw [inducedStep_one_eq_some_iff h1 (Finset.mem_image_of_mem _ hp₀)]
          refine ⟨Finset.mem_image_of_mem _ hqS, ?_⟩
          rw [TreePattern.liftOne_root, inducedIter_truncate S q (Nat.le_succ k)]
          exact liftOne_inducedIter_of_step hS hp₀ k i hstep
        rw [hstep']; exact ih q hqS
  exact aux g.toList p hp

/-- General `(m, k)` spread-rate theorem in the regime `m - 1 < k`, proving that `inducedOneSpread
S k` is a `1`-spread model whose `iterXiMatrix S k` is reindex-equivalent to `mSpreadXiMatrix S`,
and expressing `HasProjectedKSpreadRate` via `inducedOneSpread S k` and `w`. -/
theorem hasProjectedKSpreadRate_mSpread_lt {d m k : ℕ} {B A : Type*}
    [DecidableEq B] [DecidableEq A]
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S) (hSne : S.Nonempty)
    (hprim : (mSpreadXiMatrix S).IsPrimitive) (hmk : m - 1 < k)
    {w : ↥(inducedLowerAlphabet S (m - 1)) → ℝ}
    (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1)
    (hw_eig : w ᵥ* mSpreadXiMatrix S = (mSpreadXiMatrix S).perronRoot • w)
    (Φk : TreePattern d k B → A) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq)
    {p : TreePattern d m B} (hp : p ∈ S) (a : A) :
    IsSpreadModel 1 (inducedOneSpread S k) ∧ (iterXiMatrix S k).IsPrimitive ∧
      (∃ e : ↥(inducedLowerAlphabet S (m - 1)) ≃ ↥(inducedIterAlphabet S k),
        Matrix.reindex e e (mSpreadXiMatrix S) = iterXiMatrix S k ∧
        (∀ c : ↥(inducedIterAlphabet S k),
          HasSpreadRate (inducedOneSpread S k) ((inducedIter S p (k + 1)).liftOne) c.1 kseq
            (w (e.symm c))) ∧
        HasProjectedSpreadRate (inducedOneSpread S k) Φk ((inducedIter S p (k + 1)).liftOne) a kseq
          (∑ c ∈ Finset.univ.filter (fun c : ↥(inducedIterAlphabet S k) ↦ Φk c.1 = a),
            w (e.symm c)) ∧
        HasProjectedKSpreadRate S Φk p a kseq
          (∑ c ∈ Finset.univ.filter (fun c : ↥(inducedIterAlphabet S k) ↦ Φk c.1 = a),
            w (e.symm c))) := by
  have hm1 : 1 ≤ m := hS.1
  obtain ⟨hPre, hex_S, _⟩ :=
    prefixInjective_and_existsUnique_of_isPrimitive_mSpreadXiMatrix hS hSne hprim
  obtain ⟨h1, hInj⟩ := isSpreadModel_inducedOneSpread_of_prefixInjective hS hPre hmk.le
  let qOf (x : ↥(inducedLowerAlphabet S (m - 1))) : TreePattern d m B :=
    Classical.choose (hex_S x.1 x.2).exists
  have hqOf_spec (x) : qOf x ∈ S ∧ (qOf x).truncate (m - 1) = x.1 :=
    Classical.choose_spec (hex_S x.1 x.2).exists
  have hqOf_eq : ∀ {q : TreePattern d m B} (hq : q ∈ S) (x : ↥(inducedLowerAlphabet S (m - 1))),
      q.truncate (m - 1) = x.1 → qOf x = q := fun hq x hx ↦
    (hex_S x.1 x.2).unique (hqOf_spec x) ⟨hq, hx⟩
  have htr_eq : ∀ {q}, q ∈ S → (inducedIter S q k).truncate (m - 1) = q.truncate (m - 1) :=
    fun hq ↦ by rw [inducedIter_truncate S _ hmk.le,
      ← inducedIter_truncate S _ (Nat.sub_le m 1), inducedIter_eq_self hS hq]
  have htr_mem (y : ↥(inducedIterAlphabet S k)) :
      y.1.truncate (m - 1) ∈ inducedLowerAlphabet S (m - 1) := by
    rcases Finset.mem_image.mp y.2 with ⟨q, hqS, hqy⟩
    rw [← hqy, htr_eq hqS]; exact truncate_mem_inducedLowerAlphabet hqS (m - 1)
  let e : ↥(inducedLowerAlphabet S (m - 1)) ≃ ↥(inducedIterAlphabet S k) :=
    { toFun := fun x ↦ ⟨inducedIter S (qOf x) k, Finset.mem_image_of_mem _ (hqOf_spec x).1⟩
      invFun := fun y ↦ ⟨y.1.truncate (m - 1), htr_mem y⟩
      left_inv := fun x ↦ by ext1; dsimp only; rw [htr_eq (hqOf_spec x).1, (hqOf_spec x).2]
      right_inv := fun y ↦ by
        rcases Finset.mem_image.mp y.2 with ⟨q, hqS, hqy⟩
        ext1; dsimp only
        rw [hqOf_eq hqS ⟨y.1.truncate (m - 1), htr_mem y⟩
          (by dsimp only; rw [← hqy, htr_eq hqS]), hqy] }
  have hInjM : RootInjective (inducedMOneSpread S) := by
    rintro p' hp' q' hq' hpq
    rcases Finset.mem_image.mp hp' with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨q₁, hq₁, rfl⟩
    rw [hPre p₁ hp₁ q₁ hq₁ (by simpa using hpq)]
  have hre : Matrix.reindex e e (mSpreadXiMatrix S) = iterXiMatrix S k := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, mSpreadXiMatrix_apply,
      iterXiMatrix_apply]
    rcases Finset.mem_image.mp x.2 with ⟨p₁, hp₁, hpx⟩
    rcases Finset.mem_image.mp y.2 with ⟨q₁, hq₁, hqy⟩
    have hx_tr : (e.symm x).1 = p₁.truncate (m - 1) := by
      change x.1.truncate (m - 1) = _; rw [← hpx, htr_eq hp₁]
    have hy_tr : (e.symm y).1 = q₁.truncate (m - 1) := by
      change y.1.truncate (m - 1) = _; rw [← hqy, htr_eq hq₁]
    have hp₁' : p₁.liftMOne ∈ inducedMOneSpread S := Finset.mem_image_of_mem _ hp₁
    have hp₁'' : (inducedIter S p₁ (k + 1)).liftOne ∈ inducedOneSpread S k :=
      Finset.mem_image_of_mem _ hp₁
    have hr1 : p₁.liftMOne.root = p₁.truncate (m - 1) := TreePattern.liftMOne_root p₁
    have hr2 : (inducedIter S p₁ (k + 1)).liftOne.root = inducedIter S p₁ k := by
      rw [TreePattern.liftOne_root, inducedIter_truncate S p₁ (Nat.le_succ k)]
    rw [hx_tr, hy_tr, ← hpx, ← hqy, ← hr1, ← hr2,
      xiMatrix_apply_of_rootInjective hInjM hp₁', xiMatrix_apply_of_rootInjective hInj hp₁'']
    congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlab; rw [TreePattern.liftMOne_of] at hlab; split_ifs at hlab with hi
      simp only [Option.some.injEq] at hlab
      exact liftOne_inducedIter_of_step hS hp₁ k i
        ((inducedStep_eq_some_iff hS hp₁ i).mpr ⟨hq₁, hi, hlab.symm⟩)
    · intro hlab
      have hi := (liftOne_inducedIter_isSome_iff hS hp₁ k i).mp (by rw [hlab]; rfl)
      have hi_iter := (TreePattern.liftOne_of_isSome _ i).mp (by rw [hlab]; rfl)
      change (TreePattern.ofChildren _ _).label (FreeMonoid.of i) = _ at hlab
      simp only [TreePattern.ofChildren_of, hi_iter, ↓reduceDIte, Option.some.injEq] at hlab
      rw [TreePattern.liftMOne_of]; simp only [hi, ↓reduceDIte, Option.some.injEq]
      refine TreePattern.ext (funext fun u ↦ ?_)
      simp only [TreePattern.subpattern_label, TreePattern.truncate_label]
      split_ifs with hu
      · have hku : wordLen u ≤ k := hu.trans hmk.le
        have hwu : wordLen (FreeMonoid.of i * u) ≤ k + 1 := by rw [wordLen_mul, wordLen_of]; omega
        have hmu : wordLen (FreeMonoid.of i * u) ≤ m := by rw [wordLen_mul, wordLen_of]; omega
        have hlu := congrArg (fun t ↦ t.label u) hlab
        simp only [TreePattern.subpattern_label, inducedIter_label, hku, hwu, ↓reduceIte] at hlu
        rw [← inducedInf_eq_label_of_le hS hp₁ hmu,
          ← inducedInf_eq_label_of_le hS hq₁ (hu.trans (Nat.sub_le m 1)), hlu]
      · rfl
  have hprim_iter : (iterXiMatrix S k).IsPrimitive :=
    hre ▸ (isPrimitive_reindex_iff e (mSpreadXiMatrix S)).mpr hprim
  let _ : Nonempty ↥(inducedLowerAlphabet S (m - 1)) :=
    ⟨⟨p.truncate (m - 1), truncate_mem_inducedLowerAlphabet hp (m - 1)⟩⟩
  obtain ⟨_, hw'_pos, hw'_sum, hw'_eig⟩ := perronRoot_and_vec_reindex e hprim hw_pos hw_sum hw_eig
  rw [hre] at hw'_eig
  obtain ⟨hr, hc⟩ := inducedOneSpread_root_and_child_mem hS k
  have hp_one : (inducedIter S p (k + 1)).liftOne ∈ inducedOneSpread S k :=
    Finset.mem_image_of_mem _ hp
  have hrate_each :=
    hasSpreadRate_of_isPrimitive_finset h1 hr hc hprim_iter hw'_pos hw'_sum hw'_eig hk hp_one
  have hproj := hasProjectedSpreadRate_of_isPrimitive_finset h1 hr hc hprim_iter hw'_pos hw'_sum
    hw'_eig Φk hk hp_one a
  refine ⟨h1, hprim_iter, e, hre, hrate_each, hproj, hproj.congr fun n ↦ ?_⟩
  have hfun := funext (kBlockMap_eq_projectedTree_of_inducedInf_eq
    (inducedInf_inducedOneSpread_of_isSpreadModel hS h1 hp) Φk)
  rw [projectedKSpreadRateRatio_eq, projectedSpreadRateRatio_eq, hfun]

/-- General `(m, k)` spread-rate theorem in the regime `m - 1 > k` (`k < m - 1`), reducing
`(S, Φk)` to the `(m - k)`-spread model `inducedLowerSpread S k` and decomposing into spread
rates over `inducedLowerAlphabet S k`. -/
theorem hasProjectedKSpreadRate_mSpread_gt {d m k : ℕ} {B A : Type*}
    [DecidableEq B] [DecidableEq A]
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S) (hSne : S.Nonempty)
    (hprim : (mSpreadXiMatrix S).IsPrimitive) (hmk : k < m - 1)
    {w : ↥(inducedLowerAlphabet S (m - 1)) → ℝ}
    (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1)
    (hw_eig : w ᵥ* mSpreadXiMatrix S = (mSpreadXiMatrix S).perronRoot • w)
    (Φk : TreePattern d k B → A) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq)
    {p : TreePattern d m B} (hp : p ∈ S) (a : A) :
    IsSpreadModel (m - k) (inducedLowerSpread S k) ∧
      (∀ c : TreePattern d k B,
        HasSpreadRate (inducedLowerSpread S k) (p.liftSubpatterns k) c kseq
          (∑ x ∈ Finset.univ.filter
            (fun x : ↥(inducedLowerAlphabet S (m - 1)) ↦ x.1.truncate k = c), w x)) ∧
      HasProjectedSpreadRate (inducedLowerSpread S k) Φk (p.liftSubpatterns k) a kseq
        (∑ c ∈ (inducedLowerAlphabet S k).filter (fun c ↦ Φk c = a),
          ∑ x ∈ Finset.univ.filter
            (fun x : ↥(inducedLowerAlphabet S (m - 1)) ↦ x.1.truncate k = c), w x) ∧
      HasProjectedKSpreadRate S Φk p a kseq
        (∑ c ∈ (inducedLowerAlphabet S k).filter (fun c ↦ Φk c = a),
          ∑ x ∈ Finset.univ.filter
            (fun x : ↥(inducedLowerAlphabet S (m - 1)) ↦ x.1.truncate k = c), w x) := by
  let _ := hSne
  have hk1 : k + 1 ≤ m := by omega
  have hLower := isSpreadModel_inducedLowerSpread hS hk1
  obtain ⟨hr, hc⟩ := inducedMOneSpread_root_and_child_mem S
  have h1 := isSpreadModel_inducedMOneSpread hS
  have hp' : p.liftMOne ∈ inducedMOneSpread S := Finset.mem_image_of_mem _ hp
  have hrate_c : ∀ c : TreePattern d k B,
      HasSpreadRate (inducedLowerSpread S k) (p.liftSubpatterns k) c kseq
        (∑ x ∈ Finset.univ.filter
          (fun x : ↥(inducedLowerAlphabet S (m - 1)) ↦ x.1.truncate k = c), w x) := fun c ↦ by
    have hbase := hasProjectedSpreadRate_of_isPrimitive_finset h1 hr hc hprim hw_pos hw_sum hw_eig
      (fun y ↦ y.truncate k) hk hp' c
    refine hbase.congr fun n ↦ ?_
    have htree : projectedTree (fun y ↦ y.truncate k)
        (inducedInf (inducedMOneSpread S) p.liftMOne) =
        inducedInf (inducedLowerSpread S k) (p.liftSubpatterns k) := by
      funext g
      rw [projectedTree_apply, inducedInf_inducedMOneSpread hS hp g,
        inducedInf_inducedLowerSpread hS hk1 hp g, Option.map_map]
      congr 1; funext q; exact TreePattern.truncate_truncate q hmk.le
    rw [projectedSpreadRateRatio_eq, spreadRateRatio_eq, htree]
  have hmem : ∀ g c, inducedInf (inducedLowerSpread S k) (p.liftSubpatterns k) g = some c →
      c ∈ inducedLowerAlphabet S k := fun g c hgc ↦ by
    rw [inducedInf_inducedLowerSpread hS hk1 hp g] at hgc
    cases hwalk : inducedWalk S p g with
    | none => simp [hwalk] at hgc
    | some q =>
      simp only [hwalk, Option.map_some, Option.some.injEq] at hgc
      exact hgc ▸ truncate_mem_inducedLowerAlphabet (inducedWalk_mem hp g hwalk) k
  have hproj_low := hasProjectedSpreadRate_of_mem_finset hmem (fun c _ ↦ hrate_c c) Φk a
  refine ⟨hLower, hrate_c, hproj_low, hproj_low.congr fun n ↦ ?_⟩
  have hinf_eq : ∀ g, inducedInf (inducedLowerSpread S k) (p.liftSubpatterns k) g =
      (inducedWalk S p g).map fun q ↦ inducedIter S q k := fun g ↦ by
    rw [inducedInf_inducedLowerSpread hS hk1 hp g]
    cases hwalk : inducedWalk S p g with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.some.injEq]
      rw [← inducedIter_truncate S q (by omega : k ≤ m),
        inducedIter_eq_self hS (inducedWalk_mem hp g hwalk)]
  have hfun := funext (kBlockMap_eq_projectedTree_of_inducedInf_eq hinf_eq Φk)
  rw [projectedKSpreadRateRatio_eq, projectedSpreadRateRatio_eq, hfun]

end GeneralMSpreadKBlock

/-! ### Worked higher-order topological spread models (`(m, k) = (1, 1)` and `(m, k) = (2, 0)`) -/

section TopologicalHigherWitnesses

/-- First `1`-pattern `p₁ = (a¹; a², b)` on the binary tree in the `(m, k) = (1, 1)` model. -/
def witnessS412P1 : TreePattern 2 1 (Fin 3) := TreePattern.ofChildren 0 ![some 1, some 2]

/-- Second `1`-pattern `p₂ = (a²; a¹, a²)` on the binary tree in the `(m, k) = (1, 1)` model. -/
def witnessS412P2 : TreePattern 2 1 (Fin 3) := TreePattern.ofChildren 1 ![some 0, some 1]

/-- Third `1`-pattern `p₃ = (b; a¹, b)` on the binary tree in the `(m, k) = (1, 1)` model. -/
def witnessS412P3 : TreePattern 2 1 (Fin 3) := TreePattern.ofChildren 2 ![some 0, some 2]

/-- Concrete three-type binary `1`-spread model `{p₁, p₂, p₃}` for the `(m, k) = (1, 1)` example. -/
def witnessS412 : Finset (TreePattern 2 1 (Fin 3)) := {witnessS412P1, witnessS412P2, witnessS412P3}

/-- `1`-block code `Φ^{[1]}` mapping `p₁` and `p₂` to `0` (`a`) and other `1`-patterns to `1`. -/
def witnessS412Code (q : TreePattern 2 1 (Fin 3)) : Fin 2 :=
  if q = witnessS412P1 ∨ q = witnessS412P2 then 0 else 1

/-- Every symbol in `Fin 3` is the root of a unique pattern in `witnessS412`. -/
theorem witnessS412_rootBijective : RootBijective witnessS412 := by
  intro b
  refine ⟨![witnessS412P1, witnessS412P2, witnessS412P3] b,
    ⟨by fin_cases b <;> simp [witnessS412], by fin_cases b <;> rfl⟩, fun q ⟨hq, hqr⟩ ↦ ?_⟩
  simp only [witnessS412, Finset.mem_insert, Finset.mem_singleton] at hq
  fin_cases b <;> rcases hq with rfl | rfl | rfl <;> first | rfl | exact absurd hqr (by decide)

/-- `witnessS412` is a `1`-spread model. -/
theorem witnessS412_isSpreadModel : IsSpreadModel 1 witnessS412 := by
  exact witnessS412_rootBijective.isSpreadModel_one

/-- The `\xi`-matrix of `witnessS412` equals `ex412Matrix`. -/
theorem witnessS412_xiMatrix_eq : xiMatrix witnessS412 = ex412Matrix := by
  have hInj := witnessS412_rootBijective.rootInjective
  have hm : ex412Matrix = Matrix.of ![![0, 1, 1], ![1, 1, 0], ![1, 0, 1]] := rfl
  rw [hm]; ext i j; fin_cases i
  · change xiMatrix witnessS412 witnessS412P1.root j = _
    rw [xiMatrix_apply_of_rootInjective hInj (by simp [witnessS412]), Finset.card_filter,
      Fin.sum_univ_two]; simp only [witnessS412P1, TreePattern.ofChildren_of]
    fin_cases j <;> norm_num
  · change xiMatrix witnessS412 witnessS412P2.root j = _
    rw [xiMatrix_apply_of_rootInjective hInj (by simp [witnessS412]), Finset.card_filter,
      Fin.sum_univ_two]; simp only [witnessS412P2, TreePattern.ofChildren_of]
    fin_cases j <;> norm_num
  · change xiMatrix witnessS412 witnessS412P3.root j = _
    rw [xiMatrix_apply_of_rootInjective hInj (by simp [witnessS412]), Finset.card_filter,
      Fin.sum_univ_two]; simp only [witnessS412P3, TreePattern.ofChildren_of]
    fin_cases j <;> norm_num

/-- Reindexing `ex412Matrix` along `rootEquivIterAlphabet witnessS412_rootBijective 1` yields the
induced `1`-block `\xi`-matrix `iterXiMatrix witnessS412 1` (`M^{[2]}`). -/
theorem witnessS412_iterXiMatrix_eq :
    Matrix.reindex (rootEquivIterAlphabet witnessS412_rootBijective 1)
        (rootEquivIterAlphabet witnessS412_rootBijective 1) ex412Matrix =
      iterXiMatrix witnessS412 1 := by
  rw [← witnessS412_xiMatrix_eq]
  exact reindex_xiMatrix_eq_iterXiMatrix witnessS412_isSpreadModel witnessS412_rootBijective 1

/-- Projected `1`-block spread rate `2 / 3` of explicit symbol `0` (`a`) in `witnessS412` starting
from `witnessS412P3` (`p₃ = (b; a¹, b)`) under `witnessS412Code`. -/
theorem witnessS412_hasProjectedKSpreadRate :
    HasProjectedKSpreadRate witnessS412 witnessS412Code witnessS412P3 0 (fun _ ↦ 1) (2 / 3) := by
  have hp1 : witnessS412P1 ∈ witnessS412 := by simp [witnessS412]
  have hp2 : witnessS412P2 ∈ witnessS412 := by simp [witnessS412]
  have hp3 : witnessS412P3 ∈ witnessS412 := by simp [witnessS412]
  have hprim : (xiMatrix witnessS412).IsPrimitive :=
    witnessS412_xiMatrix_eq.symm ▸ ex412Matrix_isPrimitive
  have hweig : ex412Eigvec ᵥ* xiMatrix witnessS412 =
      (xiMatrix witnessS412).perronRoot • ex412Eigvec := by
    rw [witnessS412_xiMatrix_eq, ex412Matrix_perronRoot]; exact ex412Eigvec_vecMul
  obtain ⟨_, hwi_pos, hwi_sum, hwi_eig⟩ := perronRoot_and_vec_reindex
    (rootEquivIterAlphabet witnessS412_rootBijective 1) hprim ex412Eigvec_pos ex412Eigvec_sum hweig
  rw [reindex_xiMatrix_eq_iterXiMatrix witnessS412_isSpreadModel witnessS412_rootBijective 1]
    at hwi_eig
  obtain ⟨hkproj, _, hsum_eq⟩ := hasProjectedKSpreadRate_oneSpread_kBlock
    witnessS412_isSpreadModel hprim ex412Eigvec_pos ex412Eigvec_sum hweig hwi_pos hwi_sum hwi_eig
    witnessS412Code (IsValidWindowSeq.const le_rfl) (p := witnessS412P3) hp3 0
  have hf : Finset.univ.filter (fun c : Fin 3 ↦
      ∃ q ∈ witnessS412, q.root = c ∧ witnessS412Code (inducedIter witnessS412 q 1) = 0) =
      {0, 1} := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; fin_cases c
    · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨witnessS412P1, hp1, rfl, ?_⟩⟩
      rw [inducedIter_eq_self witnessS412_isSpreadModel hp1]; simp [witnessS412Code]
    · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨witnessS412P2, hp2, rfl, ?_⟩⟩
      rw [inducedIter_eq_self witnessS412_isSpreadModel hp2]; simp [witnessS412Code]
    · refine ⟨fun ⟨q, hq, hqr, hqc⟩ ↦ ?_,
        fun h ↦ by rcases h with h | h <;> exact absurd h (by decide)⟩
      have hqp3 := witnessS412_rootBijective.rootInjective q hq witnessS412P3 hp3 hqr
      subst hqp3; rw [inducedIter_eq_self witnessS412_isSpreadModel hp3] at hqc
      have h31 : witnessS412P3 ≠ witnessS412P1 := fun h ↦
        absurd (congrArg TreePattern.root h) (by decide)
      have h32 : witnessS412P3 ≠ witnessS412P2 := fun h ↦
        absurd (congrArg TreePattern.root h) (by decide)
      simp [witnessS412Code, h31, h32] at hqc
  rwa [hsum_eq, hf, Finset.sum_pair (by decide), ← ex412_spreadRate_tendsto.2] at hkproj

private def fullDepthTwo {d : ℕ} {B : Type*} (r : B) (c : Fin d → B)
    (gc : Fin d → Fin d → B) : TreePattern d 2 B where
  label g := match g.toList with
    | [] => some r | [i] => some (c i) | [i, j] => some (gc i j) | _ => none
  root_isSome := by simp
  depth_le g a hg := by
    rcases h : g.toList with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩ <;> simp [wordLen_def, h] at hg ⊢
  prefix_closed u i hu := by
    have hcons : (u * FreeMonoid.of i).toList = u.toList ++ [i] := by simp
    rcases h : u.toList with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [hcons, h] at hu ⊢

private lemma ext_depth_one {d : ℕ} {B : Type*} {p q : TreePattern d 1 B}
    (h1 : p.label 1 = q.label 1)
    (hc : ∀ i : Fin d, p.label (FreeMonoid.of i) = q.label (FreeMonoid.of i)) : p = q := by
  refine TreePattern.ext_deltaLe fun g hg ↦ ?_
  have hlen : wordLen g ≤ 1 := mem_deltaLe.mp hg
  rcases hgl : g.toList with _ | ⟨i, _ | _⟩
  · rw [FreeMonoid.ext_iff.mpr hgl]; exact h1
  · rw [show g = FreeMonoid.of i from FreeMonoid.ext_iff.mpr hgl]; exact hc i
  · simp [wordLen_def, hgl] at hlen

/-- First `2`-pattern `p₁ = (a¹; a¹, a²; b, a², a¹, a²)` in the `(m, k) = (2, 0)` model. -/
def witnessS413P1 : TreePattern 2 2 (Fin 3) := fullDepthTwo 0 ![0, 1] ![![2, 1], ![0, 1]]

/-- Second `2`-pattern `p₂ = (a¹; b, a²; a¹, a², a¹, a²)` in the `(m, k) = (2, 0)` model. -/
def witnessS413P2 : TreePattern 2 2 (Fin 3) := fullDepthTwo 0 ![2, 1] ![![0, 1], ![0, 1]]

/-- Third `2`-pattern `p₃ = (a²; a¹, a²; a¹, a², a¹, a²)` in the `(m, k) = (2, 0)` model. -/
def witnessS413P3 : TreePattern 2 2 (Fin 3) := fullDepthTwo 1 ![0, 1] ![![0, 1], ![0, 1]]

/-- Fourth `2`-pattern `p₄ = (b; a¹, a²; a¹, a², a¹, a²)` in the `(m, k) = (2, 0)` model. -/
def witnessS413P4 : TreePattern 2 2 (Fin 3) := fullDepthTwo 2 ![0, 1] ![![0, 1], ![0, 1]]

/-- Concrete four-pattern binary `2`-spread model `{p₁, p₂, p₃, p₄}` for `(m, k) = (2, 0)`. -/
def witnessS413 : Finset (TreePattern 2 2 (Fin 3)) :=
  {witnessS413P1, witnessS413P2, witnessS413P3, witnessS413P4}

private def pattern413 : Fin 4 → TreePattern 2 2 (Fin 3)
  | 0 => witnessS413P1 | 1 => witnessS413P2 | 2 => witnessS413P3 | 3 => witnessS413P4

private def childIdx413 : Fin 4 → Fin 2 → Fin 4 := ![![1, 2], ![3, 2], ![0, 2], ![0, 2]]

/-- Indexed family `(b₁, b₂, b₃, b₄)` of `1`-truncations forming `B^{[1]}` for `witnessS413`. -/
def witnessS413B (k : Fin 4) : TreePattern 2 1 (Fin 3) := (pattern413 k).truncate 1

private lemma pattern413_mem (k : Fin 4) : pattern413 k ∈ witnessS413 := by
  fin_cases k <;> simp [pattern413, witnessS413]

private lemma mem_witnessS413_iff {p : TreePattern 2 2 (Fin 3)} :
    p ∈ witnessS413 ↔ ∃ k : Fin 4, pattern413 k = p := by
  refine ⟨fun hp ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ pattern413_mem k⟩
  simp only [witnessS413, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

private lemma witnessS413B_injective : Function.Injective witnessS413B := fun i j h ↦ by
  have hpair := congrArg (fun t ↦ (t.label 1, t.label (FreeMonoid.of 0))) h
  fin_cases i <;> fin_cases j <;> first | rfl |
    (simp [witnessS413B, pattern413, witnessS413P1, witnessS413P2, witnessS413P3,
      witnessS413P4, fullDepthTwo] at hpair)

private lemma pattern413_subpattern (k : Fin 4) (i : Fin 2)
    (hi : ((pattern413 k).label (FreeMonoid.of i)).isSome) :
    (pattern413 k).subpattern (FreeMonoid.of i) hi 1 = witnessS413B (childIdx413 k i) := by
  refine ext_depth_one (by
    rw [TreePattern.subpattern_label]; fin_cases k <;> fin_cases i <;>
      simp [pattern413, witnessS413B, childIdx413, witnessS413P1, witnessS413P2,
        witnessS413P3, witnessS413P4, fullDepthTwo]) fun j ↦ by
    rw [TreePattern.subpattern_label]; fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [pattern413, witnessS413B, childIdx413, witnessS413P1, witnessS413P2,
        witnessS413P3, witnessS413P4, fullDepthTwo]

/-- `witnessS413` is a `2`-spread model. -/
theorem witnessS413_isSpreadModel : IsSpreadModel 2 witnessS413 := by
  refine ⟨by norm_num, fun p hp i hi ↦ ?_⟩
  obtain ⟨k, rfl⟩ := mem_witnessS413_iff.mp hp
  have hsub := pattern413_subpattern k i hi
  refine ⟨pattern413 (childIdx413 k i), ⟨pattern413_mem _, hsub.symm⟩, fun q ⟨hq, hqtr⟩ ↦ ?_⟩
  obtain ⟨l, rfl⟩ := mem_witnessS413_iff.mp hq; rw [witnessS413B_injective (hqtr.trans hsub)]

private lemma witnessS413B_mem_lowerAlphabet (k : Fin 4) :
    witnessS413B k ∈ inducedLowerAlphabet witnessS413 1 :=
  truncate_mem_inducedLowerAlphabet (pattern413_mem k) 1

private lemma inducedLowerAlphabet_witnessS413_eq :
    inducedLowerAlphabet witnessS413 1 = Finset.univ.image witnessS413B := by
  ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ht ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ witnessS413B_mem_lowerAlphabet k⟩
  rw [inducedLowerAlphabet_eq] at ht
  rcases Finset.mem_biUnion.mp ht with ⟨p, hp, hgimg⟩
  obtain ⟨k, rfl⟩ := mem_witnessS413_iff.mp hp
  rcases Finset.mem_image.mp hgimg with ⟨g, hg, rfl⟩
  have hlen : wordLen g ≤ 1 := mem_deltaLe.mp hg
  rcases hgl : g.toList with _ | ⟨i, _ | _⟩
  · rw [FreeMonoid.ext_iff.mpr hgl]; exact ⟨k, by simp [witnessS413B]⟩
  · rw [show g = FreeMonoid.of i from FreeMonoid.ext_iff.mpr hgl]; split_ifs with hh
    · exact ⟨childIdx413 k i, (pattern413_subpattern k i hh).symm⟩
    · exact ⟨k, rfl⟩
  · simp [wordLen_def, hgl] at hlen

/-- Canonical bijection `Fin 4 ≃ ↥(inducedLowerAlphabet witnessS413 1)` indexing `(b₁, ..., b₄)`. -/
def witnessS413Equiv : Fin 4 ≃ ↥(inducedLowerAlphabet witnessS413 1) :=
  Equiv.ofBijective (fun k ↦ ⟨witnessS413B k, witnessS413B_mem_lowerAlphabet k⟩)
    ⟨fun _ _ h ↦ witnessS413B_injective (congrArg Subtype.val h), fun x ↦ by
      have hx : x.1 ∈ Finset.univ.image witnessS413B := inducedLowerAlphabet_witnessS413_eq ▸ x.2
      rcases Finset.mem_image.mp hx with ⟨k, _, hk⟩; exact ⟨k, Subtype.ext hk⟩⟩

/-- Underlying `1`-pattern of `witnessS413Equiv k`. -/
@[simp] theorem witnessS413Equiv_apply_val (k : Fin 4) :
    (witnessS413Equiv k).1 = witnessS413B k := by rfl

/-- Reindexing `mSpreadXiMatrix witnessS413` along `witnessS413Equiv.symm` yields `ex413Matrix`. -/
theorem witnessS413_mSpreadXiMatrix_eq :
    Matrix.reindex witnessS413Equiv.symm witnessS413Equiv.symm (mSpreadXiMatrix witnessS413) =
      ex413Matrix := by
  have hInj : RootInjective (inducedMOneSpread witnessS413) := by
    rintro p' hp' q' hq' hpq
    rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨q, hqS, rfl⟩
    obtain ⟨k₁, rfl⟩ := mem_witnessS413_iff.mp hpS
    obtain ⟨k₂, rfl⟩ := mem_witnessS413_iff.mp hqS
    rw [TreePattern.liftMOne_root, TreePattern.liftMOne_root] at hpq
    rw [witnessS413B_injective hpq]
  have hm : ex413Matrix = Matrix.of ![![0, 1, 1, 0], ![0, 0, 1, 1], ![1, 0, 1, 0], ![1, 0, 1, 0]] :=
    rfl
  rw [hm]; ext k l
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    mSpreadXiMatrix_apply, witnessS413Equiv_apply_val]
  have hmem : (pattern413 k).liftMOne ∈ inducedMOneSpread witnessS413 :=
    Finset.mem_image_of_mem _ (pattern413_mem k)
  have hroot : (pattern413 k).liftMOne.root = witnessS413B k := TreePattern.liftMOne_root _
  rw [← hroot, xiMatrix_apply_of_rootInjective hInj hmem]
  have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
      (pattern413 k).liftMOne.label (FreeMonoid.of i) = some (witnessS413B l)) =
      Finset.univ.filter (fun i : Fin 2 ↦ childIdx413 k i = l) := by
    ext i
    have hi : ((pattern413 k).label (FreeMonoid.of i)).isSome := by
      fin_cases k <;> fin_cases i <;>
        simp [pattern413, witnessS413P1, witnessS413P2, witnessS413P3, witnessS413P4, fullDepthTwo]
    simp [hi, pattern413_subpattern k i hi, witnessS413B_injective.eq_iff]
  rw [hfilt, Finset.card_filter, Fin.sum_univ_two]
  fin_cases k <;> fin_cases l <;> norm_num [childIdx413]

private lemma witnessS413_perron :
    (mSpreadXiMatrix witnessS413).IsPrimitive ∧
      (∀ x, 0 < ex413Eigvec (witnessS413Equiv.symm x)) ∧
      (∑ x, ex413Eigvec (witnessS413Equiv.symm x) = 1) ∧
      (fun x ↦ ex413Eigvec (witnessS413Equiv.symm x)) ᵥ* mSpreadXiMatrix witnessS413 =
        (mSpreadXiMatrix witnessS413).perronRoot •
          (fun x ↦ ex413Eigvec (witnessS413Equiv.symm x)) := by
  have hre : Matrix.reindex witnessS413Equiv witnessS413Equiv ex413Matrix =
      mSpreadXiMatrix witnessS413 := by rw [← witnessS413_mSpreadXiMatrix_eq]; ext; simp
  obtain ⟨_, hw_pos, hw_sum, hw_eig⟩ := perronRoot_and_vec_reindex witnessS413Equiv
    ex413Matrix_isPrimitive ex413Eigvec_pos ex413Eigvec_sum
    (ex413Matrix_perronRoot.symm ▸ ex413Eigvec_vecMul)
  exact ⟨hre ▸ (isPrimitive_reindex_iff witnessS413Equiv ex413Matrix).mpr ex413Matrix_isPrimitive,
    hw_pos, hw_sum, hre ▸ hw_eig⟩

private lemma witnessS413_fiber_sum (c : Fin 3) :
    (∑ x ∈ Finset.univ.filter (fun x : ↥(inducedLowerAlphabet witnessS413 1) ↦ x.1.root = c),
        ex413Eigvec (witnessS413Equiv.symm x)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ (![0, 0, 1, 2] : Fin 4 → Fin 3) k = c),
        ex413Eigvec k := by
  rw [Finset.sum_filter, Finset.sum_filter, ← witnessS413Equiv.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Equiv.symm_apply_apply, witnessS413Equiv_apply_val,
    show (witnessS413B k).root = (![0, 0, 1, 2] : Fin 4 → Fin 3) k by fin_cases k <;> rfl]

private lemma witnessS413_rate_fiber (c : Fin 3) :
    HasSpreadRate witnessS413 witnessS413P4 c (fun _ ↦ 1)
      (∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ (![0, 0, 1, 2] : Fin 4 → Fin 3) k = c),
        ex413Eigvec k) := by
  obtain ⟨hprim, hw_pos, hw_sum, hw_eig⟩ := witnessS413_perron
  have hbase := hasSpreadRate_mSpread witnessS413_isSpreadModel ⟨witnessS413P4, pattern413_mem 3⟩
    hprim hw_pos hw_sum hw_eig (IsValidWindowSeq.const le_rfl) (p := witnessS413P4)
    (pattern413_mem 3) c
  rwa [witnessS413_fiber_sum] at hbase

private lemma ex413Eigvec_eq : ex413Eigvec = ![2 / 7, 1 / 7, 1 / 2, 1 / 14] := rfl

/-- Spread rate `3 / 7` of hidden symbol `0` (`a¹`) in `witnessS413` from `witnessS413P4`. -/
theorem witnessS413_hasSpreadRate_0 :
    HasSpreadRate witnessS413 witnessS413P4 0 (fun _ ↦ 1) (3 / 7) := by
  convert witnessS413_rate_fiber 0 using 1
  rw [show Finset.univ.filter (fun k : Fin 4 ↦ (![0, 0, 1, 2] : Fin 4 → Fin 3) k = 0) = {0, 1}
    by decide, Finset.sum_pair (by decide), ex413Eigvec_eq]; norm_num

/-- Spread rate `1 / 2` of hidden symbol `1` (`a²`) in `witnessS413` from `witnessS413P4`. -/
theorem witnessS413_hasSpreadRate_1 :
    HasSpreadRate witnessS413 witnessS413P4 1 (fun _ ↦ 1) (1 / 2) := by
  convert witnessS413_rate_fiber 1 using 1
  rw [show Finset.univ.filter (fun k : Fin 4 ↦ (![0, 0, 1, 2] : Fin 4 → Fin 3) k = 1) = {2}
    by decide, Finset.sum_singleton, ex413Eigvec_eq]; norm_num

/-- Projected `0`-block spread rate `3 / 7 + 1 / 2` (`= 13 / 14`) of explicit symbol `0` (`a`) in
`witnessS413` starting from `witnessS413P4` (`p₄`) under `ex411Code`. -/
theorem witnessS413_hasProjectedSpreadRate :
    HasProjectedSpreadRate witnessS413 ex411Code witnessS413P4 0 (fun _ ↦ 1) (3 / 7 + 1 / 2) := by
  obtain ⟨hprim, hw_pos, hw_sum, hw_eig⟩ := witnessS413_perron
  have hbase := hasProjectedSpreadRate_mSpread_zeroBlock witnessS413_isSpreadModel
    ⟨witnessS413P4, pattern413_mem 3⟩ hprim hw_pos hw_sum hw_eig ex411Code
    (IsValidWindowSeq.const le_rfl) (p := witnessS413P4) (pattern413_mem 3) 0
  rw [show Finset.univ.filter (fun c : Fin 3 ↦ ex411Code c = 0) = {0, 1} by decide,
    Finset.sum_pair (by decide), witnessS413_fiber_sum, witnessS413_fiber_sum,
    show Finset.univ.filter (fun k : Fin 4 ↦ (![0, 0, 1, 2] : Fin 4 → Fin 3) k = 0) = {0, 1}
      by decide,
    show Finset.univ.filter (fun k : Fin 4 ↦ (![0, 0, 1, 2] : Fin 4 → Fin 3) k = 1) = {2}
      by decide,
    Finset.sum_pair (by decide), Finset.sum_singleton] at hbase
  convert hbase using 1; rw [ex413Eigvec_eq]; norm_num

end TopologicalHigherWitnesses

end Papers.arxiv_2501_01091
