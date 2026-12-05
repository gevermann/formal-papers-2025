module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Heering, Vladislav Taranchuk,
   "Line-parallelisms of PG$(n, 2)$ from Preparata-like codes", arXiv:2508.19901,
   https://arxiv.org/abs/2508.19901. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.CrookedFunction
public import PaperLib.FieldTheory.Finite.GoldFunction
public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Papers.arxiv_2508_19901.HammingPartition

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Crooked Preparata-Like Codes $P_f$ and Characterization of Crooked Functions

This module formalizes the binary code construction $P_f$ from a function $f : F \to F$ over a
finite field $F \cong \mathbb{F}_{2^n}$ of characteristic $2$ and the Godsil--Roy /
van Dam--Fon-der-Flaass characterization of crooked functions via Preparata-like codes in
Section 1.4 of Philipp Heering and Vladislav Taranchuk, *Line-parallelisms of $\mathrm{PG}(n, 2)$
from Preparata-like codes* (`arXiv:2508.19901`):

1. **Coordinate identification and the code $P_f$ (`crookedCoordEquiv`, `crookedCodeWord`,
   `crookedCode`)**: given an $\mathbb{F}_2$-linear isomorphism $e : F \simeq_{\mathbb{F}_2}
   \mathbb{F}_2^n$, the disjoint union $(F \setminus \{0\}) \sqcup F$ identifies canonically with
   `TauCeti.NonzeroBitVec (n + 1)` via $(x, 0)$ ($x \neq 0$) and $(y, 1)$ ($y \in F$). For
   $f : F \to F$, `crookedCode e f` consists of all characteristic codewords
   $(\mathbbm{1}_X, \mathbbm{1}_Y)$ ($X \subseteq F \setminus \{0\}$, $Y \subseteq F$) satisfying
   $|Y|$ even, $\sum_{x \in X} x = \sum_{y \in Y} y$, and
   $\sum_{x \in X} f(x) = \sum_{y \in Y} f(y) + f\left(\sum_{y \in Y} y\right)$.
2. **Containment in the binary linear Hamming code (`crookedCode_subset_binaryHammingCode`)**:
   conditions (1) and (2) imply $P_f \subseteq \mathcal{H}_{n + 1}$.
3. **Characterization of crooked functions via Preparata-like codes
   (`isPreparataLikeCode_crookedCode_of_isCrooked`,
   `isCrooked_of_isPreparataLikeCode_crookedCode`, `isPreparataLikeCode_crookedCode_iff`)**:
   for $1 < n$, $P_f$ is a Preparata-like code of length $2^{n + 1} - 1$ if and only if $f$ is
   crooked (and the forward implication from `IsPreparataLikeCode (n + 1) (crookedCode e f)` to
   `FiniteField.IsCrooked f` holds unconditionally for all $n$).
4. **Sharpness at $n = 1$ and positive $\mathbb{F}_8$ witness
   (`crookedCode_id_zmodTwo_eq_singleton_zero`, `not_isPreparataLikeCode_crookedCode_id_zmodTwo`,
   `exists_preparataLike_crookedCode_galoisField_three`)**: at $n = 1$ ($F = \mathbb{F}_2$),
   $\mathrm{id} : \mathbb{F}_2 \to \mathbb{F}_2$ is crooked while $P_{\mathrm{id}} = \{0\}$ has
   minimum distance $0 \neq 5$, demonstrating necessity of $1 < n$; at $n = 3$
   ($F = \mathbb{F}_8$), the Gold function $x \mapsto x^3$ yields a Preparata-like code of
   length $15$ inside $\mathcal{H}_4$.

## Main declarations

* `Papers.arxiv_2508_19901.crookedCoordEquiv`: coordinate bijection between
  `{ x : F // x ≠ 0 } ⊕ F` and `TauCeti.NonzeroBitVec (n + 1)`.
* `Papers.arxiv_2508_19901.crookedCodeWord`: characteristic codeword $(\mathbbm{1}_X,
  \mathbbm{1}_Y)$ on `TauCeti.NonzeroBitVec (n + 1)`.
* `Papers.arxiv_2508_19901.crookedCode`: the binary code $P_f$ associated to $f : F \to F$.
* `Papers.arxiv_2508_19901.crookedCode_subset_binaryHammingCode`: containment
  $P_f \subseteq \mathcal{H}_{n + 1}$.
* `Papers.arxiv_2508_19901.isPreparataLikeCode_crookedCode_of_isCrooked`: crookedness implies
  $P_f$ is Preparata-like when $1 < n$.
* `Papers.arxiv_2508_19901.isCrooked_of_isPreparataLikeCode_crookedCode`: if $P_f$ is
  Preparata-like, then $f$ is crooked.
* `Papers.arxiv_2508_19901.isPreparataLikeCode_crookedCode_iff`: $P_f$ is Preparata-like iff
  $f$ is crooked ($1 < n$).
* `Papers.arxiv_2508_19901.crookedCode_id_zmodTwo_eq_singleton_zero`,
  `Papers.arxiv_2508_19901.not_isPreparataLikeCode_crookedCode_id_zmodTwo`,
  `Papers.arxiv_2508_19901.not_isPreparataLikeCode_crookedCode_id_zmodTwo_canonical`: $n = 1$
  counterexample for `id : ZMod 2 → ZMod 2`.
* `Papers.arxiv_2508_19901.exists_preparataLike_crookedCode_galoisField_three`: concrete
  Preparata-like code $P_{x \mapsto x^3} \subseteq \mathcal{H}_4$ over $\mathbb{F}_8$.

## Source correspondence

* Section 1.4, Definition 1.4 of $P_f$ (`Parallelisms_Vlad_Philipp.tex:225–238`):
  `crookedCoordEquiv`, `crookedCodeWord`, `crookedCode`.
* Section 1.4, Remark (`Parallelisms_Vlad_Philipp.tex:240`):
  `crookedCode_subset_binaryHammingCode`.
* Section 1.4, Proposition 1.5 (`Parallelisms_Vlad_Philipp.tex:245–247`):
  `isPreparataLikeCode_crookedCode_of_isCrooked`,
  `isCrooked_of_isPreparataLikeCode_crookedCode`, `isPreparataLikeCode_crookedCode_iff`.

## Formalization Notes

* In Proposition 1.5 at `Parallelisms_Vlad_Philipp.tex:245–247` (`arXiv:2508.19901`), the
  equivalence "$P_f$ is a Preparata-like code if and only if $f$ is crooked" requires $n > 1$:
  for $n = 1$ ($F = \mathbb{F}_2$), $\mathrm{id} : \mathbb{F}_2 \to \mathbb{F}_2$ satisfies all
  crookedness axioms (`FiniteField.isCrooked_id_zmod_two`), whereas $P_{\mathrm{id}} = \{0\}$ has
  cardinality $2^{2^2 - 4} = 1$ and minimum distance $0 \neq 5$
  (`not_isPreparataLikeCode_crookedCode_id_zmodTwo`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_19901

open Finset
open scoped CharTwo

section Helpers

private lemma zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmodTwo_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 :=
  (zmodTwo_eq_zero_or_one a).resolve_left ha

private lemma add_self_zmodTwo_module {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (m : M) : m + m = 0 := by
  calc
    m + m = (1 : ZMod 2) • m + (1 : ZMod 2) • m := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • m := (add_smul 1 1 m).symm
    _ = (0 : ZMod 2) • m := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul (ZMod 2) m

private lemma sub_eq_add_zmodTwo_module {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (a b : M) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (add_self_zmodTwo_module b)]

private lemma cancel_left_add_two {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (a b c : M) : a + (a + b + c) = b + c := by
  rw [← add_assoc a (a + b) c, ← add_assoc a a b, add_self_zmodTwo_module, zero_add]

private lemma two_mul_add_one_le_two_pow {n : ℕ} (hn : 3 ≤ n) : 2 * n + 1 ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ 3 ≤ 2 ^ (3 + k) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [show 3 + (k + 1) = (3 + k) + 1 by omega, pow_succ]
    omega

private lemma even_card_iff_zmodTwo_cast_eq_zero (k : ℕ) :
    Even k ↔ (k : ZMod 2) = 0 := by
  rw [even_iff_two_dvd, ← CharP.cast_eq_zero_iff (ZMod 2) 2 k]

private lemma sum_zmodTwo_smul_eq_filter_sum {α M : Type*} [Fintype α]
    [AddCommMonoid M] [Module (ZMod 2) M] (u : α → ZMod 2) (g : α → M) :
    (∑ a : α, u a • g a) = ∑ a ∈ Finset.univ.filter (fun a ↦ u a ≠ 0), g a := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases zmodTwo_eq_zero_or_one (u a) with h | h <;> simp [h]

private def bitSingle {α : Type*} [DecidableEq α] (a : α) : α → ZMod 2 :=
  Pi.single a 1

private lemma bitSingle_eq_pi_single {α : Type*} [DecidableEq α] (a : α) :
    bitSingle a = Pi.single a 1 :=
  rfl

private lemma bitSingle_apply_same {α : Type*} [DecidableEq α] (a : α) :
    bitSingle a a = 1 :=
  Pi.single_eq_same a 1

private lemma bitSingle_apply_of_ne {α : Type*} [DecidableEq α] {a b : α} (h : b ≠ a) :
    bitSingle a b = 0 :=
  Pi.single_eq_of_ne h 1

private lemma sum_bitSingle_smul {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] [Module (ZMod 2) M] (a : α) (g : α → M) :
    (∑ i : α, bitSingle a i • g i) = g a := by
  rw [bitSingle_eq_pi_single, Fintype.sum_eq_single a] <;> simp +contextual

private lemma sum_bitSingle {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (∑ i : α, bitSingle a i) = 1 := by
  rw [bitSingle_eq_pi_single, Fintype.sum_eq_single a] <;> simp +contextual

private lemma hammingNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (σ : α ≃ β) (u : β → ZMod 2) :
    hammingNorm (u ∘ σ) = hammingNorm u := by
  simp only [hammingNorm, Function.comp_apply]
  exact Finset.card_nbij' σ σ.symm (fun a ha ↦ by simpa using ha)
    (fun b hb ↦ by simpa using hb) (fun a _ ↦ σ.symm_apply_apply a)
    (fun b _ ↦ σ.apply_symm_apply b)

private lemma hammingNorm_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ZMod 2) (v : β → ZMod 2) :
    hammingNorm (Sum.elim u v) = hammingNorm u + hammingNorm v := by
  have heq : (Finset.univ.filter fun s : α ⊕ β ↦ Sum.elim u v s ≠ 0) =
      (Finset.univ.filter fun a ↦ u a ≠ 0).disjSum
        (Finset.univ.filter fun b ↦ v b ≠ 0) := by
    ext (a | b) <;> simp
  rw [hammingNorm, hammingNorm, hammingNorm, heq, Finset.card_disjSum]

private lemma norm_add_le {α : Type*} [Fintype α] (u v : α → ZMod 2) :
    hammingNorm (u + v) ≤ hammingNorm u + hammingNorm v := by
  classical
  have hsub : (Finset.univ.filter fun i : α ↦ (u + v) i ≠ 0) ⊆
      (Finset.univ.filter fun i : α ↦ u i ≠ 0) ∪
        (Finset.univ.filter fun i : α ↦ v i ≠ 0) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Pi.add_apply] at hi ⊢
    by_contra! h0
    exact hi (by simp [h0.1, h0.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma norm_bitSingle_le_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    hammingNorm (bitSingle a) ≤ 1 := by
  have hsub : (Finset.univ.filter fun i : α ↦ bitSingle a i ≠ 0) ⊆ {a} := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
    by_contra hne
    exact hi (bitSingle_apply_of_ne hne)
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma norm_two_bitSingles_le {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    hammingNorm (bitSingle a + bitSingle b) ≤ 2 :=
  (norm_add_le _ _).trans (add_le_add (norm_bitSingle_le_one a) (norm_bitSingle_le_one b))

private lemma norm_four_bitSingles_le {α : Type*} [Fintype α] [DecidableEq α] (a b c d : α) :
    hammingNorm (bitSingle a + bitSingle b + bitSingle c + bitSingle d) ≤ 4 := by
  have h1 := norm_add_le (bitSingle a + bitSingle b + bitSingle c) (bitSingle d)
  have h2 := norm_add_le (bitSingle a + bitSingle b) (bitSingle c)
  have h3 := norm_two_bitSingles_le a b
  have h4 := norm_bitSingle_le_one c
  have h5 := norm_bitSingle_le_one d
  omega

private lemma exists_bitSingle_add_of_hammingNorm_eq_succ {α : Type*} [Fintype α] [DecidableEq α]
    {u : α → ZMod 2} {k : ℕ} (h : hammingNorm u = k + 1) :
    ∃ (a : α) (v : α → ZMod 2), v a = 0 ∧ u = bitSingle a + v ∧ hammingNorm v = k := by
  have hpos : 0 < (Finset.univ.filter fun i : α ↦ u i ≠ 0).card := by
    change 0 < hammingNorm u; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have hua : u a = 1 := zmodTwo_eq_one_of_ne_zero (Finset.mem_filter.mp ha).2
  let v : α → ZMod 2 := u + bitSingle a
  have hva : v a = 0 := by simp [v, bitSingle_eq_pi_single, hua]
  have huv : u = bitSingle a + v := by
    ext i; dsimp [v]; rw [add_comm (u i), ← add_assoc, add_self_zmodTwo_module, zero_add]
  have hfilt : (Finset.univ.filter fun i : α ↦ v i ≠ 0) =
      (Finset.univ.filter fun i : α ↦ u i ≠ 0).erase a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hia : i = a
    · subst hia; simp [hva]
    · simp [v, bitSingle_eq_pi_single, hia]
  refine ⟨a, v, hva, huv, ?_⟩
  change (Finset.univ.filter fun i : α ↦ v i ≠ 0).card = k
  rw [hfilt, Finset.card_erase_of_mem ha]
  change hammingNorm u - 1 = k; omega

private lemma eq_bitSingle_of_hammingNorm_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {u : α → ZMod 2} (h : hammingNorm u = 1) :
    ∃ a : α, u = bitSingle a := by
  obtain ⟨a, v, _, rfl, hv⟩ := exists_bitSingle_add_of_hammingNorm_eq_succ h
  rw [hammingNorm_eq_zero.mp hv, add_zero]
  exact ⟨a, rfl⟩

private lemma eq_two_bitSingles_of_hammingNorm_eq_two {α : Type*} [Fintype α] [DecidableEq α]
    {u : α → ZMod 2} (h : hammingNorm u = 2) :
    ∃ a b : α, a ≠ b ∧ u = bitSingle a + bitSingle b := by
  obtain ⟨a, v, hva, rfl, hv⟩ := exists_bitSingle_add_of_hammingNorm_eq_succ h
  obtain ⟨b, rfl⟩ := eq_bitSingle_of_hammingNorm_eq_one hv
  have hab : a ≠ b := by rintro rfl; simp [bitSingle_apply_same] at hva
  exact ⟨a, b, hab, rfl⟩

private lemma eq_three_bitSingles_of_hammingNorm_eq_three {α : Type*} [Fintype α] [DecidableEq α]
    {u : α → ZMod 2} (h : hammingNorm u = 3) :
    ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      u = bitSingle a + bitSingle b + bitSingle c := by
  obtain ⟨a, v, hva, rfl, hv⟩ := exists_bitSingle_add_of_hammingNorm_eq_succ h
  obtain ⟨b, c, hbc, rfl⟩ := eq_two_bitSingles_of_hammingNorm_eq_two hv
  have hab : a ≠ b := by rintro rfl; simp [bitSingle_eq_pi_single, hbc] at hva
  have hac : a ≠ c := by rintro rfl; simp [bitSingle_eq_pi_single, hbc] at hva
  exact ⟨a, b, c, hab, hbc, hac, (add_assoc _ _ _).symm⟩

private lemma eq_four_bitSingles_of_hammingNorm_eq_four {α : Type*} [Fintype α] [DecidableEq α]
    {u : α → ZMod 2} (h : hammingNorm u = 4) :
    ∃ a b c d : α, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      u = bitSingle a + bitSingle b + bitSingle c + bitSingle d := by
  obtain ⟨a, v, hva, rfl, hv⟩ := exists_bitSingle_add_of_hammingNorm_eq_succ h
  obtain ⟨b, c, d, hbc, hcd, hbd, rfl⟩ := eq_three_bitSingles_of_hammingNorm_eq_three hv
  have hab : a ≠ b := by rintro rfl; simp [bitSingle_eq_pi_single, hbc, hbd] at hva
  have hac : a ≠ c := by rintro rfl; simp [bitSingle_eq_pi_single, hbc.symm, hcd] at hva
  exact ⟨a, b, c, d, hab, hbc, hac, by ext i; simp [add_assoc]⟩

end Helpers

section CrookedCodeDefinition

variable {F : Type*} [Field F] [Module (ZMod 2) F] {n : ℕ}

/-- Coordinate bijection between `{ x : F // x ≠ 0 } ⊕ F` and `TauCeti.NonzeroBitVec (n + 1)`
induced by an $\mathbb{F}_2$-linear isomorphism $e : F \simeq_{\mathbb{F}_2} \mathbb{F}_2^n$,
sending `Sum.inl x` to `(e x, 0)` and `Sum.inr y` to `(e y, 1)`. -/
@[expose]
def crookedCoordEquiv (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    ({ x : F // x ≠ 0 } ⊕ F) ≃ TauCeti.NonzeroBitVec (n + 1) where
  toFun
    | Sum.inl x =>
      ⟨Fin.snoc (e x.1) 0, fun h ↦ by
        have hinit : Fin.init (Fin.snoc (e x.1) 0 : Fin (n + 1) → ZMod 2) = 0 := by
          rw [h]; rfl
        rw [Fin.init_snoc] at hinit
        exact x.2 (e.map_eq_zero_iff.mp hinit)⟩
    | Sum.inr y =>
      ⟨Fin.snoc (e y) 1, fun h ↦ by
        have hlast := congrFun h (Fin.last n)
        rw [Fin.snoc_last] at hlast
        exact one_ne_zero hlast⟩
  invFun v :=
    if hv : v.1 (Fin.last n) = 0 then
      Sum.inl ⟨e.symm (Fin.init v.1), fun h0 ↦ v.2 <| by
        have hinit : Fin.init v.1 = 0 := e.symm.map_eq_zero_iff.mp h0
        rw [← Fin.snoc_init_self v.1, hinit, hv]
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp⟩
    else
      Sum.inr (e.symm (Fin.init v.1))
  left_inv
    | Sum.inl x => by
      dsimp; split_ifs with hv
      · simp [Fin.init_snoc]
      · exact False.elim (hv (by simp))
    | Sum.inr y => by
      dsimp; split_ifs with hv
      · rw [Fin.snoc_last] at hv; exact False.elim (one_ne_zero hv)
      · simp [Fin.init_snoc]
  right_inv v := by
    dsimp; split_ifs with hv <;> apply TauCeti.NonzeroBitVec.ext <;> dsimp
    · rw [e.apply_symm_apply, ← hv, Fin.snoc_init_self]
    · rw [e.apply_symm_apply, ← zmodTwo_eq_one_of_ne_zero hv, Fin.snoc_init_self]

/-- Underlying vector of `crookedCoordEquiv e (Sum.inl x)` is `Fin.snoc (e x.1) 0`. -/
@[simp]
lemma crookedCoordEquiv_inl_val (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (x : { x : F // x ≠ 0 }) :
    (crookedCoordEquiv e (Sum.inl x)).1 = Fin.snoc (e x.1) 0 :=
  rfl

/-- Underlying vector of `crookedCoordEquiv e (Sum.inr y)` is `Fin.snoc (e y) 1`. -/
@[simp]
lemma crookedCoordEquiv_inr_val (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (y : F) :
    (crookedCoordEquiv e (Sum.inr y)).1 = Fin.snoc (e y) 1 :=
  rfl

/-- Last coordinate of `crookedCoordEquiv e (Sum.inl x)` is `0`. -/
@[simp]
lemma crookedCoordEquiv_inl_last (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (x : { x : F // x ≠ 0 }) :
    (crookedCoordEquiv e (Sum.inl x)).1 (Fin.last n) = 0 := by
  simp

/-- Last coordinate of `crookedCoordEquiv e (Sum.inr y)` is `1`. -/
@[simp]
lemma crookedCoordEquiv_inr_last (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (y : F) :
    (crookedCoordEquiv e (Sum.inr y)).1 (Fin.last n) = 1 := by
  simp

/-- Characteristic codeword $(\mathbbm{1}_X, \mathbbm{1}_Y)$ on `TauCeti.NonzeroBitVec (n + 1)`
associated to finite subsets $X \subseteq F \setminus \{0\}$ and $Y \subseteq F$ along
`crookedCoordEquiv e`. -/
@[expose]
noncomputable def crookedCodeWord (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (X : Finset { x : F // x ≠ 0 }) (Y : Finset F) :
    TauCeti.NonzeroBitVec (n + 1) → ZMod 2 :=
  fun v ↦ match (crookedCoordEquiv e).symm v with
    | Sum.inl x => (X : Set { x : F // x ≠ 0 }).indicator 1 x
    | Sum.inr y => (Y : Set F).indicator 1 y

/-- Definitional unfolding of `crookedCodeWord`. -/
lemma crookedCodeWord_def (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (X : Finset { x : F // x ≠ 0 }) (Y : Finset F) (v : TauCeti.NonzeroBitVec (n + 1)) :
    crookedCodeWord e X Y v =
      match (crookedCoordEquiv e).symm v with
      | Sum.inl x => (X : Set { x : F // x ≠ 0 }).indicator 1 x
      | Sum.inr y => (Y : Set F).indicator 1 y :=
  rfl

/-- Evaluation of `crookedCodeWord e X Y` at `crookedCoordEquiv e (Sum.inl x)`. -/
@[simp]
lemma crookedCodeWord_crookedCoordEquiv_inl (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (X : Finset { x : F // x ≠ 0 }) (Y : Finset F) (x : { x : F // x ≠ 0 }) :
    crookedCodeWord e X Y (crookedCoordEquiv e (Sum.inl x)) =
      (X : Set { x : F // x ≠ 0 }).indicator 1 x := by
  simp [crookedCodeWord]

/-- Evaluation of `crookedCodeWord e X Y` at `crookedCoordEquiv e (Sum.inr y)`. -/
@[simp]
lemma crookedCodeWord_crookedCoordEquiv_inr (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (X : Finset { x : F // x ≠ 0 }) (Y : Finset F) (y : F) :
    crookedCodeWord e X Y (crookedCoordEquiv e (Sum.inr y)) = (Y : Set F).indicator 1 y := by
  simp [crookedCodeWord]

/-- The binary code $P_f$ of length $2^{n + 1} - 1$ associated to $f : F \to F$, consisting of
all characteristic codewords $(\mathbbm{1}_X, \mathbbm{1}_Y)$ of subsets $X \subseteq F \setminus
\{0\}$ and $Y \subseteq F$ such that $|Y|$ is even, $\sum_{x \in X} x = \sum_{y \in Y} y$, and
$\sum_{x \in X} f(x) = \sum_{y \in Y} f(y) + f\left(\sum_{y \in Y} y\right)$. -/
@[expose]
noncomputable def crookedCode (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (f : F → F) :
    Set (TauCeti.NonzeroBitVec (n + 1) → ZMod 2) :=
  { c | ∃ (X : Finset { x : F // x ≠ 0 }) (Y : Finset F),
      Even Y.card ∧
      (∑ x ∈ X, x.1) = ∑ y ∈ Y, y ∧
      (∑ x ∈ X, f x.1) = (∑ y ∈ Y, f y) + f (∑ y ∈ Y, y) ∧
      c = crookedCodeWord e X Y }

/-- Definitional unfolding of `crookedCode`. -/
lemma crookedCode_def (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (f : F → F) :
    crookedCode e f =
      { c | ∃ (X : Finset { x : F // x ≠ 0 }) (Y : Finset F),
          Even Y.card ∧
          (∑ x ∈ X, x.1) = ∑ y ∈ Y, y ∧
          (∑ x ∈ X, f x.1) = (∑ y ∈ Y, f y) + f (∑ y ∈ Y, y) ∧
          c = crookedCodeWord e X Y } :=
  rfl

/-- Membership characterization for `crookedCode e f`. -/
@[simp]
lemma mem_crookedCode_iff {e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)} {f : F → F}
    {c : TauCeti.NonzeroBitVec (n + 1) → ZMod 2} :
    c ∈ crookedCode e f ↔
      ∃ (X : Finset { x : F // x ≠ 0 }) (Y : Finset F),
        Even Y.card ∧
        (∑ x ∈ X, x.1) = ∑ y ∈ Y, y ∧
        (∑ x ∈ X, f x.1) = (∑ y ∈ Y, f y) + f (∑ y ∈ Y, y) ∧
        c = crookedCodeWord e X Y :=
  Iff.rfl

private def pairWordEquiv (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (({ x : F // x ≠ 0 } → ZMod 2) × (F → ZMod 2)) ≃ₗ[ZMod 2]
      (TauCeti.NonzeroBitVec (n + 1) → ZMod 2) where
  toFun p v := Sum.elim p.1 p.2 ((crookedCoordEquiv e).symm v)
  map_add' p q := by
    ext v; simp only [Pi.add_apply]
    rcases (crookedCoordEquiv e).symm v with x | y <;> rfl
  map_smul' r p := by
    ext v; simp only [Pi.smul_apply, RingHom.id_apply]
    rcases (crookedCoordEquiv e).symm v with x | y <;> rfl
  invFun c :=
    (fun x ↦ c (crookedCoordEquiv e (Sum.inl x)),
     fun y ↦ c (crookedCoordEquiv e (Sum.inr y)))
  left_inv p := by ext x <;> simp
  right_inv c := by
    ext v
    obtain ⟨s, rfl⟩ := (crookedCoordEquiv e).surjective v
    rcases s with x | y <;> simp

private lemma pairWordEquiv_inl (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (cX : { x : F // x ≠ 0 } → ZMod 2) (cY : F → ZMod 2) (x : { x : F // x ≠ 0 }) :
    pairWordEquiv e (cX, cY) (crookedCoordEquiv e (Sum.inl x)) = cX x := by
  simp [pairWordEquiv]

private lemma pairWordEquiv_inr (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (cX : { x : F // x ≠ 0 } → ZMod 2) (cY : F → ZMod 2) (y : F) :
    pairWordEquiv e (cX, cY) (crookedCoordEquiv e (Sum.inr y)) = cY y := by
  simp [pairWordEquiv]

private lemma hammingNorm_pairWordEquiv [Fintype F] [DecidableEq F]
    (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (cX : { x : F // x ≠ 0 } → ZMod 2) (cY : F → ZMod 2) :
    hammingNorm (pairWordEquiv e (cX, cY)) = hammingNorm cX + hammingNorm cY := by
  have hcomp : pairWordEquiv e (cX, cY) = Sum.elim cX cY ∘ (crookedCoordEquiv e).symm := rfl
  rw [hcomp, hammingNorm_comp_equiv (crookedCoordEquiv e).symm, hammingNorm_sumElim]

private lemma hammingDist_pairWordEquiv [Fintype F] [DecidableEq F]
    (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (cX₁ cX₂ : { x : F // x ≠ 0 } → ZMod 2) (cY₁ cY₂ : F → ZMod 2) :
    hammingDist (pairWordEquiv e (cX₁, cY₁)) (pairWordEquiv e (cX₂, cY₂)) =
      hammingNorm (cX₁ + cX₂) + hammingNorm (cY₁ + cY₂) := by
  rw [TauCeti.hammingDist_eq_hammingNorm_sub, sub_eq_add_zmodTwo_module,
    ← map_add (pairWordEquiv e) (cX₁, cY₁) (cX₂, cY₂)]
  exact hammingNorm_pairWordEquiv e (cX₁ + cX₂) (cY₁ + cY₂)

private lemma mem_crookedCode_pairWordEquiv_iff [Fintype F] [DecidableEq F]
    (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (f : F → F)
    (cX : { x : F // x ≠ 0 } → ZMod 2) (cY : F → ZMod 2) :
    pairWordEquiv e (cX, cY) ∈ crookedCode e f ↔
      (∑ y : F, cY y) = 0 ∧
      (∑ x : { x : F // x ≠ 0 }, cX x • x.1) = ∑ y : F, cY y • y ∧
      (∑ x : { x : F // x ≠ 0 }, cX x • f x.1) =
        (∑ y : F, cY y • f y) + f (∑ y : F, cY y • y) := by
  constructor
  · rintro ⟨X, Y, heven, hsum1, hsum2, hword⟩
    have hfiltX : (Finset.univ.filter fun x ↦ cX x ≠ 0) = X := by
      ext x
      have h := congrFun hword (crookedCoordEquiv e (Sum.inl x))
      rw [pairWordEquiv_inl, crookedCodeWord_crookedCoordEquiv_inl] at h
      by_cases hx : x ∈ X <;> simp [h, hx]
    have hfiltY : (Finset.univ.filter fun y ↦ cY y ≠ 0) = Y := by
      ext y
      have h := congrFun hword (crookedCoordEquiv e (Sum.inr y))
      rw [pairWordEquiv_inr, crookedCodeWord_crookedCoordEquiv_inr] at h
      by_cases hy : y ∈ Y <;> simp [h, hy]
    have hnormY : hammingNorm cY = Y.card := by
      change (Finset.univ.filter fun y ↦ cY y ≠ 0).card = Y.card; rw [hfiltY]
    refine ⟨?_, ?_, ?_⟩
    · rw [TauCeti.sum_eq_cast_hammingNorm, hnormY]
      exact (even_card_iff_zmodTwo_cast_eq_zero Y.card).mp heven
    · rw [sum_zmodTwo_smul_eq_filter_sum, sum_zmodTwo_smul_eq_filter_sum, hfiltX, hfiltY, hsum1]
    · rw [sum_zmodTwo_smul_eq_filter_sum, sum_zmodTwo_smul_eq_filter_sum,
        sum_zmodTwo_smul_eq_filter_sum, hfiltX, hfiltY, hsum2]
  · rintro ⟨hpar, hsum1, hsum2⟩
    let X : Finset { x : F // x ≠ 0 } := Finset.univ.filter fun x ↦ cX x ≠ 0
    let Y : Finset F := Finset.univ.filter fun y ↦ cY y ≠ 0
    refine ⟨X, Y, ?_, ?_, ?_, ?_⟩
    · rw [even_card_iff_zmodTwo_cast_eq_zero]
      change (hammingNorm cY : ZMod 2) = 0
      rwa [← TauCeti.sum_eq_cast_hammingNorm]
    · simpa only [X, Y, ← sum_zmodTwo_smul_eq_filter_sum] using hsum1
    · simpa only [X, Y, ← sum_zmodTwo_smul_eq_filter_sum] using hsum2
    · ext v
      obtain ⟨s, rfl⟩ := (crookedCoordEquiv e).surjective v
      rcases s with x | y
      · rw [pairWordEquiv_inl, crookedCodeWord_crookedCoordEquiv_inl]
        rcases zmodTwo_eq_zero_or_one (cX x) with h | h <;> simp [X, h]
      · rw [pairWordEquiv_inr, crookedCodeWord_crookedCoordEquiv_inr]
        rcases zmodTwo_eq_zero_or_one (cY y) with h | h <;> simp [Y, h]

/-- Every codeword of `crookedCode e f` belongs to the binary linear Hamming code
`TauCeti.binaryHammingCode (n + 1)` of length $2^{n + 1} - 1$. -/
theorem crookedCode_subset_binaryHammingCode
    (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (f : F → F) :
    crookedCode e f ⊆
      (TauCeti.binaryHammingCode (n + 1) : Set (TauCeti.NonzeroBitVec (n + 1) → ZMod 2)) := by
  classical
  have : Finite F := Finite.of_equiv _ e.symm.toEquiv
  let _ : Fintype F := Fintype.ofFinite F
  intro c hc
  obtain ⟨⟨cX, cY⟩, rfl⟩ := (pairWordEquiv e).surjective c
  obtain ⟨hpar, hsum1, _⟩ := (mem_crookedCode_pairWordEquiv_iff e f cX cY).mp hc
  rw [SetLike.mem_coe, TauCeti.mem_binaryHammingCode_iff, ← (crookedCoordEquiv e).sum_comp,
    Fintype.sum_sum_type]
  simp only [pairWordEquiv_inl, pairWordEquiv_inr, crookedCoordEquiv_inl_val,
    crookedCoordEquiv_inr_val]
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.snoc_last, smul_eq_mul,
      mul_zero, Finset.sum_const_zero, zero_add, mul_one, Pi.zero_apply]
    exact hpar
  · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.snoc_castSucc, Pi.zero_apply]
    have heX : (∑ x : { x : F // x ≠ 0 }, cX x • (e x.1 j)) =
        e (∑ x : { x : F // x ≠ 0 }, cX x • x.1) j := by
      rw [map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply]
    have heY : (∑ y : F, cY y • (e y j)) = e (∑ y : F, cY y • y) j := by
      rw [map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply]
    rw [heX, heY, hsum1]
    exact add_self_zmodTwo_module _

end CrookedCodeDefinition

/-! ### Characterization of Crooked Functions via Preparata-Like Codes -/

section CrookedCodeCharacterization

variable {F : Type*} [Field F] [Module (ZMod 2) F] {n : ℕ}

private def crookedAuxLinearMap [Fintype F] [DecidableEq F] (f : F → F) :
    ({ x : F // x ≠ 0 } → ZMod 2) →ₗ[ZMod 2] (F × F) where
  toFun cX := (∑ x, cX x • x.1, ∑ x, cX x • f x.1)
  map_add' u v := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  map_smul' r u := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Finset.smul_sum, ← smul_smul, RingHom.id_apply]

private lemma crookedAuxLinearMap_bitSingle [Fintype F] [DecidableEq F] (f : F → F)
    (x : { x : F // x ≠ 0 }) :
    crookedAuxLinearMap f (bitSingle x) = (x.1, f x.1) := by
  change (∑ y, bitSingle x y • y.1, ∑ y, bitSingle x y • f y.1) = (x.1, f x.1)
  rw [sum_bitSingle_smul, sum_bitSingle_smul]

private def nzEquiv (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    { x : F // x ≠ 0 } ≃ TauCeti.NonzeroBitVec n where
  toFun x := ⟨e x.1, fun h ↦ x.2 (e.map_eq_zero_iff.mp h)⟩
  invFun v := ⟨e.symm v.1, fun h ↦ v.2 (e.symm.map_eq_zero_iff.mp h)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv v := TauCeti.NonzeroBitVec.ext (e.apply_symm_apply v.1)

private lemma finrank_eq_of_linearEquiv (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) F = n :=
  e.finrank_eq.trans (Module.finrank_fin_fun (ZMod 2))

variable [CharP F 2]

private lemma surjective_crookedAuxLinearMap_of_isCrooked [Fintype F] [DecidableEq F]
    (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (hn : 1 < n) {f : F → F}
    (hf : FiniteField.IsCrooked f) :
    Function.Surjective (crookedAuxLinearMap f) := by
  classical
  let L := crookedAuxLinearMap f
  by_contra hnot_surj
  have hR_ne : LinearMap.range L ≠ ⊤ := fun htop ↦ hnot_surj (LinearMap.range_eq_top.mp htop)
  have hex_notMem : ∃ p₀ : F × F, p₀ ∉ LinearMap.range L := by
    by_contra! hall; exact hR_ne (eq_top_iff.mpr fun p _ ↦ hall p)
  obtain ⟨p₀, hp₀⟩ := hex_notMem
  have _ : Module.Finite (ZMod 2) F := Module.Finite.equiv e.symm
  let R := LinearMap.range L
  let q₀ : (F × F) ⧸ R := Submodule.Quotient.mk p₀
  have hq₀ : q₀ ≠ 0 := fun h0 ↦ hp₀ ((Submodule.Quotient.mk_eq_zero R).mp h0)
  let b := Module.finBasis (ZMod 2) ((F × F) ⧸ R)
  have hrepr_ne : (b.repr q₀ : _ → ZMod 2) ≠ 0 := fun h0 ↦
    hq₀ (b.repr.map_eq_zero_iff.mp (DFunLike.ext_iff.mpr (congrFun h0)))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hrepr_ne
  let ψ : (F × F) →ₗ[ZMod 2] ZMod 2 := (b.coord i).comp R.mkQ
  have hψ_p₀ : ψ p₀ ≠ 0 := hi
  have hψ_L : ∀ u, ψ (L u) = 0 := fun u ↦ by
    change b.coord i (Submodule.Quotient.mk (L u)) = 0
    rw [(Submodule.Quotient.mk_eq_zero R).mpr (LinearMap.mem_range_self L u), map_zero]
  let ψ₁ : F →ₗ[ZMod 2] ZMod 2 := ψ.comp (LinearMap.inl (ZMod 2) F F)
  let ψ₂ : F →ₗ[ZMod 2] ZMod 2 := ψ.comp (LinearMap.inr (ZMod 2) F F)
  have hψ_split : ∀ u v : F, ψ (u, v) = ψ₁ u + ψ₂ v := fun u v ↦ by
    have huv : (u, v) = (u, (0 : F)) + (0, v) := by ext <;> simp
    rw [huv, map_add]; rfl
  have hψ_rel : ∀ x : F, ψ₂ (f x) = ψ₁ x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; rw [hf.map_zero, map_zero, map_zero]
    · have h0 := hψ_L (bitSingle ⟨x, hx⟩)
      rw [crookedAuxLinearMap_bitSingle, hψ_split] at h0
      have hsame := congrArg (· + ψ₁ x) h0; dsimp at hsame
      rwa [add_comm (ψ₁ x) (ψ₂ (f x)), add_assoc, add_self_zmodTwo_module, add_zero,
        zero_add] at hsame
  have hψ₂_ne : ∃ v₀ : F, ψ₂ v₀ = 1 := by
    by_contra! hall0
    have hψ₂_zero : ∀ v : F, ψ₂ v = 0 := fun v ↦
      (zmodTwo_eq_zero_or_one (ψ₂ v)).resolve_right (hall0 v)
    have hψ₁_zero : ∀ u : F, ψ₁ u = 0 := fun u ↦ by rw [← hψ_rel u, hψ₂_zero]
    exact hψ_p₀ (by rw [← Prod.eta p₀, hψ_split, hψ₁_zero, hψ₂_zero, add_zero])
  obtain ⟨v₀, hv₀⟩ := hψ₂_ne
  let u₀ : F := e.symm (Pi.single ⟨0, by omega⟩ 1)
  let u₁ : F := e.symm (Pi.single ⟨1, by omega⟩ 1)
  have hu₀ : u₀ ≠ 0 := fun h ↦ by
    simpa [u₀] using congrFun (congrArg e h) ⟨0, by omega⟩
  have hu₁ : u₁ ≠ 0 := fun h ↦ by
    simpa [u₁] using congrFun (congrArg e h) ⟨1, by omega⟩
  have hu₀₁ : u₀ + u₁ ≠ 0 := fun h ↦ by
    have he := congrFun (congrArg e h) ⟨0, by omega⟩
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    simp [u₀, u₁, h01] at he
  have hex_a : ∃ a : F, a ≠ 0 ∧ ψ₁ a = 0 := by
    rcases zmodTwo_eq_zero_or_one (ψ₁ u₀) with h0 | h0
    · exact ⟨u₀, hu₀, h0⟩
    · rcases zmodTwo_eq_zero_or_one (ψ₁ u₁) with h1 | h1
      · exact ⟨u₁, hu₁, h1⟩
      · exact ⟨u₀ + u₁, hu₀₁, by rw [map_add, h0, h1]; decide⟩
  obtain ⟨a, ha, hψ₁a⟩ := hex_a
  have hsub_ker : FiniteField.diffImage f a ⊆ (LinearMap.ker ψ₂ : Set F) := by
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, FiniteField.diffMap_apply, map_add, hψ_rel, hψ_rel,
      map_add, hψ₁a, add_zero, add_self_zmodTwo_module]
  have h0_notMem : (0 : F) ∉ FiniteField.diffImage f a := by
    rintro ⟨x, hx⟩
    rw [FiniteField.diffMap_apply, CharTwo.add_eq_zero] at hx
    exact ha (add_left_cancel ((hf.injective hx).trans (add_zero x).symm))
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ψ₂) = n - 1 := by
    have hsurj_ψ₂ : Function.Surjective ψ₂ := fun r ↦ by
      rcases zmodTwo_eq_zero_or_one r with rfl | rfl
      · exact ⟨0, map_zero ψ₂⟩
      · exact ⟨v₀, hv₀⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker ψ₂
    rw [LinearMap.range_eq_top.mpr hsurj_ψ₂, Submodule.topEquiv.finrank_eq,
      Module.finrank_self, finrank_eq_of_linearEquiv e] at hrk
    omega
  have hcard_ker : Nat.card (LinearMap.ker ψ₂) = 2 ^ (n - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hker_dim, Nat.card_zmod]
  have hcard_diff : Nat.card (FiniteField.diffImage f a) = 2 ^ (n - 1) := by
    simpa [finrank_eq_of_linearEquiv e] using hf.natCard_diffImage ha
  let sDiff : Finset F := Finset.univ.filter (· ∈ FiniteField.diffImage f a)
  let sKer : Finset F := Finset.univ.filter (· ∈ LinearMap.ker ψ₂)
  have hs_sub : sDiff ⊆ sKer := fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hsub_ker hx.2⟩
  have hs_card : sDiff.card = sKer.card := by
    have h1 : sDiff.card = Nat.card (FiniteField.diffImage f a) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : sKer.card = Nat.card (LinearMap.ker ψ₂) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact h1.trans (hcard_diff.trans (hcard_ker.symm.trans h2.symm))
  have hs_eq : sDiff = sKer := Finset.eq_of_subset_of_card_le hs_sub hs_card.symm.le
  have h0_in : (0 : F) ∈ sDiff := hs_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩
  exact h0_notMem (Finset.mem_filter.mp h0_in).2

private lemma natCard_crookedCode_of_isCrooked
    (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (hn : 1 < n) {f : F → F}
    (hf : FiniteField.IsCrooked f) :
    Nat.card (crookedCode e f) = 2 ^ (2 ^ (n + 1) - 2 * (n + 1)) := by
  classical
  have : Finite F := Finite.of_equiv _ e.symm.toEquiv
  let _ : Fintype F := Fintype.ofFinite F
  have hodd : Odd n := by simpa [finrank_eq_of_linearEquiv e] using hf.odd_finrank
  obtain ⟨k, hk⟩ := hodd
  have hn3 : 3 ≤ n := by omega
  have hbound : 2 * n + 1 ≤ 2 ^ n := two_mul_add_one_le_two_pow hn3
  let L := crookedAuxLinearMap f
  have hL_surj := surjective_crookedAuxLinearMap_of_isCrooked e hn hf
  have _ : Module.Finite (ZMod 2) F := Module.Finite.equiv e.symm
  have hdom_dim : Module.finrank (ZMod 2) ({ x : F // x ≠ 0 } → ZMod 2) = 2 ^ n - 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr (nzEquiv e),
      TauCeti.card_nonzeroBitVec]
  have hcod_dim : Module.finrank (ZMod 2) (F × F) = 2 * n := by
    rw [Module.finrank_prod, finrank_eq_of_linearEquiv e]; omega
  have hrange_dim : Module.finrank (ZMod 2) (LinearMap.range L) = 2 * n := by
    rw [LinearMap.range_eq_top.mpr hL_surj, Submodule.topEquiv.finrank_eq,
      hcod_dim]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker L) = 2 ^ n - 1 - 2 * n := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hdom_dim, hrange_dim] at hrk; omega
  have hker_card : Nat.card (LinearMap.ker L) = 2 ^ (2 ^ n - 1 - 2 * n) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hker_dim, Nat.card_zmod]
  have hfiber_card : ∀ p : F × F,
      Nat.card { cX : { x : F // x ≠ 0 } → ZMod 2 // L cX = p } =
        2 ^ (2 ^ n - 1 - 2 * n) := fun p ↦ by
    obtain ⟨c₀, hc₀⟩ := hL_surj p
    let efib : { cX // L cX = p } ≃ LinearMap.ker L :=
      { toFun := fun u ↦ ⟨u.1 + c₀, LinearMap.mem_ker.mpr <| by
          rw [map_add, u.2, hc₀, add_self_zmodTwo_module]⟩
        invFun := fun z ↦ ⟨z.1 + c₀, by
          rw [map_add, LinearMap.mem_ker.mp z.2, zero_add, hc₀]⟩
        left_inv := fun u ↦ Subtype.ext (by simp [add_assoc, add_self_zmodTwo_module])
        right_inv := fun z ↦ Subtype.ext (by simp [add_assoc, add_self_zmodTwo_module]) }
    rw [Nat.card_congr efib, hker_card]
  let sumMap : (F → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun cY ↦ ∑ y : F, cY y
      map_add' := fun u v ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        RingHom.id_apply] }
  have hsum_surj : Function.Surjective sumMap := fun r ↦ by
    rcases zmodTwo_eq_zero_or_one r with rfl | rfl
    · exact ⟨0, map_zero sumMap⟩
    · exact ⟨bitSingle 0, sum_bitSingle (0 : F)⟩
  have hF_card : Fintype.card F = 2 ^ n := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card]
  have hE_dim : Module.finrank (ZMod 2) (LinearMap.ker sumMap) = 2 ^ n - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [LinearMap.range_eq_top.mpr hsum_surj, Submodule.topEquiv.finrank_eq, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, hF_card] at hrk
    omega
  have hE_card : Fintype.card (LinearMap.ker sumMap) = 2 ^ (2 ^ n - 1) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), hE_dim,
      Nat.card_zmod]
  let rhs : LinearMap.ker sumMap → F × F := fun cY ↦
    (∑ y : F, cY.1 y • y, (∑ y : F, cY.1 y • f y) + f (∑ y : F, cY.1 y • y))
  let toCode : (Σ cY : LinearMap.ker sumMap, { cX // L cX = rhs cY }) → crookedCode e f :=
    fun ⟨cY, cX⟩ ↦ ⟨pairWordEquiv e (cX.1, cY.1), by
      rw [mem_crookedCode_pairWordEquiv_iff]
      exact ⟨LinearMap.mem_ker.mp cY.2, congrArg Prod.fst cX.2, congrArg Prod.snd cX.2⟩⟩
  have hbij : Function.Bijective toCode := by
    refine ⟨fun ⟨cY₁, cX₁⟩ ⟨cY₂, cX₂⟩ h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hp := (pairWordEquiv e).injective (congrArg Subtype.val h)
      have hcY : cY₁ = cY₂ := Subtype.ext (congrArg Prod.snd hp)
      subst hcY
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Prod.fst hp)))
    · obtain ⟨⟨cX, cY⟩, rfl⟩ := (pairWordEquiv e).surjective w
      obtain ⟨hpar, hs1, hs2⟩ := (mem_crookedCode_pairWordEquiv_iff e f cX cY).mp hw
      exact ⟨⟨⟨cY, LinearMap.mem_ker.mpr hpar⟩, ⟨cX, Prod.ext hs1 hs2⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective toCode hbij), Nat.card_sigma]
  simp only [hfiber_card, Finset.sum_const, Finset.card_univ, hE_card, smul_eq_mul, ← pow_add]
  congr 1
  rw [pow_succ, mul_comm (2 ^ n) 2]; omega

private lemma five_le_hammingDist_crookedCode_of_isCrooked
    (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) {f : F → F} (hf : FiniteField.IsCrooked f)
    {w₁ w₂ : TauCeti.NonzeroBitVec (n + 1) → ZMod 2}
    (hw₁ : w₁ ∈ crookedCode e f) (hw₂ : w₂ ∈ crookedCode e f) (hne : w₁ ≠ w₂) :
    5 ≤ hammingDist w₁ w₂ := by
  classical
  have : Finite F := Finite.of_equiv _ e.symm.toEquiv
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨⟨cX₁, cY₁⟩, rfl⟩ := (pairWordEquiv e).surjective w₁
  obtain ⟨⟨cX₂, cY₂⟩, rfl⟩ := (pairWordEquiv e).surjective w₂
  obtain ⟨hpar₁, hsum₁, hfsum₁⟩ := (mem_crookedCode_pairWordEquiv_iff e f cX₁ cY₁).mp hw₁
  obtain ⟨hpar₂, hsum₂, hfsum₂⟩ := (mem_crookedCode_pairWordEquiv_iff e f cX₂ cY₂).mp hw₂
  let ΔX := cX₁ + cX₂
  let ΔY := cY₁ + cY₂
  have hdist_eq : hammingDist (pairWordEquiv e (cX₁, cY₁)) (pairWordEquiv e (cX₂, cY₂)) =
      hammingNorm ΔX + hammingNorm ΔY :=
    hammingDist_pairWordEquiv e cX₁ cX₂ cY₁ cY₂
  have h3 : 3 ≤ hammingNorm ΔX + hammingNorm ΔY := by
    rw [← hdist_eq, TauCeti.hammingDist_eq_hammingNorm_sub]
    exact TauCeti.three_le_hammingNorm_of_mem_binaryHammingCode
      ((TauCeti.binaryHammingCode (n + 1)).sub_mem
        (crookedCode_subset_binaryHammingCode e f hw₁)
        (crookedCode_subset_binaryHammingCode e f hw₂)) (sub_ne_zero.mpr hne)
  have hevenY : Even (hammingNorm ΔY) := by
    rw [even_card_iff_zmodTwo_cast_eq_zero, ← TauCeti.sum_eq_cast_hammingNorm]
    simp only [ΔY, Pi.add_apply, Finset.sum_add_distrib, hpar₁, hpar₂, add_zero]
  set s₁ : F := ∑ y : F, cY₁ y • y
  set s₂ : F := ∑ y : F, cY₂ y • y
  have hs_diff : s₁ + s₂ = ∑ y : F, ΔY y • y := by
    simp only [s₁, s₂, ΔY, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hs₂_eq : s₂ = s₁ + ∑ y : F, ΔY y • y := by
    rw [← hs_diff, CharTwo.add_cancel_left]
  have hΔsum : (∑ x : { x : F // x ≠ 0 }, ΔX x • x.1) = ∑ y : F, ΔY y • y := by
    simp only [ΔX, Pi.add_apply, add_smul, Finset.sum_add_distrib, hsum₁, hsum₂, hs_diff]
  have hΔfsum : (∑ x : { x : F // x ≠ 0 }, ΔX x • f x.1) =
      (∑ y : F, ΔY y • f y) + f s₁ + f s₂ := by
    have hadd := congrArg₂ (· + ·) hfsum₁ hfsum₂
    simpa only [ΔX, ΔY, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      add_assoc, add_left_comm, add_comm] using hadd
  by_contra hlt5
  rw [hdist_eq] at hlt5
  obtain ⟨kY, hkY⟩ := hevenY
  have hcases : (hammingNorm ΔY = 0 ∧ (hammingNorm ΔX = 3 ∨ hammingNorm ΔX = 4)) ∨
      (hammingNorm ΔY = 2 ∧ (hammingNorm ΔX = 1 ∨ hammingNorm ΔX = 2)) ∨
      (hammingNorm ΔY = 4 ∧ hammingNorm ΔX = 0) := by omega
  rcases hcases with ⟨hdY0, hdX3 | hdX4⟩ | ⟨hdY2, hdX1 | hdX2⟩ | ⟨hdY4, hdX0⟩
  · have hΔY0 : ΔY = 0 := hammingNorm_eq_zero.mp hdY0
    obtain ⟨x₁, x₂, x₃, hx12, _, _, hΔX_eq⟩ := eq_three_bitSingles_of_hammingNorm_eq_three hdX3
    simp only [hΔY0, hΔX_eq, Pi.zero_apply, zero_smul, Finset.sum_const_zero, Pi.add_apply,
      add_smul, Finset.sum_add_distrib, sum_bitSingle_smul] at hs₂_eq hΔsum hΔfsum
    rw [add_zero] at hs₂_eq
    rw [hs₂_eq, zero_add, CharTwo.add_self_eq_zero] at hΔfsum
    have hx₃_val : x₃.1 = 0 + x₁.1 + x₂.1 := by
      rw [zero_add]; exact (CharTwo.add_eq_zero.mp hΔsum).symm
    apply hf.quad_ne_zero x₁.2.symm (fun h ↦ hx12 (Subtype.ext h)) x₂.2.symm
    rw [← hx₃_val, hf.map_zero, zero_add, hΔfsum]
  · have hΔY0 : ΔY = 0 := hammingNorm_eq_zero.mp hdY0
    obtain ⟨x₁, x₂, x₃, x₄, hx12, hx23, hx13, hΔX_eq⟩ :=
      eq_four_bitSingles_of_hammingNorm_eq_four hdX4
    simp only [hΔY0, hΔX_eq, Pi.zero_apply, zero_smul, Finset.sum_const_zero, Pi.add_apply,
      add_smul, Finset.sum_add_distrib, sum_bitSingle_smul] at hs₂_eq hΔsum hΔfsum
    rw [add_zero] at hs₂_eq
    rw [hs₂_eq, zero_add, CharTwo.add_self_eq_zero] at hΔfsum
    have hx₄_val : x₄.1 = x₁.1 + x₂.1 + x₃.1 := (CharTwo.add_eq_zero.mp hΔsum).symm
    apply hf.quad_ne_zero (fun h ↦ hx12 (Subtype.ext h))
      (fun h ↦ hx23 (Subtype.ext h)) (fun h ↦ hx13 (Subtype.ext h))
    rw [← hx₄_val, hΔfsum]
  · obtain ⟨x₁, hΔX_eq⟩ := eq_bitSingle_of_hammingNorm_eq_one hdX1
    obtain ⟨y₁, y₂, _, hΔY_eq⟩ := eq_two_bitSingles_of_hammingNorm_eq_two hdY2
    simp only [hΔX_eq, hΔY_eq, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      sum_bitSingle_smul] at hs₂_eq hΔsum hΔfsum
    have hy₂_val : y₂ = y₁ + x₁.1 := by rw [hΔsum, CharTwo.add_cancel_left]
    rw [← hΔsum] at hs₂_eq
    apply hf.triple_diff_ne_zero x₁.2 y₁ s₁ 0
    rw [zero_add, ← hy₂_val, ← hs₂_eq, hf.map_zero, hΔfsum]
    linear_combination (f y₁ + f y₂ + f s₁ + f s₂) * CharTwo.two_eq_zero (R := F)
  · obtain ⟨x₁, x₂, hx12, hΔX_eq⟩ := eq_two_bitSingles_of_hammingNorm_eq_two hdX2
    obtain ⟨y₁, y₂, _, hΔY_eq⟩ := eq_two_bitSingles_of_hammingNorm_eq_two hdY2
    simp only [hΔX_eq, hΔY_eq, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      sum_bitSingle_smul] at hs₂_eq hΔsum hΔfsum
    set a : F := x₁.1 + x₂.1
    have ha : a ≠ 0 := fun h0 ↦ hx12 (Subtype.ext (CharTwo.add_eq_zero.mp h0))
    have hx₂_val : x₂.1 = x₁.1 + a := by dsimp [a]; rw [CharTwo.add_cancel_left]
    have hy₂_val : y₂ = y₁ + a := by rw [hΔsum, CharTwo.add_cancel_left]
    have hs₂_val : s₂ = s₁ + a := by rw [hs₂_eq, ← hΔsum]
    apply hf.triple_diff_ne_zero ha x₁.1 y₁ s₁
    rw [← hx₂_val, ← hy₂_val, ← hs₂_val]
    have hsum_eq : f x₁.1 + f y₁ + f s₁ + f x₂.1 + f y₂ + f s₂ =
        (f x₁.1 + f x₂.1) + (f y₁ + f y₂ + f s₁ + f s₂) := by ring
    rw [hsum_eq, hΔfsum, CharTwo.add_self_eq_zero]
  · have hΔX0 : ΔX = 0 := hammingNorm_eq_zero.mp hdX0
    obtain ⟨y₁, y₂, y₃, y₄, hy12, hy23, hy13, hΔY_eq⟩ :=
      eq_four_bitSingles_of_hammingNorm_eq_four hdY4
    simp only [hΔX0, hΔY_eq, Pi.zero_apply, zero_smul, Finset.sum_const_zero, Pi.add_apply,
      add_smul, Finset.sum_add_distrib, sum_bitSingle_smul] at hs₂_eq hΔsum hΔfsum
    rw [← hΔsum, add_zero] at hs₂_eq
    rw [hs₂_eq, add_assoc (f y₁ + f y₂ + f y₃ + f y₄), CharTwo.add_self_eq_zero,
      add_zero] at hΔfsum
    have hy₄_val : y₄ = y₁ + y₂ + y₃ := (CharTwo.add_eq_zero.mp hΔsum.symm).symm
    apply hf.quad_ne_zero hy12 hy23 hy13
    rw [← hy₄_val, ← hΔfsum]

/-- For $1 < n$ and any crooked function $f : F \to F$, the associated code `crookedCode e f` is
a Preparata-like code of length $2^{n + 1} - 1$. -/
theorem isPreparataLikeCode_crookedCode_of_isCrooked
    (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (hn : 1 < n) {f : F → F}
    (hf : FiniteField.IsCrooked f) :
    IsPreparataLikeCode (n + 1) (crookedCode e f) := by
  classical
  have : Finite F := Finite.of_equiv _ e.symm.toEquiv
  let _ : Fintype F := Fintype.ofFinite F
  refine ⟨natCard_crookedCode_of_isCrooked e hn hf, ?_⟩
  have h0_mem : (0 : TauCeti.NonzeroBitVec (n + 1) → ZMod 2) ∈ crookedCode e f := by
    rw [← map_zero (pairWordEquiv e)]
    exact (mem_crookedCode_pairWordEquiv_iff e f 0 0).mpr (by simp [hf.map_zero])
  let y₁ : F := 0
  let y₂ : F := e.symm (Pi.single ⟨0, by omega⟩ 1)
  let y₃ : F := e.symm (Pi.single ⟨1, by omega⟩ 1)
  have hy12 : y₁ ≠ y₂ := fun h ↦ by
    simpa [y₁, y₂] using congrFun (congrArg e h.symm) ⟨0, by omega⟩
  have hy13 : y₁ ≠ y₃ := fun h ↦ by
    simpa [y₁, y₃] using congrFun (congrArg e h.symm) ⟨1, by omega⟩
  have hy23 : y₂ ≠ y₃ := fun h ↦ by
    have h0 := congrFun (congrArg e h) ⟨0, by omega⟩
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    simp [y₂, y₃, h01] at h0
  obtain ⟨y₄, hy₄⟩ := hf.surjective (f y₁ + f y₂ + f y₃)
  let s : F := y₁ + y₂ + y₃ + y₄
  have hs : s ≠ 0 := fun hs0 ↦ by
    have hy₄_eq : y₄ = y₁ + y₂ + y₃ := (CharTwo.add_eq_zero.mp hs0).symm
    apply hf.quad_ne_zero hy12 hy23 hy13
    rw [← hy₄_eq, hy₄, CharTwo.add_self_eq_zero]
  let cX : { x : F // x ≠ 0 } → ZMod 2 := bitSingle ⟨s, hs⟩
  let cY : F → ZMod 2 := bitSingle y₁ + bitSingle y₂ + bitSingle y₃ + bitSingle y₄
  let w := pairWordEquiv e (cX, cY)
  have hw_mem : w ∈ crookedCode e f := by
    rw [mem_crookedCode_pairWordEquiv_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [cY, Pi.add_apply, Finset.sum_add_distrib, sum_bitSingle]; decide
    · simp only [cX, cY, Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_bitSingle_smul]
      rfl
    · simp only [cX, cY, Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_bitSingle_smul]
      change f s = (f y₁ + f y₂ + f y₃ + f y₄) + f s
      rw [hy₄, CharTwo.add_self_eq_zero, zero_add]
  have hw_norm : hammingNorm w ≤ 5 := by
    rw [hammingNorm_pairWordEquiv]
    have hX : hammingNorm cX ≤ 1 := norm_bitSingle_le_one (⟨s, hs⟩ : { x : F // x ≠ 0 })
    have hY : hammingNorm cY ≤ 4 := norm_four_bitSingles_le y₁ y₂ y₃ y₄
    omega
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have h := congrFun hw0 (crookedCoordEquiv e (Sum.inl ⟨s, hs⟩))
    dsimp [w] at h
    rw [pairWordEquiv_inl] at h
    exact one_ne_zero ((bitSingle_apply_same (⟨s, hs⟩ : { x : F // x ≠ 0 })).symm.trans h)
  have hntriv : (crookedCode e f).Nontrivial := by
    refine ⟨0, h0_mem, w, hw_mem, hw_ne.symm⟩
  refine le_antisymm
    ((Set.hammingMinDist_le_hammingNorm h0_mem hw_mem hw_ne).trans hw_norm)
    ((Set.le_hammingMinDist_iff hntriv).mpr
      fun u hu v hv huv ↦ five_le_hammingDist_crookedCode_of_isCrooked e hf hu hv huv)

/-! ### Converse Direction: `IsPreparataLikeCode` Implies `IsCrooked` -/

omit [CharP F 2] in
private lemma surjective_crookedAuxLinearMap_of_isPreparataLikeCode [Fintype F] [DecidableEq F]
    (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) {f : F → F}
    (hP : IsPreparataLikeCode (n + 1) (crookedCode e f)) (hn3 : 3 ≤ n) (hodd : Odd n) :
    Function.Surjective (crookedAuxLinearMap f) := by
  let L := crookedAuxLinearMap f
  obtain ⟨w₀, hw₀, _, _, _⟩ := hP.nontrivial
  obtain ⟨⟨cX₀, cY₀⟩, rfl⟩ := (pairWordEquiv e).surjective w₀
  obtain ⟨hpar₀, hsum₀, hfsum₀⟩ := (mem_crookedCode_pairWordEquiv_iff e f cX₀ cY₀).mp hw₀
  have hker_dist : ∀ z ∈ LinearMap.ker L, z ≠ 0 → 5 ≤ hammingNorm z := by
    intro z hz hz0
    obtain ⟨hz1, hz2⟩ := Prod.mk.inj (LinearMap.mem_ker.mp hz)
    change (∑ x, z x • x.1) = 0 at hz1
    change (∑ x, z x • f x.1) = 0 at hz2
    have hwz : pairWordEquiv e (cX₀ + z, cY₀) ∈ crookedCode e f := by
      rw [mem_crookedCode_pairWordEquiv_iff]
      exact ⟨hpar₀,
        by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hsum₀, hz1, add_zero],
        by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hfsum₀, hz2, add_zero]⟩
    have hne : pairWordEquiv e (cX₀, cY₀) ≠ pairWordEquiv e (cX₀ + z, cY₀) := fun heq ↦ by
      have hcz : cX₀ = cX₀ + z := congrArg Prod.fst ((pairWordEquiv e).injective heq)
      exact hz0 (add_left_cancel (hcz.symm.trans (add_zero cX₀).symm))
    have h5 := hP.five_le_hammingDist hw₀ hwz hne
    rwa [hammingDist_pairWordEquiv, add_self_zmodTwo_module cY₀, hammingNorm_zero, add_zero,
      ← add_assoc, add_self_zmodTwo_module cX₀, zero_add] at h5
  let Φ : ({ x : F // x ≠ 0 } → ZMod 2) ≃ₗ[ZMod 2] (TauCeti.NonzeroBitVec n → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (nzEquiv e).symm
  let K : Submodule (ZMod 2) (TauCeti.NonzeroBitVec n → ZMod 2) :=
    (LinearMap.ker L).map (Φ : _ →ₗ[ZMod 2] _)
  have hK_sub : K ≤ TauCeti.binaryHammingCode n := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz1, _⟩ := Prod.mk.inj (LinearMap.mem_ker.mp hz)
    change (∑ x, z x • x.1) = 0 at hz1
    rw [TauCeti.mem_binaryHammingCode_iff, ← (nzEquiv e).sum_comp]
    have heq : (∑ x : { x : F // x ≠ 0 }, Φ z (nzEquiv e x) • (nzEquiv e x).1) =
        e (∑ x : { x : F // x ≠ 0 }, z x • x.1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change z ((nzEquiv e).symm (nzEquiv e x)) • e x.1 = e (z x • x.1)
      rw [(nzEquiv e).symm_apply_apply, map_smul]
    change (∑ x : { x : F // x ≠ 0 }, Φ z (nzEquiv e x) • (nzEquiv e x).1) = 0
    rw [heq, hz1, map_zero]
  have hK_dist : ∀ u ∈ K, u ≠ 0 → 5 ≤ hammingNorm u := by
    rintro _ ⟨z, hz, rfl⟩ hu0
    have hz0 : z ≠ 0 := fun h0 ↦ hu0 (by simp [h0])
    have hcomp : ((Φ : _ →ₗ[ZMod 2] _) z) = z ∘ (nzEquiv e).symm := rfl
    rw [hcomp, hammingNorm_comp_equiv (nzEquiv e).symm z]
    exact hker_dist z hz hz0
  have hbound : 2 * n + 1 ≤ 2 ^ n := two_mul_add_one_le_two_pow hn3
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker L) ≤ 2 ^ n - 1 - 2 * n := by
    rw [← LinearEquiv.finrank_map_eq Φ (LinearMap.ker L)]
    change Module.finrank (ZMod 2) K ≤ 2 ^ n - 1 - 2 * n
    by_contra hgt
    let m := 2 ^ n - 2 * n
    have hm_le : m ≤ Module.finrank (ZMod 2) K := by omega
    let b := Module.finBasis (ZMod 2) K
    let extZero : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) K) → ZMod 2) :=
      { toFun := fun u j ↦ if hj : (j : ℕ) < m then u ⟨j, hj⟩ else 0
        map_add' := fun u v ↦ by ext j; dsimp; split_ifs <;> simp
        map_smul' := fun r u ↦ by ext j; dsimp; split_ifs <;> simp }
    have hext_inj : Function.Injective extZero := fun u v huv ↦ by
      ext i; simpa [extZero, i.2] using congrFun huv (Fin.castLE hm_le i)
    let ψ : (Fin m → ZMod 2) →ₗ[ZMod 2] (TauCeti.NonzeroBitVec n → ZMod 2) :=
      K.subtype.comp (b.equivFun.symm.toLinearMap.comp extZero)
    have hψ_inj : Function.Injective ψ :=
      Subtype.val_injective.comp (b.equivFun.symm.injective.comp hext_inj)
    let P₀ : Set (TauCeti.NonzeroBitVec n → ZMod 2) := Set.range ψ
    have hP₀_card : Nat.card P₀ = 2 ^ (2 ^ n - 2 * n) := by
      rw [Nat.card_range_of_injective hψ_inj, Nat.card_eq_fintype_card, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
    have hP₀_sub : P₀ ⊆ (TauCeti.binaryHammingCode n : Set _) := by
      rintro _ ⟨u, rfl⟩; exact hK_sub (b.equivFun.symm (extZero u)).2
    have hP₀_dist : ∀ x ∈ P₀, ∀ y ∈ P₀, x ≠ y → 5 ≤ hammingDist x y := by
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
      rw [TauCeti.hammingDist_eq_hammingNorm_sub, ← map_sub ψ u v]
      have hne_uv : ψ (u - v) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr hne
      exact hK_dist (ψ (u - v)) (b.equivFun.symm (extZero (u - v))).2 hne_uv
    exact Nat.not_odd_iff_even.mpr
      (even_of_card_eq_of_five_le_hammingDist hn3 hP₀_card hP₀_dist hP₀_sub) hodd
  have _ : Module.Finite (ZMod 2) F := Module.Finite.equiv e.symm
  have hdom_dim : Module.finrank (ZMod 2) ({ x : F // x ≠ 0 } → ZMod 2) = 2 ^ n - 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr (nzEquiv e),
      TauCeti.card_nonzeroBitVec]
  have hcod_dim : Module.finrank (ZMod 2) (F × F) = 2 * n := by
    rw [Module.finrank_prod, finrank_eq_of_linearEquiv e]; omega
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hle_cod : Module.finrank (ZMod 2) (LinearMap.range L) ≤ 2 * n := by
    rw [← hcod_dim]; exact Submodule.finrank_le (LinearMap.range L)
  have hrange_eq :
      Module.finrank (ZMod 2) (LinearMap.range L) = Module.finrank (ZMod 2) (F × F) := by
    rw [hdom_dim] at hrk; rw [hcod_dim]; omega
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrange_eq)

private lemma map_zero_of_isPreparataLikeCode_crookedCode [Fintype F] [DecidableEq F]
    (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) {f : F → F}
    (hP : IsPreparataLikeCode (n + 1) (crookedCode e f)) (hn3 : 3 ≤ n)
    (hL_surj : Function.Surjective (crookedAuxLinearMap f)) :
    f 0 = 0 := by
  have hne_add_f0 : ∀ y₁ y₂ : F, y₁ ≠ y₂ → f y₁ + f y₂ ≠ f 0 := by
    intro y₁ y₂ hy12 hsum_f0
    have ha : y₁ + y₂ ≠ 0 := fun h0 ↦ hy12 (CharTwo.add_eq_zero.mp h0)
    obtain ⟨cX, hcX⟩ := hL_surj (0, f 0)
    obtain ⟨hcX1, hcX2⟩ := Prod.mk.inj hcX
    change (∑ x, cX x • x.1) = 0 at hcX1
    change (∑ x, cX x • f x.1) = f 0 at hcX2
    have hw₁ : pairWordEquiv e (cX, 0) ∈ crookedCode e f := by
      rw [mem_crookedCode_pairWordEquiv_iff]; simp [hcX1, hcX2]
    let cX' := cX + bitSingle (⟨y₁ + y₂, ha⟩ : { x : F // x ≠ 0 })
    let cY' : F → ZMod 2 := bitSingle y₁ + bitSingle y₂
    have hw₂ : pairWordEquiv e (cX', cY') ∈ crookedCode e f := by
      rw [mem_crookedCode_pairWordEquiv_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp only [cY', Pi.add_apply, Finset.sum_add_distrib, sum_bitSingle]; decide
      · simp only [cX', cY', Pi.add_apply, add_smul, Finset.sum_add_distrib,
          sum_bitSingle_smul, hcX1, zero_add]
      · simp only [cX', cY', Pi.add_apply, add_smul, Finset.sum_add_distrib,
          sum_bitSingle_smul, hcX2, hsum_f0]
    have hne : pairWordEquiv e (cX, 0) ≠ pairWordEquiv e (cX', cY') := fun heq ↦ by
      have h0 := congrFun (congrArg Prod.snd ((pairWordEquiv e).injective heq)) y₁
      simp [cY', bitSingle_eq_pi_single, hy12] at h0
    have h5 := hP.five_le_hammingDist hw₁ hw₂ hne
    rw [hammingDist_pairWordEquiv] at h5
    have hXle : hammingNorm (cX + cX') ≤ 1 := by
      have heq : cX + cX' = bitSingle ⟨y₁ + y₂, ha⟩ := by
        dsimp [cX']; rw [← add_assoc, add_self_zmodTwo_module, zero_add]
      rw [heq]; exact norm_bitSingle_le_one _
    have hYle : hammingNorm ((0 : F → ZMod 2) + cY') ≤ 2 := by
      rw [zero_add]; exact norm_two_bitSingles_le y₁ y₂
    omega
  have hpair_mem : ∀ {u v : F} (huv : u ≠ v), f u = f v →
      pairWordEquiv e
        (bitSingle ⟨u + v, fun h0 ↦ huv (CharTwo.add_eq_zero.mp h0)⟩,
         bitSingle u + bitSingle v) ∈ crookedCode e f := by
    intro u v huv hfuv
    rw [mem_crookedCode_pairWordEquiv_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, sum_bitSingle]; decide
    · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_bitSingle_smul]
    · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_bitSingle_smul,
        hfuv, CharTwo.add_self_eq_zero, zero_add]
  have hat_most_two : ∀ u v t : F, u ≠ v → u ≠ t → v ≠ t → ¬ (f u = f v ∧ f u = f t) := by
    rintro u v t huv hut hvt ⟨hfuv, hfut⟩
    have hw₁ := hpair_mem huv hfuv
    have hw₂ := hpair_mem hut hfut
    let xu : { x : F // x ≠ 0 } := ⟨u + v, fun h0 ↦ huv (CharTwo.add_eq_zero.mp h0)⟩
    let xt : { x : F // x ≠ 0 } := ⟨u + t, fun h0 ↦ hut (CharTwo.add_eq_zero.mp h0)⟩
    have hne : pairWordEquiv e (bitSingle xu, bitSingle u + bitSingle v) ≠
        pairWordEquiv e (bitSingle xt, bitSingle u + bitSingle t) := fun heq ↦ by
      have hv := congrFun (congrArg Prod.snd ((pairWordEquiv e).injective heq)) v
      simp [bitSingle_eq_pi_single, huv.symm, hvt] at hv
    have h5 := hP.five_le_hammingDist hw₁ hw₂ hne
    rw [hammingDist_pairWordEquiv] at h5
    change 5 ≤ hammingNorm (bitSingle xu + bitSingle xt) +
      hammingNorm ((bitSingle u + bitSingle v) + (bitSingle u + bitSingle t)) at h5
    have hXle := norm_two_bitSingles_le xu xt
    have hYeq : (bitSingle u + bitSingle v) + (bitSingle u + bitSingle t) =
        bitSingle v + bitSingle t := by
      ext y; simp only [Pi.add_apply]
      rw [add_comm (bitSingle u y) (bitSingle v y), add_assoc (bitSingle v y),
        ← add_assoc (bitSingle u y), add_self_zmodTwo_module, zero_add]
    have hYle : hammingNorm ((bitSingle u + bitSingle v) + (bitSingle u + bitSingle t)) ≤ 2 := by
      rw [hYeq]; exact norm_two_bitSingles_le v t
    omega
  by_contra hc
  set c : F := f 0
  let Img : Finset F := Finset.univ.image f
  have hcardF : Fintype.card F = 2 ^ n := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card]
  have hdisj_Img : Disjoint Img (Img.image (· + c)) := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz₂
    obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hw
    by_cases hy : y₁ = y₂
    · subst hy
      exact hc (add_left_cancel (hwz.trans (add_zero (f y₁)).symm))
    · apply hne_add_f0 y₁ y₂ hy
      rw [← hwz, add_comm (f y₂) c, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hImg_twice : 2 * Img.card ≤ 2 ^ n := by
    have hinj_c : Function.Injective (fun w : F ↦ w + c) := fun a b h ↦ add_right_cancel h
    have hunion := Finset.card_le_univ (Img ∪ Img.image (· + c))
    rw [Finset.card_union_of_disjoint hdisj_Img, Finset.card_image_of_injective Img hinj_c,
      hcardF] at hunion
    omega
  let fib : F → Finset F := fun w ↦ Finset.univ.filter (fun x : F ↦ f x = w)
  have hfib_le : ∀ w ∈ Img, (fib w).card ≤ 2 := by
    intro w _
    by_contra hgt2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (fib w).card)
    have hcard_er : 1 < ((fib w).erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
    obtain ⟨v, hv, t, ht, hvt⟩ := Finset.one_lt_card.mp hcard_er
    obtain ⟨hvu, hfv⟩ := Finset.mem_erase.mp hv
    obtain ⟨htu, hft⟩ := Finset.mem_erase.mp ht
    exact hat_most_two u v t hvu.symm htu.symm hvt
      ⟨(Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hfv).2.symm,
       (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hft).2.symm⟩
  have hsum_fib : (∑ w ∈ Img, (fib w).card) = 2 ^ n := by
    have h := (Finset.card_eq_sum_card_image f (Finset.univ : Finset F)).symm
    rwa [Finset.card_univ, hcardF] at h
  have hsum_bound : (∑ w ∈ Img, (fib w).card) ≤ 2 * Img.card :=
    (Finset.sum_le_sum hfib_le).trans_eq (by simp [mul_comm])
  have hImg_card : 2 * Img.card = 2 ^ n := by omega
  have hfib_eq_two : ∀ w ∈ Img, (fib w).card = 2 := by
    intro w hw
    by_contra hne2
    have hlt_sum : (∑ z ∈ Img, (fib z).card) < ∑ _ ∈ Img, 2 :=
      Finset.sum_lt_sum hfib_le ⟨w, hw, lt_of_le_of_ne (hfib_le w hw) hne2⟩
    simp only [Finset.sum_const, smul_eq_mul] at hlt_sum
    omega
  have hf0_mem : f 0 ∈ Img := Finset.mem_image_of_mem f (Finset.mem_univ 0)
  have h0_fib : (0 : F) ∈ fib (f 0) := by simp [fib]
  have her_f0 : 0 < ((fib (f 0)).erase 0).card := by
    rw [Finset.card_erase_of_mem h0_fib, hfib_eq_two (f 0) hf0_mem]; decide
  obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp her_f0
  obtain ⟨ha, ha_fib⟩ := Finset.mem_erase.mp ha_mem
  have hfa : f a = f 0 := (Finset.mem_filter.mp ha_fib).2
  have hpow8 : 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn3
  have her_Img : 0 < (Img.erase (f 0)).card := by
    rw [Finset.card_erase_of_mem hf0_mem]; omega
  obtain ⟨w₂, hw₂_er⟩ := Finset.card_pos.mp her_Img
  obtain ⟨hw₂_ne, hw₂_mem⟩ := Finset.mem_erase.mp hw₂_er
  obtain ⟨u₂, hu₂, v₂, hv₂, hu₂v₂⟩ :=
    Finset.one_lt_card.mp (by rw [hfib_eq_two w₂ hw₂_mem]; decide : 1 < (fib w₂).card)
  have hfu₂ : f u₂ = w₂ := (Finset.mem_filter.mp hu₂).2
  have hfv₂ : f v₂ = w₂ := (Finset.mem_filter.mp hv₂).2
  have h0u₂ : (0 : F) ≠ u₂ := fun h ↦ hw₂_ne (hfu₂.symm.trans (congrArg f h.symm))
  have h0v₂ : (0 : F) ≠ v₂ := fun h ↦ hw₂_ne (hfv₂.symm.trans (congrArg f h.symm))
  have hb : u₂ + v₂ ≠ 0 := fun h0 ↦ hu₂v₂ (CharTwo.add_eq_zero.mp h0)
  have hw_a := hpair_mem ha.symm hfa.symm
  have hw_b := hpair_mem hu₂v₂ (hfu₂.trans hfv₂.symm)
  by_cases hba : u₂ + v₂ = a
  · let xa : { x : F // x ≠ 0 } := ⟨0 + a, fun h0 ↦ ha.symm (CharTwo.add_eq_zero.mp h0)⟩
    let xb : { x : F // x ≠ 0 } := ⟨u₂ + v₂, hb⟩
    have hne : pairWordEquiv e (bitSingle xa, bitSingle 0 + bitSingle a) ≠
        pairWordEquiv e (bitSingle xb, bitSingle u₂ + bitSingle v₂) := fun heq ↦ by
      have h0_eval := congrFun (congrArg Prod.snd ((pairWordEquiv e).injective heq)) 0
      simp [bitSingle_eq_pi_single, ha.symm, h0u₂, h0v₂] at h0_eval
    have h5 := hP.five_le_hammingDist hw_a hw_b hne
    rw [hammingDist_pairWordEquiv] at h5
    have hsub_eq : xa = xb := Subtype.ext ((zero_add a).trans hba.symm)
    change 5 ≤ hammingNorm (bitSingle xa + bitSingle xb) +
      hammingNorm ((bitSingle 0 + bitSingle a) + (bitSingle u₂ + bitSingle v₂)) at h5
    rw [hsub_eq, add_self_zmodTwo_module, hammingNorm_zero, zero_add, ← add_assoc] at h5
    exact absurd (h5.trans (norm_four_bitSingles_le 0 a u₂ v₂)) (by decide)
  · have hab : a + (u₂ + v₂) ≠ 0 := fun h0 ↦ hba (CharTwo.add_eq_zero.mp h0).symm
    let xab : { x : F // x ≠ 0 } := ⟨a + (u₂ + v₂), hab⟩
    let xb : { x : F // x ≠ 0 } := ⟨u₂ + v₂, hb⟩
    let cX₄ : { x : F // x ≠ 0 } → ZMod 2 := bitSingle xab
    let cY₄ : F → ZMod 2 := (bitSingle 0 + bitSingle a) + (bitSingle u₂ + bitSingle v₂)
    have hw₄ : pairWordEquiv e (cX₄, cY₄) ∈ crookedCode e f := by
      rw [mem_crookedCode_pairWordEquiv_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp only [cY₄, Pi.add_apply, Finset.sum_add_distrib, sum_bitSingle]; decide
      · simp only [cX₄, cY₄, xab, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          sum_bitSingle_smul, zero_add]
      · simp only [cX₄, cY₄, xab, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          sum_bitSingle_smul, zero_add, hfa, hfu₂, hfv₂, CharTwo.add_self_eq_zero]
    have hne : pairWordEquiv e (cX₄, cY₄) ≠
        pairWordEquiv e (bitSingle xb, bitSingle u₂ + bitSingle v₂) := fun heq ↦ by
      have h0_eval := congrFun (congrArg Prod.snd ((pairWordEquiv e).injective heq)) 0
      simp [cY₄, bitSingle_eq_pi_single, ha.symm, h0u₂, h0v₂] at h0_eval
    have h5 := hP.five_le_hammingDist hw₄ hw_b hne
    rw [hammingDist_pairWordEquiv] at h5
    change 5 ≤ hammingNorm (bitSingle xab + bitSingle xb) +
      hammingNorm (cY₄ + (bitSingle u₂ + bitSingle v₂)) at h5
    have hXle := norm_two_bitSingles_le xab xb
    have hYeq : cY₄ + (bitSingle u₂ + bitSingle v₂) = bitSingle 0 + bitSingle a := by
      dsimp [cY₄]; rw [add_assoc, add_self_zmodTwo_module, add_zero]
    have hYle : hammingNorm (cY₄ + (bitSingle u₂ + bitSingle v₂)) ≤ 2 := by
      rw [hYeq]; exact norm_two_bitSingles_le 0 a
    omega

/-- If `crookedCode e f` is a Preparata-like code of length $2^{n + 1} - 1$, then $f$ is a
crooked function. -/
theorem isCrooked_of_isPreparataLikeCode_crookedCode
    (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) {f : F → F}
    (hP : IsPreparataLikeCode (n + 1) (crookedCode e f)) :
    FiniteField.IsCrooked f := by
  classical
  have : Finite F := Finite.of_equiv _ e.symm.toEquiv
  let _ : Fintype F := Fintype.ofFinite F
  have hn_ge2 : 3 ≤ n + 1 := hP.three_le_dim
  obtain ⟨k, hk⟩ := hP.even_of_subset_binaryHammingCode (crookedCode_subset_binaryHammingCode e f)
  have hn3 : 3 ≤ n := by omega
  have hodd : Odd n := ⟨k - 1, by omega⟩
  have hL_surj := surjective_crookedAuxLinearMap_of_isPreparataLikeCode e hP hn3 hodd
  have hf0 : f 0 = 0 := map_zero_of_isPreparataLikeCode_crookedCode e hP hn3 hL_surj
  have h0_mem : pairWordEquiv e (0, 0) ∈ crookedCode e f := by
    rw [mem_crookedCode_pairWordEquiv_iff]; simp [hf0]
  refine ⟨hf0, ?_, ?_⟩
  · intro x y z hxy hyz hxz hquad
    let cY : F → ZMod 2 := bitSingle x + bitSingle y + bitSingle z + bitSingle (x + y + z)
    have hw : pairWordEquiv e (0, cY) ∈ crookedCode e f := by
      rw [mem_crookedCode_pairWordEquiv_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp only [cY, Pi.add_apply, Finset.sum_add_distrib, sum_bitSingle]; decide
      · simp only [cY, Pi.zero_apply, zero_smul, Finset.sum_const_zero, Pi.add_apply,
          add_smul, Finset.sum_add_distrib, sum_bitSingle_smul, CharTwo.add_self_eq_zero]
      · simp only [cY, Pi.zero_apply, zero_smul, Finset.sum_const_zero, Pi.add_apply,
          add_smul, Finset.sum_add_distrib, sum_bitSingle_smul, CharTwo.add_self_eq_zero,
          hquad, hf0]
    have hx_sum : x ≠ x + y + z := fun h ↦ by
      have hyz0 : y + z = 0 := by
        rw [add_assoc] at h
        exact add_left_cancel (h.symm.trans (add_zero x).symm)
      exact hyz (CharTwo.add_eq_zero.mp hyz0)
    have hne : pairWordEquiv e (0, 0) ≠ pairWordEquiv e (0, cY) := fun heq ↦ by
      have hx_eval := congrFun (congrArg Prod.snd ((pairWordEquiv e).injective heq)) x
      simp [cY, bitSingle_eq_pi_single, hxy, hxz, hx_sum] at hx_eval
    have h5 := hP.five_le_hammingDist h0_mem hw hne
    rw [hammingDist_pairWordEquiv, add_zero, hammingNorm_zero, zero_add, zero_add] at h5
    exact absurd (h5.trans (norm_four_bitSingles_le x y z (x + y + z))) (by decide)
  · intro a ha x y z htrip
    let nzSingle : F → ({ u : F // u ≠ 0 } → ZMod 2) :=
      fun u ↦ if hu : u = 0 then 0 else bitSingle ⟨u, hu⟩
    have hnz_sum1 : ∀ u : F, (∑ w : { u : F // u ≠ 0 }, nzSingle u w • w.1) = u := fun u ↦ by
      by_cases hu : u = 0
      · simp [nzSingle, hu]
      · simp [nzSingle, hu, sum_bitSingle_smul]
    have hnz_sum2 : ∀ u : F, (∑ w : { u : F // u ≠ 0 }, nzSingle u w • f w.1) = f u := fun u ↦ by
      by_cases hu : u = 0
      · simp [nzSingle, hu, hf0]
      · simp [nzSingle, hu, sum_bitSingle_smul]
    have hnz_norm : ∀ u : F, hammingNorm (nzSingle u) ≤ 1 := fun u ↦ by
      by_cases hu : u = 0
      · simp [nzSingle, hu]
      · simpa [nzSingle, hu] using norm_bitSingle_le_one (⟨u, hu⟩ : { u : F // u ≠ 0 })
    obtain ⟨cX₁, hcX₁⟩ := hL_surj (z, 0)
    obtain ⟨hcX₁_1, hcX₁_2⟩ := Prod.mk.inj hcX₁
    change (∑ w, cX₁ w • w.1) = z at hcX₁_1
    change (∑ w, cX₁ w • f w.1) = 0 at hcX₁_2
    let cY₁ : F → ZMod 2 := bitSingle 0 + bitSingle z
    have hw₁ : pairWordEquiv e (cX₁, cY₁) ∈ crookedCode e f := by
      rw [mem_crookedCode_pairWordEquiv_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp only [cY₁, Pi.add_apply, Finset.sum_add_distrib, sum_bitSingle]; decide
      · simp only [cY₁, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          sum_bitSingle_smul, hcX₁_1, zero_add]
      · simp only [cY₁, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          sum_bitSingle_smul, hcX₁_2, zero_add, hf0, CharTwo.add_self_eq_zero]
    let cX₂ := cX₁ + nzSingle x + nzSingle (x + a)
    let cY₂ : F → ZMod 2 := cY₁ + bitSingle y + bitSingle (y + a)
    have hw₂ : pairWordEquiv e (cX₂, cY₂) ∈ crookedCode e f := by
      rw [mem_crookedCode_pairWordEquiv_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp only [cY₂, cY₁, Pi.add_apply, Finset.sum_add_distrib, sum_bitSingle]; decide
      · simp only [cX₂, cY₂, cY₁, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          sum_bitSingle_smul, hnz_sum1, hcX₁_1, zero_add]
        rw [add_assoc z x (x + a), CharTwo.add_cancel_left,
          add_assoc z y (y + a), CharTwo.add_cancel_left]
      · simp only [cX₂, cY₂, cY₁, Pi.add_apply, add_smul, Finset.sum_add_distrib,
          sum_bitSingle_smul, hnz_sum2, hcX₁_2, zero_add, hf0]
        rw [add_assoc z y (y + a), CharTwo.add_cancel_left]
        have hrearr : (f x + f (x + a)) + (f z + f y + f (y + a) + f (z + a)) =
            f x + f y + f z + f (x + a) + f (y + a) + f (z + a) := by ring
        exact CharTwo.add_eq_zero.mp (hrearr.trans htrip)
    have hya : y ≠ y + a := fun h ↦ ha (add_left_cancel (h.symm.trans (add_zero y).symm))
    have hne : pairWordEquiv e (cX₁, cY₁) ≠ pairWordEquiv e (cX₂, cY₂) := fun heq ↦ by
      have hy_eval := congrFun (congrArg Prod.snd ((pairWordEquiv e).injective heq)) y
      dsimp [cY₂] at hy_eval
      rw [add_assoc (cY₁ y)] at hy_eval
      have hy1 : bitSingle y y + bitSingle (y + a) y = 0 :=
        add_left_cancel (hy_eval.symm.trans (add_zero (cY₁ y)).symm)
      rw [bitSingle_apply_same, bitSingle_apply_of_ne hya, add_zero] at hy1
      exact one_ne_zero hy1
    have h5 := hP.five_le_hammingDist hw₁ hw₂ hne
    rw [hammingDist_pairWordEquiv] at h5
    have hXle : hammingNorm (cX₁ + cX₂) ≤ 2 := by
      rw [cancel_left_add_two cX₁ (nzSingle x) (nzSingle (x + a))]
      exact (norm_add_le _ _).trans (add_le_add (hnz_norm x) (hnz_norm (x + a)))
    have hYle : hammingNorm (cY₁ + cY₂) ≤ 2 := by
      rw [cancel_left_add_two cY₁ (bitSingle y) (bitSingle (y + a))]
      exact norm_two_bitSingles_le y (y + a)
    omega

/-- For $1 < n$, the binary code `crookedCode e f` of length $2^{n + 1} - 1$ is a Preparata-like
code if and only if $f : F \to F$ is crooked. -/
theorem isPreparataLikeCode_crookedCode_iff
    (e : F ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (hn : 1 < n) (f : F → F) :
    IsPreparataLikeCode (n + 1) (crookedCode e f) ↔ FiniteField.IsCrooked f :=
  ⟨isCrooked_of_isPreparataLikeCode_crookedCode e,
   isPreparataLikeCode_crookedCode_of_isCrooked e hn⟩

end CrookedCodeCharacterization

/-! ### Sharpness Counterexample at $n = 1$ and Positive $\mathbb{F}_8$ Witness -/

section SharpnessAndWitnesses

/-- Over $\mathbb{F}_2$ ($n = 1$), the code associated to $\mathrm{id} : \mathbb{F}_2 \to
\mathbb{F}_2$ consists solely of the zero codeword. -/
theorem crookedCode_id_zmodTwo_eq_singleton_zero
    (e : ZMod 2 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2)) :
    crookedCode e (id : ZMod 2 → ZMod 2) = {0} := by
  ext c
  rw [Set.mem_singleton_iff]
  constructor
  · intro hc
    obtain ⟨⟨cX, cY⟩, rfl⟩ := (pairWordEquiv e).surjective c
    obtain ⟨hpar, hsum1, hsum2⟩ :=
      (mem_crookedCode_pairWordEquiv_iff e (id : ZMod 2 → ZMod 2) cX cY).mp hc
    have hsub : (Finset.univ : Finset { x : ZMod 2 // x ≠ 0 }) = {⟨1, one_ne_zero⟩} := by
      ext ⟨x, hx⟩
      rcases zmodTwo_eq_zero_or_one x with rfl | rfl <;> [exact absurd rfl hx; simp]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    simp only [hsub, huniv, Finset.sum_singleton, Finset.sum_pair zero_ne_one, id_eq,
      smul_eq_mul, mul_one, mul_zero, zero_add] at hpar hsum1 hsum2
    have hcY1 : cY 1 = 0 := by rwa [hsum1, add_self_zmodTwo_module] at hsum2
    have hcY0 : cY 0 = 0 := by rwa [hcY1, add_zero] at hpar
    have hcX_zero : cX = 0 := by
      ext ⟨x, hx⟩
      rcases zmodTwo_eq_zero_or_one x with rfl | rfl
      · exact absurd rfl hx
      · exact hsum1.trans hcY1
    have hcY_zero : cY = 0 := by
      ext y; rcases zmodTwo_eq_zero_or_one y with rfl | rfl <;> [exact hcY0; exact hcY1]
    rw [hcX_zero, hcY_zero]
    exact map_zero (pairWordEquiv e)
  · rintro rfl
    rw [← map_zero (pairWordEquiv e)]
    exact (mem_crookedCode_pairWordEquiv_iff e (id : ZMod 2 → ZMod 2) 0 0).mpr (by simp)

/-- Sharpness at $n = 1$: over $\mathbb{F}_2$, the identity map is crooked whereas
`crookedCode e id` is not a Preparata-like code of length $2^2 - 1 = 3$. -/
theorem not_isPreparataLikeCode_crookedCode_id_zmodTwo
    (e : ZMod 2 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2)) :
    FiniteField.IsCrooked (id : ZMod 2 → ZMod 2) ∧
      ¬ IsPreparataLikeCode (1 + 1) (crookedCode e (id : ZMod 2 → ZMod 2)) :=
  ⟨FiniteField.isCrooked_id_zmod_two, fun hP ↦ absurd hP.three_le_dim (by decide)⟩

/-- Closed $n = 1$ counterexample specialized to the canonical $\mathbb{F}_2$-linear equivalence
`ZMod 2 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2)`. -/
theorem not_isPreparataLikeCode_crookedCode_id_zmodTwo_canonical :
    FiniteField.IsCrooked (id : ZMod 2 → ZMod 2) ∧
      ¬ IsPreparataLikeCode (1 + 1)
        (crookedCode (LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2)).symm
          (id : ZMod 2 → ZMod 2)) :=
  not_isPreparataLikeCode_crookedCode_id_zmodTwo _

/-- Concrete intended-domain witness over $\mathbb{F}_8 = \mathrm{GaloisField}\, 2\, 3$: the Gold
crooked function $x \mapsto x^3$ produces a Preparata-like code of length $15$ ($2^8 = 256$
codewords, minimum distance $5$) contained in `TauCeti.binaryHammingCode 4`. -/
theorem exists_preparataLike_crookedCode_galoisField_three :
    ∃ e : GaloisField 2 3 ≃ₗ[ZMod 2] (Fin 3 → ZMod 2),
      IsPreparataLikeCode 4
        (crookedCode e (FiniteField.goldFunction (F := GaloisField 2 3) 1)) ∧
      crookedCode e (FiniteField.goldFunction (F := GaloisField 2 3) 1) ⊆
        (TauCeti.binaryHammingCode 4 : Set (TauCeti.NonzeroBitVec 4 → ZMod 2)) := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) =
      Module.finrank (ZMod 2) (Fin 3 → ZMod 2) :=
    (GaloisField.finrank 2 (by decide)).trans (Module.finrank_fin_fun (ZMod 2)).symm
  let e : GaloisField 2 3 ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) := LinearEquiv.ofFinrankEq _ _ hfin
  exact ⟨e, isPreparataLikeCode_crookedCode_of_isCrooked e (by decide)
    FiniteField.isQuadraticCrooked_goldFunction_galoisField_three.1,
    crookedCode_subset_binaryHammingCode e _⟩

end SharpnessAndWitnesses

end Papers.arxiv_2508_19901

end
