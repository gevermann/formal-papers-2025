module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Wood, "Exploring Commutative Matrix
   Multiplication Schemes via Flip Graphs", arXiv:2506.22113, https://arxiv.org/abs/2506.22113.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2506_22113.BilinearMap
public import Papers.arxiv_2506_22113.CommFlip
public import Papers.arxiv_2506_22113.Defs
public import Papers.arxiv_2506_22113.NonCommFlip
public import Papers.arxiv_2506_22113.Rosowski

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Makarov-Like Matrix Multiplication Tensors, Schemes, and Combination (Sections 3.1 & 3.3)

This module formalizes Section 3.1 (*Extending Marakov's idea*, Definition 3.1, `main.tex:265-303`)
and Section 3.3 (*Combination*, `main.tex:346-349`) of Isaac Wood's `arXiv:2506.22113` (note that
the paper spells O. M. Makarov's surname as *Marakov*), unconditionally under standard Lean axioms:

* **Repaired Definition 3.1** (`MakarovLeftSpace`, `MakarovRightSpace`, `MakarovTensorSpace`,
  `makarovTensor`, `MakarovScheme`, `standardMakarovScheme`): partitioning the matrix entries so
  that $V'_1$ is spanned by $\{a_{ij} : j\text{ odd}\} \cup \{b_{jk} : j\text{ even}\}$ (dimension
  $l\lceil m/2\rceil + \lfloor m/2\rfloor n$) and $V'_2$ is spanned by
  $\{a_{ij} : j\text{ even}\} \cup \{b_{jk} : j\text{ odd}\}$ (dimension
  $l\lfloor m/2\rfloor + \lceil m/2\rceil n$), ensuring every summand of $\mathcal{V}_{l,m,n}$
  lies in $V'_1 \otimes V'_2 \otimes V'_3$.
* **Literal Definition 3.1 partition counterexample** (`literal_def31_partition_inconsistent`):
  verifying that the literal parity assignment in `main.tex:285-291` places both factors of
  $a_{i1} \otimes b_{1k}$ in $V'_2$ and both factors of $b_{2k} \otimes a_{i2}$ in $V'_1$.
* **Embedding into commutative schemes & Section 3.3 combination** (`makarovToCommMap`,
  `makarovToCommMap_makarovTensor`, `makarovSchemeToComm`, `commTensorRank_le_makarovTensorRank`,
  `MakarovScheme.eval_eq_mul`): every `(l, m, n)` Makarov-like scheme maps rank-preservingly to an
  `(l, m, n)` commutative scheme, giving a valid starting vertex in the commutative flip graph and
  computing exact matrix multiplication over every commutative `F`-algebra.
* **Extension (`main.tex:302`) and flip-graph connectivity (`main.tex:300`)**:
  `extendMakarovScheme` lifts `(l, m, n)` to `(l + 1, m, n)` at cost `+ m * n`, and
  `makarovFlipGraph_connected`, `adaptiveMakarovFlipGraph_connected`, and
  `adaptiveMakarovFlipGraph_strongly_connected` establish weak and strong connectivity of the
  Makarov-like flip graphs over every field `F` (including `ZMod 2`).
* **Non-degenerate intended-domain witnesses**: concrete witnesses on `(2, 2, 2)` and `(3, 3, 3)`
  over `ZMod 2` and `ℚ` confirming non-vacuity of all headline structures and theorems.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2506_22113

/-! ### Repaired Makarov-like spaces, tensor `𝒱_{l,m,n}`, and schemes (Definition 3.1) -/

section MakarovDefs

variable (F : Type*) [Field F]

/-- Left factor space $V'_{1,l,m,n}$ of Definition 3.1 (repaired, `main.tex:284-298`), spanned by
$\{a_{ij} : 1 \le j \le m,\; j\text{ odd}\}$ (0-based `2 * r`) and
$\{b_{jk} : 1 \le j \le m,\; j\text{ even}\}$ (0-based `2 * r + 1`), of dimension
$l \lceil m/2 \rceil + \lfloor m/2 \rfloor n$. -/
abbrev MakarovLeftSpace (l m n : ℕ) :=
  Matrix (Fin l) (Fin ((m + 1) / 2)) F × Matrix (Fin (m / 2)) (Fin n) F

/-- Right factor space $V'_{2,l,m,n}$ of Definition 3.1 (repaired, `main.tex:284-298`), spanned by
$\{a_{ij} : 1 \le j \le m,\; j\text{ even}\}$ (0-based `2 * r + 1`) and
$\{b_{jk} : 1 \le j \le m,\; j\text{ odd}\}$ (0-based `2 * r`), of dimension
$l \lfloor m/2 \rfloor + \lceil m/2 \rceil n$. -/
abbrev MakarovRightSpace (l m n : ℕ) :=
  Matrix (Fin l) (Fin (m / 2)) F × Matrix (Fin ((m + 1) / 2)) (Fin n) F

/-- Output factor space $V'_{3,n,l} = \mathbb{F}^{n \times l}$ of Definition 3.1. -/
abbrev MakarovOutputSpace (n l : ℕ) :=
  Matrix (Fin n) (Fin l) F

/-- Ambient 3-tensor space $V'_1 \otimes V'_2 \otimes V'_3$ for `(l, m, n)` Makarov-like schemes. -/
abbrev MakarovTensorSpace (l m n : ℕ) :=
  MakarovLeftSpace F l m n ⊗[F] MakarovRightSpace F l m n ⊗[F] MakarovOutputSpace F n l

/-- Basis element $a_{i, 2r+1} \in V'_1$ (1-based odd inner index). -/
abbrev makarovUnitAOdd (l m n : ℕ) (i : Fin l) (r : Fin ((m + 1) / 2)) :
    MakarovLeftSpace F l m n :=
  (matUnit F i r, 0)

/-- Basis element $b_{2r+2, k} \in V'_1$ (1-based even inner index). -/
abbrev makarovUnitBEven (l m n : ℕ) (r : Fin (m / 2)) (k : Fin n) :
    MakarovLeftSpace F l m n :=
  (0, matUnit F r k)

/-- Basis element $a_{i, 2r+2} \in V'_2$ (1-based even inner index). -/
abbrev makarovUnitAEven (l m n : ℕ) (i : Fin l) (r : Fin (m / 2)) :
    MakarovRightSpace F l m n :=
  (matUnit F i r, 0)

/-- Basis element $b_{2r+1, k} \in V'_2$ (1-based odd inner index). -/
abbrev makarovUnitBOdd (l m n : ℕ) (r : Fin ((m + 1) / 2)) (k : Fin n) :
    MakarovRightSpace F l m n :=
  (0, matUnit F r k)

/-- The `(l, m, n)` Makarov-like matrix multiplication tensor $\mathcal{V}_{l,m,n}$
(Definition 3.1, `main.tex:292-296`):
$$\sum_{i,k} \left(\sum_{j\text{ odd}} a_{ij} \otimes b_{jk} \otimes c_{ki}
  + \sum_{j\text{ even}} b_{jk} \otimes a_{ij} \otimes c_{ki}\right).$$ -/
noncomputable def makarovTensor (l m n : ℕ) : MakarovTensorSpace F l m n :=
  ∑ i : Fin l, ∑ k : Fin n,
    ((∑ r : Fin ((m + 1) / 2),
        pureTensor F (makarovUnitAOdd F l m n i r) (makarovUnitBOdd F l m n r k) (matUnit F k i)) +
      (∑ r : Fin (m / 2),
        pureTensor F (makarovUnitBEven F l m n r k)
          (makarovUnitAEven F l m n i r) (matUnit F k i)))

/-- Explicit expansion of `makarovTensor F l m n`. -/
theorem makarovTensor_eq_sum (l m n : ℕ) :
    makarovTensor F l m n =
      ∑ i : Fin l, ∑ k : Fin n,
        ((∑ r : Fin ((m + 1) / 2),
            pureTensor F (makarovUnitAOdd F l m n i r)
              (makarovUnitBOdd F l m n r k) (matUnit F k i)) +
          (∑ r : Fin (m / 2),
            pureTensor F (makarovUnitBEven F l m n r k)
              (makarovUnitAEven F l m n i r) (matUnit F k i))) := by
  rfl

/-- An `(l, m, n)` Makarov-like scheme (Definition 3.1, `main.tex:297`). -/
abbrev MakarovScheme (l m n : ℕ) :=
  TensorScheme F (makarovTensor F l m n)

/-- The standard `(l, m, n)` Makarov-like scheme of rank `l * m * n`. -/
noncomputable def standardMakarovScheme (l m n : ℕ) : MakarovScheme F l m n :=
  let oddTerms := (Finset.univ : Finset (Fin l × Fin n × Fin ((m + 1) / 2))).val.map fun p ↦
    pureTensor F (makarovUnitAOdd F l m n p.1 p.2.2)
      (makarovUnitBOdd F l m n p.2.2 p.2.1) (matUnit F p.2.1 p.1)
  let evenTerms := (Finset.univ : Finset (Fin l × Fin n × Fin (m / 2))).val.map fun p ↦
    pureTensor F (makarovUnitBEven F l m n p.2.2 p.2.1)
      (makarovUnitAEven F l m n p.1 p.2.2) (matUnit F p.2.1 p.1)
  { terms := oddTerms + evenTerms
    isRankOne := by
      intro t ht
      rcases Multiset.mem_add.1 ht with ht | ht <;>
        rcases Multiset.mem_map.1 ht with ⟨_, _, rfl⟩ <;>
        exact isRankOne_pureTensor F _ _ _
    sum_eq := by
      rw [Multiset.sum_add, makarovTensor_eq_sum]
      have h1 : oddTerms.sum = ∑ i : Fin l, ∑ k : Fin n, ∑ r : Fin ((m + 1) / 2),
          pureTensor F (makarovUnitAOdd F l m n i r)
            (makarovUnitBOdd F l m n r k) (matUnit F k i) := by
        change ∑ p : Fin l × Fin n × Fin ((m + 1) / 2), _ = _
        simp only [Fintype.sum_prod_type]
      have h2 : evenTerms.sum = ∑ i : Fin l, ∑ k : Fin n, ∑ r : Fin (m / 2),
          pureTensor F (makarovUnitBEven F l m n r k)
            (makarovUnitAEven F l m n i r) (matUnit F k i) := by
        change ∑ p : Fin l × Fin n × Fin (m / 2), _ = _
        simp only [Fintype.sum_prod_type]
      rw [h1, h2]
      simp only [Finset.sum_add_distrib] }

/-- The standard `(l, m, n)` Makarov-like scheme has rank `l * m * n`. -/
@[simp]
theorem standardMakarovScheme_rank (l m n : ℕ) :
    (standardMakarovScheme F l m n).rank = l * m * n := by
  simp only [standardMakarovScheme, TensorScheme.rank_eq_card, Multiset.card_add,
    Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hm : (m + 1) / 2 + m / 2 = m := by omega
  calc l * (n * ((m + 1) / 2)) + l * (n * (m / 2))
      = l * n * ((m + 1) / 2 + m / 2) := by ring
    _ = l * n * m := by rw [hm]
    _ = l * m * n := by ring

end MakarovDefs

/-! ### Counterexample to literal Definition 3.1's parity assignment (`main.tex:285-291`) -/

/-- Counterexample showing that the literal parity sets written in Definition 3.1
(`main.tex:285-291`), which put `{a_{ij} : j even} ∪ {b_{jk} : j even}` in `V'_1` and
`{a_{ij} : j odd} ∪ {b_{jk} : j odd}` in `V'_2`, fail to place the summands of `𝒱_{l,m,n}`
in `V'_1 ⊗ V'_2 ⊗ V'_3`: for `j = 1` (odd) both `a_{11}` and `b_{11}` lie in literal `V'_2` (not
`V'_1`), for `j = 2` (even) both `b_{21}` and `a_{12}` lie in literal `V'_1` (not `V'_2`), and the
literal dimensions `l * (m / 2)` and `(m / 2) * n` strictly undercount the stated generating sets
at `(l, m, n) = (2, 2, 2)`. -/
theorem literal_def31_partition_inconsistent :
    let inLiteralV1 : CommInputIdx 2 2 2 → Prop
      | Sum.inl (_, j) => Even (j.val + 1)
      | Sum.inr (j, _) => Even (j.val + 1)
    let inLiteralV2 : CommInputIdx 2 2 2 → Prop
      | Sum.inl (_, j) => Odd (j.val + 1)
      | Sum.inr (j, _) => Odd (j.val + 1)
    (¬ inLiteralV1 (Sum.inl (0, 0)) ∧ inLiteralV2 (Sum.inl (0, 0)) ∧
      inLiteralV2 (Sum.inr (0, 0))) ∧
    (inLiteralV1 (Sum.inr (1, 0)) ∧ inLiteralV1 (Sum.inl (0, 1)) ∧
      ¬ inLiteralV2 (Sum.inl (0, 1))) ∧
    (2 * (2 / 2) < 2 * ((2 + 1) / 2) + (2 / 2) * 2) := by
  dsimp only
  decide

/-! ### Embedding Makarov-like schemes into commutative schemes (Sections 3.1 & 3.3) -/

section MakarovToComm

variable (F : Type*) [Field F]

private lemma sum_fin_split_even_odd {M : Type*} [AddCommMonoid M] (m : ℕ) (f : Fin m → M) :
    ∑ j : Fin m, f j =
      (∑ r : Fin ((m + 1) / 2), f ⟨2 * r.val, by omega⟩) +
      (∑ r : Fin (m / 2), f ⟨2 * r.val + 1, by omega⟩) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (k + k + 1) / 2 = k := by omega
      have h3 : (k + k) / 2 = k := by omega
      rw [Fin.sum_univ_castSucc, ih (fun j ↦ f j.castSucc)]
      have hL : ∑ r : Fin ((k + k + 1 + 1) / 2), f ⟨2 * r.val, by omega⟩ =
          (∑ r : Fin ((k + k + 1) / 2), f (⟨2 * r.val, by omega⟩ : Fin (k + k)).castSucc) +
            f (Fin.last (k + k)) := by
        have heq := Fintype.sum_equiv (finCongr h1)
          (fun r : Fin ((k + k + 1 + 1) / 2) ↦ f ⟨2 * r.val, by omega⟩)
          (fun r : Fin (k + 1) ↦ f ⟨2 * r.val, by omega⟩)
          (fun r ↦ by simp)
        rw [heq, Fin.sum_univ_castSucc]
        congr 1
        · exact (Fintype.sum_equiv (finCongr h2)
            (fun r : Fin ((k + k + 1) / 2) ↦ f (⟨2 * r.val, by omega⟩ : Fin (k + k)).castSucc)
            (fun r : Fin k ↦ f ⟨2 * r.castSucc.val, by omega⟩)
            (fun r ↦ by simp [Fin.castSucc_mk])).symm
        · congr 1; apply Fin.ext; simp [Fin.last]; omega
      have hR : ∑ r : Fin ((k + k + 1) / 2), f ⟨2 * r.val + 1, by omega⟩ =
          ∑ r : Fin ((k + k) / 2), f (⟨2 * r.val + 1, by omega⟩ : Fin (k + k)).castSucc :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ fun r ↦ by simp [Fin.castSucc_mk]
      rw [hL, hR, add_right_comm]
    · have h1 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h3 : (2 * k + 1) / 2 = k := by omega
      rw [Fin.sum_univ_castSucc, ih (fun j ↦ f j.castSucc)]
      have hL : ∑ r : Fin ((2 * k + 1 + 1 + 1) / 2), f ⟨2 * r.val, by omega⟩ =
          ∑ r : Fin ((2 * k + 1 + 1) / 2),
            f (⟨2 * r.val, by omega⟩ : Fin (2 * k + 1)).castSucc :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ fun r ↦ by simp [Fin.castSucc_mk]
      have hR : ∑ r : Fin ((2 * k + 1 + 1) / 2), f ⟨2 * r.val + 1, by omega⟩ =
          (∑ r : Fin ((2 * k + 1) / 2),
              f (⟨2 * r.val + 1, by omega⟩ : Fin (2 * k + 1)).castSucc) +
            f (Fin.last (2 * k + 1)) := by
        have heq := Fintype.sum_equiv (finCongr h2)
          (fun r : Fin ((2 * k + 1 + 1) / 2) ↦ f ⟨2 * r.val + 1, by omega⟩)
          (fun r : Fin (k + 1) ↦ f ⟨2 * r.val + 1, by omega⟩)
          (fun r ↦ by simp)
        rw [heq, Fin.sum_univ_castSucc]
        congr 1
        exact (Fintype.sum_equiv (finCongr h3)
          (fun r : Fin ((2 * k + 1) / 2) ↦
            f (⟨2 * r.val + 1, by omega⟩ : Fin (2 * k + 1)).castSucc)
          (fun r : Fin k ↦ f ⟨2 * r.castSucc.val + 1, by omega⟩)
          (fun r ↦ by simp [Fin.castSucc_mk])).symm
      rw [hL, hR, add_assoc]

/-- Linear embedding of `MakarovLeftSpace F l m n` into `CommInputSpace F l m n`. -/
def makarovLeftToComm (l m n : ℕ) :
    MakarovLeftSpace F l m n →ₗ[F] CommInputSpace F l m n where
  toFun u :=
    (Matrix.of fun i j ↦ if h : j.val % 2 = 0 then u.1 i ⟨j.val / 2, by omega⟩ else 0,
     Matrix.of fun j k ↦ if h : j.val % 2 = 1 then u.2 ⟨j.val / 2, by omega⟩ k else 0)
  map_add' u v := by
    ext i j
    · simp only [Prod.fst_add, Matrix.add_apply, Matrix.of_apply]
      split_ifs <;> simp
    · simp only [Prod.snd_add, Matrix.add_apply, Matrix.of_apply]
      split_ifs <;> simp
  map_smul' c u := by
    ext i j
    · simp only [Prod.smul_fst, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp
    · simp only [Prod.smul_snd, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp

/-- Linear embedding of `MakarovRightSpace F l m n` into `CommInputSpace F l m n`. -/
def makarovRightToComm (l m n : ℕ) :
    MakarovRightSpace F l m n →ₗ[F] CommInputSpace F l m n where
  toFun u :=
    (Matrix.of fun i j ↦ if h : j.val % 2 = 1 then u.1 i ⟨j.val / 2, by omega⟩ else 0,
     Matrix.of fun j k ↦ if h : j.val % 2 = 0 then u.2 ⟨j.val / 2, by omega⟩ k else 0)
  map_add' u v := by
    ext i j
    · simp only [Prod.fst_add, Matrix.add_apply, Matrix.of_apply]
      split_ifs <;> simp
    · simp only [Prod.snd_add, Matrix.add_apply, Matrix.of_apply]
      split_ifs <;> simp
  map_smul' c u := by
    ext i j
    · simp only [Prod.smul_fst, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp
    · simp only [Prod.smul_snd, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp

private lemma makarovLeftToComm_AOdd (l m n : ℕ) (i : Fin l) (r : Fin ((m + 1) / 2)) :
    makarovLeftToComm F l m n (makarovUnitAOdd F l m n i r) =
      commMatUnitA F l m n i ⟨2 * r.val, by omega⟩ := by
  ext a b
  · simp only [makarovLeftToComm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      makarovUnitAOdd, matUnit_apply]
    by_cases h1 : b.val % 2 = 0
    · simp only [h1, ↓reduceDIte]
      have hiff : (i = a ∧ r = ⟨b.val / 2, by omega⟩) ↔
          (i = a ∧ (⟨2 * r.val, by omega⟩ : Fin m) = b) := by
        constructor <;> rintro ⟨rfl, h⟩ <;> refine ⟨rfl, Fin.ext ?_⟩ <;>
          have hv := congrArg Fin.val h <;> simp only at hv ⊢ <;> omega
      simp [hiff]
    · simp only [h1, ↓reduceDIte]
      have hne : ¬ (i = a ∧ (⟨2 * r.val, by omega⟩ : Fin m) = b) := by
        rintro ⟨_, h⟩; have hv := congrArg Fin.val h; simp only at hv; omega
      simp [hne]
  · simp only [makarovLeftToComm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      makarovUnitAOdd, Matrix.zero_apply]
    split_ifs <;> rfl

private lemma makarovLeftToComm_BEven (l m n : ℕ) (r : Fin (m / 2)) (k : Fin n) :
    makarovLeftToComm F l m n (makarovUnitBEven F l m n r k) =
      commMatUnitB F l m n ⟨2 * r.val + 1, by omega⟩ k := by
  ext a b
  · simp only [makarovLeftToComm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      makarovUnitBEven, Matrix.zero_apply]
    split_ifs <;> rfl
  · simp only [makarovLeftToComm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      makarovUnitBEven, matUnit_apply]
    by_cases h1 : a.val % 2 = 1
    · simp only [h1, ↓reduceDIte]
      have hiff : (r = ⟨a.val / 2, by omega⟩ ∧ k = b) ↔
          ((⟨2 * r.val + 1, by omega⟩ : Fin m) = a ∧ k = b) := by
        constructor <;> rintro ⟨h, rfl⟩ <;> refine ⟨Fin.ext ?_, rfl⟩ <;>
          have hv := congrArg Fin.val h <;> simp only at hv ⊢ <;> omega
      simp [hiff]
    · simp only [h1, ↓reduceDIte]
      have hne : ¬ ((⟨2 * r.val + 1, by omega⟩ : Fin m) = a ∧ k = b) := by
        rintro ⟨h, _⟩; have hv := congrArg Fin.val h; simp only at hv; omega
      simp [hne]

private lemma makarovRightToComm_BOdd (l m n : ℕ) (r : Fin ((m + 1) / 2)) (k : Fin n) :
    makarovRightToComm F l m n (makarovUnitBOdd F l m n r k) =
      commMatUnitB F l m n ⟨2 * r.val, by omega⟩ k := by
  ext a b
  · simp only [makarovRightToComm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      makarovUnitBOdd, Matrix.zero_apply]
    split_ifs <;> rfl
  · simp only [makarovRightToComm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      makarovUnitBOdd, matUnit_apply]
    by_cases h1 : a.val % 2 = 0
    · simp only [h1, ↓reduceDIte]
      have hiff : (r = ⟨a.val / 2, by omega⟩ ∧ k = b) ↔
          ((⟨2 * r.val, by omega⟩ : Fin m) = a ∧ k = b) := by
        constructor <;> rintro ⟨h, rfl⟩ <;> refine ⟨Fin.ext ?_, rfl⟩ <;>
          have hv := congrArg Fin.val h <;> simp only at hv ⊢ <;> omega
      simp [hiff]
    · simp only [h1, ↓reduceDIte]
      have hne : ¬ ((⟨2 * r.val, by omega⟩ : Fin m) = a ∧ k = b) := by
        rintro ⟨h, _⟩; have hv := congrArg Fin.val h; simp only at hv; omega
      simp [hne]

private lemma makarovRightToComm_AEven (l m n : ℕ) (i : Fin l) (r : Fin (m / 2)) :
    makarovRightToComm F l m n (makarovUnitAEven F l m n i r) =
      commMatUnitA F l m n i ⟨2 * r.val + 1, by omega⟩ := by
  ext a b
  · simp only [makarovRightToComm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      makarovUnitAEven, matUnit_apply]
    by_cases h1 : b.val % 2 = 1
    · simp only [h1, ↓reduceDIte]
      have hiff : (i = a ∧ r = ⟨b.val / 2, by omega⟩) ↔
          (i = a ∧ (⟨2 * r.val + 1, by omega⟩ : Fin m) = b) := by
        constructor <;> rintro ⟨rfl, h⟩ <;> refine ⟨rfl, Fin.ext ?_⟩ <;>
          have hv := congrArg Fin.val h <;> simp only at hv ⊢ <;> omega
      simp [hiff]
    · simp only [h1, ↓reduceDIte]
      have hne : ¬ (i = a ∧ (⟨2 * r.val + 1, by omega⟩ : Fin m) = b) := by
        rintro ⟨_, h⟩; have hv := congrArg Fin.val h; simp only at hv; omega
      simp [hne]
  · simp only [makarovRightToComm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      makarovUnitAEven, Matrix.zero_apply]
    split_ifs <;> rfl

/-- Canonical linear map from `MakarovTensorSpace F l m n` to `CommMatMulTensorSpace F l m n`,
sending `u ⊗ v ⊗ w` to `makarovLeftToComm u ⊗ makarovRightToComm v ⊗ w + S`. -/
noncomputable def makarovToCommMap (l m n : ℕ) :
    MakarovTensorSpace F l m n →ₗ[F] CommMatMulTensorSpace F l m n :=
  liftTensor3 F
    (LinearMap.mk₂' F F
      (fun u v ↦
        { toFun := fun w ↦
            commPure F (makarovLeftToComm F l m n u) (makarovRightToComm F l m n v) w
          map_add' := fun w₁ w₂ ↦ by simp [commPure_add_right]
          map_smul' := fun r w ↦ by simp [commPure_smul_right] })
      (fun u₁ u₂ v ↦ by ext w; simp [map_add, commPure_add_left])
      (fun r u v ↦ by ext w; simp [map_smul, commPure_smul_left])
      (fun u v₁ v₂ ↦ by ext w; simp [map_add, commPure_add_mid])
      (fun r u v ↦ by ext w; simp [map_smul, commPure_smul_mid]))

/-- Evaluation of `makarovToCommMap` on a pure tensor. -/
@[simp]
theorem makarovToCommMap_pureTensor (l m n : ℕ)
    (u : MakarovLeftSpace F l m n) (v : MakarovRightSpace F l m n)
    (w : MakarovOutputSpace F n l) :
    makarovToCommMap F l m n (pureTensor F u v w) =
      commPure F (makarovLeftToComm F l m n u) (makarovRightToComm F l m n v) w := by
  simp [makarovToCommMap]

/-- `makarovToCommMap` sends the Makarov-like tensor `𝒱_{l,m,n}` to the commutative matrix
multiplication tensor `ℳ'_{l,m,n}`. -/
theorem makarovToCommMap_makarovTensor (l m n : ℕ) :
    makarovToCommMap F l m n (makarovTensor F l m n) = commMatMulTensor F l m n := by
  rw [makarovTensor_eq_sum, commMatMulTensor_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [map_sum, map_add, makarovToCommMap_pureTensor, makarovLeftToComm_AOdd,
    makarovRightToComm_BOdd, makarovLeftToComm_BEven, makarovRightToComm_AEven]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hswap : ∀ r : Fin (m / 2),
      commPure F (commMatUnitB F l m n ⟨2 * r.val + 1, by omega⟩ k)
        (commMatUnitA F l m n i ⟨2 * r.val + 1, by omega⟩) (matUnit F k i) =
      commPure F (commMatUnitA F l m n i ⟨2 * r.val + 1, by omega⟩)
        (commMatUnitB F l m n ⟨2 * r.val + 1, by omega⟩ k) (matUnit F k i) := fun r ↦
    commPure_swap F _ _ _
  simp only [hswap]
  exact (sum_fin_split_even_odd m (fun j : Fin m ↦
    commPure F (commMatUnitA F l m n i j) (commMatUnitB F l m n j k) (matUnit F k i))).symm

/-- **Section 3.3 Combination map** (`main.tex:346-349`): converts any `(l, m, n)` Makarov-like
scheme into an `(l, m, n)` commutative scheme of the exact same rank, providing a starting vertex
for the commutative flip graph search. -/
noncomputable def makarovSchemeToComm {l m n : ℕ} (S : MakarovScheme F l m n) :
    CommMatMulScheme F l m n where
  terms := S.terms.map (makarovToCommMap F l m n)
  isRankOne := by
    intro x hx
    rcases Multiset.mem_map.1 hx with ⟨t, ht, rfl⟩
    rcases (isRankOne_iff F).1 (S.isRankOne t ht) with ⟨u, v, w, rfl⟩
    rw [makarovToCommMap_pureTensor]
    exact isCommRankOne_commPure F _ _ _
  sum_eq := by
    rw [← map_multiset_sum, S.sum_eq, makarovToCommMap_makarovTensor]

/-- `makarovSchemeToComm` preserves the scheme rank. -/
@[simp]
theorem makarovSchemeToComm_rank {l m n : ℕ} (S : MakarovScheme F l m n) :
    (makarovSchemeToComm F S).rank = S.rank := by
  simp [makarovSchemeToComm, CommTensorScheme.rank_eq_card, TensorScheme.rank_eq_card]

/-- **Section 3.1 rank upper bound** (`main.tex:300`): the commutative matrix multiplication tensor
rank is bounded above by the standard tensor rank of the Makarov-like tensor `𝒱_{l,m,n}`. -/
theorem commTensorRank_le_makarovTensorRank (l m n : ℕ) :
    commTensorRank F (commMatMulTensor F l m n) ≤ tensorRank F (makarovTensor F l m n) := by
  rcases exists_tensorScheme_rank_eq F (makarovTensor F l m n) with ⟨S, hS⟩
  calc commTensorRank F (commMatMulTensor F l m n)
      ≤ (makarovSchemeToComm F S).rank := (makarovSchemeToComm F S).commTensorRank_le_rank
    _ = S.rank := makarovSchemeToComm_rank F S
    _ = tensorRank F (makarovTensor F l m n) := hS

/-- Every `(l, m, n)` Makarov-like scheme evaluates via `makarovSchemeToComm` to exact matrix
multiplication `A * B` over every commutative `F`-algebra `R`. -/
theorem MakarovScheme.eval_eq_mul {R : Type*} [CommRing R] [Algebra F R] {l m n : ℕ}
    (S : MakarovScheme F l m n) (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) :
    ((makarovSchemeToComm F S).terms.map (evalCommTensor F A B)).sum = A * B :=
  (makarovSchemeToComm F S).eval_eq_mul F A B

end MakarovToComm

/-! ### Extension `(l, m, n) → (l + 1, m, n)` (`main.tex:302`) -/

section MakarovExtension

variable (F : Type*) [Field F]

private def embedMakarovLeft (l m n : ℕ) :
    MakarovLeftSpace F l m n →ₗ[F] MakarovLeftSpace F (l + 1) m n where
  toFun u :=
    (Matrix.of fun i r ↦ Fin.lastCases 0 (fun i' ↦ u.1 i' r) i, u.2)
  map_add' u v := by
    ext i r
    · refine Fin.lastCases (by simp) (fun i' ↦ by simp) i
    · rfl
  map_smul' c u := by
    ext i r
    · refine Fin.lastCases (by simp) (fun i' ↦ by simp) i
    · rfl

private def embedMakarovRight (l m n : ℕ) :
    MakarovRightSpace F l m n →ₗ[F] MakarovRightSpace F (l + 1) m n where
  toFun u :=
    (Matrix.of fun i r ↦ Fin.lastCases 0 (fun i' ↦ u.1 i' r) i, u.2)
  map_add' u v := by
    ext i r
    · refine Fin.lastCases (by simp) (fun i' ↦ by simp) i
    · rfl
  map_smul' c u := by
    ext i r
    · refine Fin.lastCases (by simp) (fun i' ↦ by simp) i
    · rfl

private def embedMakarovOutput (n l : ℕ) :
    MakarovOutputSpace F n l →ₗ[F] MakarovOutputSpace F n (l + 1) where
  toFun C := Matrix.of fun k i ↦ Fin.lastCases 0 (fun i' ↦ C k i') i
  map_add' C₁ C₂ := by
    ext k i; refine Fin.lastCases (by simp) (fun i' ↦ by simp) i
  map_smul' c C := by
    ext k i; refine Fin.lastCases (by simp) (fun i' ↦ by simp) i

private noncomputable def embedMakarovTensor (l m n : ℕ) :
    MakarovTensorSpace F l m n →ₗ[F] MakarovTensorSpace F (l + 1) m n :=
  liftTensor3 F
    (LinearMap.mk₂' F F
      (fun u v ↦
        { toFun := fun w ↦
            pureTensor F (embedMakarovLeft F l m n u)
              (embedMakarovRight F l m n v) (embedMakarovOutput F n l w)
          map_add' := fun w₁ w₂ ↦ by simp [map_add, pureTensor_add_right]
          map_smul' := fun c w ↦ by simp [map_smul] })
      (fun u₁ u₂ v ↦ by ext w; simp [map_add, pureTensor_add_left])
      (fun c u v ↦ by ext w; simp [map_smul, pureTensor_smul_left])
      (fun u v₁ v₂ ↦ by ext w; simp [map_add, pureTensor_add_mid])
      (fun c u v ↦ by ext w; simp [map_smul, pureTensor_smul_mid]))

private lemma embedMakarovLeft_AOdd (l m n : ℕ) (i : Fin l) (r : Fin ((m + 1) / 2)) :
    embedMakarovLeft F l m n (makarovUnitAOdd F l m n i r) =
      makarovUnitAOdd F (l + 1) m n i.castSucc r := by
  ext a b
  · refine Fin.lastCases ?_ (fun i' ↦ ?_) a
    · simp only [embedMakarovLeft, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Fin.lastCases_last, makarovUnitAOdd, matUnit_apply]
      have hne : i.castSucc ≠ Fin.last l := Fin.castSucc_ne_last i
      simp [hne]
    · simp [embedMakarovLeft, makarovUnitAOdd, matUnit_apply]
  · rfl

private lemma embedMakarovLeft_BEven (l m n : ℕ) (r : Fin (m / 2)) (k : Fin n) :
    embedMakarovLeft F l m n (makarovUnitBEven F l m n r k) =
      makarovUnitBEven F (l + 1) m n r k := by
  ext a b
  · refine Fin.lastCases (by simp [embedMakarovLeft, makarovUnitBEven])
      (fun _ ↦ by simp [embedMakarovLeft, makarovUnitBEven]) a
  · rfl

private lemma embedMakarovRight_BOdd (l m n : ℕ) (r : Fin ((m + 1) / 2)) (k : Fin n) :
    embedMakarovRight F l m n (makarovUnitBOdd F l m n r k) =
      makarovUnitBOdd F (l + 1) m n r k := by
  ext a b
  · refine Fin.lastCases (by simp [embedMakarovRight, makarovUnitBOdd])
      (fun _ ↦ by simp [embedMakarovRight, makarovUnitBOdd]) a
  · rfl

private lemma embedMakarovRight_AEven (l m n : ℕ) (i : Fin l) (r : Fin (m / 2)) :
    embedMakarovRight F l m n (makarovUnitAEven F l m n i r) =
      makarovUnitAEven F (l + 1) m n i.castSucc r := by
  ext a b
  · refine Fin.lastCases ?_ (fun i' ↦ ?_) a
    · simp only [embedMakarovRight, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Fin.lastCases_last, makarovUnitAEven, matUnit_apply]
      have hne : i.castSucc ≠ Fin.last l := Fin.castSucc_ne_last i
      simp [hne]
    · simp [embedMakarovRight, makarovUnitAEven, matUnit_apply]
  · rfl

private lemma embedMakarovOutput_matUnit (n l : ℕ) (k : Fin n) (i : Fin l) :
    embedMakarovOutput F n l (matUnit F k i) = matUnit F k i.castSucc := by
  ext a b
  refine Fin.lastCases ?_ (fun i' ↦ ?_) b
  · simp only [embedMakarovOutput, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Fin.lastCases_last, matUnit_apply]
    have hne : i.castSucc ≠ Fin.last l := Fin.castSucc_ne_last i
    simp [hne]
  · simp [embedMakarovOutput, matUnit_apply]

/-- Extension of an `(l, m, n)` Makarov-like scheme to an `(l + 1, m, n)` Makarov-like scheme by
appending the `m * n` standard terms for the last row (`main.tex:302`). -/
noncomputable def extendMakarovScheme {l m n : ℕ} (S : MakarovScheme F l m n) :
    MakarovScheme F (l + 1) m n :=
  let oddExtra := (Finset.univ : Finset (Fin n × Fin ((m + 1) / 2))).val.map fun p ↦
    pureTensor F (makarovUnitAOdd F (l + 1) m n (Fin.last l) p.2)
      (makarovUnitBOdd F (l + 1) m n p.2 p.1) (matUnit F p.1 (Fin.last l))
  let evenExtra := (Finset.univ : Finset (Fin n × Fin (m / 2))).val.map fun p ↦
    pureTensor F (makarovUnitBEven F (l + 1) m n p.2 p.1)
      (makarovUnitAEven F (l + 1) m n (Fin.last l) p.2) (matUnit F p.1 (Fin.last l))
  { terms := S.terms.map (embedMakarovTensor F l m n) + oddExtra + evenExtra
    isRankOne := by
      intro x hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · rcases Multiset.mem_add.1 hx with hx | hx
        · rcases Multiset.mem_map.1 hx with ⟨t, ht, rfl⟩
          rcases (isRankOne_iff F).1 (S.isRankOne t ht) with ⟨u, v, w, rfl⟩
          simp only [embedMakarovTensor, liftTensor3_pureTensor, LinearMap.mk₂'_apply,
            LinearMap.coe_mk, AddHom.coe_mk]
          exact isRankOne_pureTensor F _ _ _
        · rcases Multiset.mem_map.1 hx with ⟨_, _, rfl⟩
          exact isRankOne_pureTensor F _ _ _
      · rcases Multiset.mem_map.1 hx with ⟨_, _, rfl⟩
        exact isRankOne_pureTensor F _ _ _
    sum_eq := by
      rw [Multiset.sum_add, Multiset.sum_add, ← map_multiset_sum, S.sum_eq,
        makarovTensor_eq_sum, makarovTensor_eq_sum, Fin.sum_univ_castSucc]
      have h1 : (embedMakarovTensor F l m n)
          (∑ i : Fin l, ∑ k : Fin n,
            ((∑ r : Fin ((m + 1) / 2),
                pureTensor F (makarovUnitAOdd F l m n i r)
                  (makarovUnitBOdd F l m n r k) (matUnit F k i)) +
              (∑ r : Fin (m / 2),
                pureTensor F (makarovUnitBEven F l m n r k)
                  (makarovUnitAEven F l m n i r) (matUnit F k i)))) =
          ∑ i : Fin l, ∑ k : Fin n,
            ((∑ r : Fin ((m + 1) / 2),
                pureTensor F (makarovUnitAOdd F (l + 1) m n i.castSucc r)
                  (makarovUnitBOdd F (l + 1) m n r k) (matUnit F k i.castSucc)) +
              (∑ r : Fin (m / 2),
                pureTensor F (makarovUnitBEven F (l + 1) m n r k)
                  (makarovUnitAEven F (l + 1) m n i.castSucc r) (matUnit F k i.castSucc))) := by
        simp only [map_sum, map_add, embedMakarovTensor, liftTensor3_pureTensor,
          LinearMap.mk₂'_apply, LinearMap.coe_mk, AddHom.coe_mk, embedMakarovLeft_AOdd,
          embedMakarovRight_BOdd, embedMakarovLeft_BEven, embedMakarovRight_AEven,
          embedMakarovOutput_matUnit]
      have h2 : oddExtra.sum + evenExtra.sum =
          ∑ k : Fin n,
            ((∑ r : Fin ((m + 1) / 2),
                pureTensor F (makarovUnitAOdd F (l + 1) m n (Fin.last l) r)
                  (makarovUnitBOdd F (l + 1) m n r k) (matUnit F k (Fin.last l))) +
              (∑ r : Fin (m / 2),
                pureTensor F (makarovUnitBEven F (l + 1) m n r k)
                  (makarovUnitAEven F (l + 1) m n (Fin.last l) r)
                  (matUnit F k (Fin.last l)))) := by
        have ho : oddExtra.sum = ∑ k : Fin n, ∑ r : Fin ((m + 1) / 2),
            pureTensor F (makarovUnitAOdd F (l + 1) m n (Fin.last l) r)
              (makarovUnitBOdd F (l + 1) m n r k) (matUnit F k (Fin.last l)) := by
          change ∑ p : Fin n × Fin ((m + 1) / 2), _ = _
          rw [Fintype.sum_prod_type]
        have he : evenExtra.sum = ∑ k : Fin n, ∑ r : Fin (m / 2),
            pureTensor F (makarovUnitBEven F (l + 1) m n r k)
              (makarovUnitAEven F (l + 1) m n (Fin.last l) r) (matUnit F k (Fin.last l)) := by
          change ∑ p : Fin n × Fin (m / 2), _ = _
          rw [Fintype.sum_prod_type]
        rw [ho, he, Finset.sum_add_distrib]
      rw [h1, add_assoc, h2] }

/-- Extending an `(l, m, n)` Makarov-like scheme to `(l + 1, m, n)` increases the rank by
`m * n`. -/
@[simp]
theorem extendMakarovScheme_rank {l m n : ℕ} (S : MakarovScheme F l m n) :
    (extendMakarovScheme F S).rank = S.rank + m * n := by
  simp only [extendMakarovScheme, TensorScheme.rank_eq_card, Multiset.card_add,
    Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hm : (m + 1) / 2 + m / 2 = m := by omega
  calc S.terms.card + n * ((m + 1) / 2) + n * (m / 2)
      = S.terms.card + n * ((m + 1) / 2 + m / 2) := by ring
    _ = S.terms.card + n * m := by rw [hm]
    _ = S.terms.card + m * n := by ring

/-- Rank monotonicity for Makarov-like tensors under `(l, m, n) → (l + 1, m, n)` (`main.tex:302`).
-/
theorem tensorRank_makarovTensor_succ_left_le (l m n : ℕ) :
    tensorRank F (makarovTensor F (l + 1) m n) ≤ tensorRank F (makarovTensor F l m n) + m * n := by
  rcases exists_tensorScheme_rank_eq F (makarovTensor F l m n) with ⟨S, hS⟩
  calc tensorRank F (makarovTensor F (l + 1) m n)
      ≤ (extendMakarovScheme F S).rank := (extendMakarovScheme F S).tensorRank_le_rank
    _ = S.rank + m * n := extendMakarovScheme_rank F S
    _ = tensorRank F (makarovTensor F l m n) + m * n := by rw [hS]

end MakarovExtension

/-! ### Flip-graph connectivity on Makarov-like schemes (`main.tex:300`) -/

section MakarovConnectivity

variable (F : Type*) [Field F]

private noncomputable def makarovLeftBasis (l m n : ℕ) :
    Module.Basis ((Fin l × Fin ((m + 1) / 2)) ⊕ (Fin (m / 2) × Fin n)) F
      (MakarovLeftSpace F l m n) :=
  Module.Basis.ofEquivFun
    { toFun := fun u x ↦ match x with
        | Sum.inl (i, r) => u.1 i r
        | Sum.inr (r, k) => u.2 r k
      invFun := fun f ↦
        (Matrix.of fun i r ↦ f (Sum.inl (i, r)), Matrix.of fun r k ↦ f (Sum.inr (r, k)))
      map_add' := fun _ _ ↦ by funext x; rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      map_smul' := fun _ _ ↦ by funext x; rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
      right_inv := fun _ ↦ by funext x; rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }

private noncomputable def makarovRightBasis (l m n : ℕ) :
    Module.Basis ((Fin l × Fin (m / 2)) ⊕ (Fin ((m + 1) / 2) × Fin n)) F
      (MakarovRightSpace F l m n) :=
  Module.Basis.ofEquivFun
    { toFun := fun u x ↦ match x with
        | Sum.inl (i, r) => u.1 i r
        | Sum.inr (r, k) => u.2 r k
      invFun := fun f ↦
        (Matrix.of fun i r ↦ f (Sum.inl (i, r)), Matrix.of fun r k ↦ f (Sum.inr (r, k)))
      map_add' := fun _ _ ↦ by funext x; rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      map_smul' := fun _ _ ↦ by funext x; rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
      right_inv := fun _ ↦ by funext x; rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }

private noncomputable def makarovOutputBasis (n l : ℕ) :
    Module.Basis (Fin n × Fin l) F (MakarovOutputSpace F n l) :=
  Module.Basis.ofEquivFun
    { toFun := fun M ki ↦ M ki.1 ki.2
      invFun := fun f ↦ Matrix.of fun k i ↦ f (k, i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The undirected flip graph on `(l, m, n)` Makarov-like schemes is connected over every field
`F`. -/
theorem makarovFlipGraph_connected (l m n : ℕ) :
    (flipGraph F (makarovTensor F l m n)).Connected :=
  flipGraph_connected F (makarovLeftBasis F l m n) (makarovRightBasis F l m n)
    (makarovOutputBasis F n l) (makarovTensor F l m n)

/-- The underlying undirected adaptive flip graph on `(l, m, n)` Makarov-like schemes is connected
over every field `F`. -/
theorem adaptiveMakarovFlipGraph_connected (l m n : ℕ) :
    (adaptiveFlipGraph F (makarovTensor F l m n)).Connected :=
  adaptiveFlipGraph_connected F (makarovLeftBasis F l m n) (makarovRightBasis F l m n)
    (makarovOutputBasis F n l) (makarovTensor F l m n)

/-- Whenever `1 ≤ l`, `1 ≤ m`, `1 ≤ n`, and `2 ≤ l * m * n`, the `(l, m, n)` Makarov-like tensor
has tensor rank at least `2` over every field `F`. -/
theorem two_le_tensorRank_makarovTensor {l m n : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (h2 : 2 ≤ l * m * n) :
    2 ≤ tensorRank F (makarovTensor F l m n) :=
  (two_le_commTensorRank_matMulTensor F hl hm hn h2).trans
    (commTensorRank_le_makarovTensorRank F l m n)

/-- Strong directed connectivity of the adaptive flip graph on `(l, m, n)` Makarov-like schemes
for all `1 ≤ l`, `1 ≤ m`, `1 ≤ n`, `2 ≤ l * m * n` over every field `F` (`main.tex:300`). -/
theorem adaptiveMakarovFlipGraph_strongly_connected {l m n : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (h2 : 2 ≤ l * m * n)
    (S₁ S₂ : MakarovScheme F l m n) :
    Relation.ReflTransGen (AdaptiveFlipStep F) S₁ S₂ :=
  adaptiveFlip_strongly_connected F (makarovLeftBasis F l m n) (makarovRightBasis F l m n)
    (makarovOutputBasis F n l) (two_le_tensorRank_makarovTensor F hl hm hn h2) S₁ S₂

end MakarovConnectivity

/-! ### Non-degenerate intended-domain joint-hypothesis witnesses -/

section Witnesses

/-- Non-degenerate `(2, 2, 2)` non-commutative witness over `ZMod 2`: the standard rank-8 scheme
and Strassen's rank-7 scheme are distinct `(2, 2, 2)` schemes connected in both directions by
directed adaptive flip-graph paths. -/
theorem witness_noncomm_222_zmod2 :
    (standardScheme (ZMod 2) 2 2 2).rank = 8 ∧
    (strassenScheme (ZMod 2)).rank = 7 ∧
    Relation.ReflTransGen (AdaptiveFlipStep (ZMod 2))
      (standardScheme (ZMod 2) 2 2 2) (strassenScheme (ZMod 2)) ∧
    Relation.ReflTransGen (AdaptiveFlipStep (ZMod 2))
      (strassenScheme (ZMod 2)) (standardScheme (ZMod 2) 2 2 2) := by
  refine ⟨standardScheme_rank (ZMod 2) 2 2 2, strassenScheme_rank (ZMod 2), ?_, ?_⟩
  · exact adaptiveMatMulFlipGraph_zmod2_strongly_connected (by omega) (by omega) (by omega)
      (by omega) _ _
  · exact adaptiveMatMulFlipGraph_zmod2_strongly_connected (by omega) (by omega) (by omega)
      (by omega) _ _

/-- Non-degenerate `(3, 3, 3)` commutative & Makarov-like witness over `ZMod 2`: the embedded
standard Makarov-like scheme (rank `27`) and Rosowski's `(3, 3, 3)` scheme (rank `21`) are
connected by a directed path of commutative adaptive flip-graph steps, and both evaluate to exact
`3 × 3` matrix multiplication over `ZMod 2`. -/
theorem witness_comm_333_zmod2 :
    let S_M : CommMatMulScheme (ZMod 2) 3 3 3 :=
      makarovSchemeToComm (ZMod 2) (standardMakarovScheme (ZMod 2) 3 3 3)
    let S_R : CommMatMulScheme (ZMod 2) 3 3 3 := rosowskiM3OddScheme (ZMod 2) 3 1
    S_M.rank = 27 ∧
    S_R.rank = 21 ∧
    Relation.ReflTransGen (CommAdaptiveFlipStep (ZMod 2)) S_M S_R ∧
    (∀ A B : Matrix (Fin 3) (Fin 3) (ZMod 2),
      (S_R.terms.map (evalCommTensor (ZMod 2) A B)).sum = A * B) := by
  dsimp only
  refine ⟨by simp, by simp, ?_, fun A B ↦
    (rosowskiM3OddScheme (ZMod 2) 3 1).eval_eq_mul (ZMod 2) A B⟩
  exact commAdaptiveMatMulFlipGraph_zmod2_strongly_connected (by omega) (by omega) (by omega)
    (by omega) _ _

/-- Non-degenerate `(2, 2, 2)` witness over `ℚ`: Rosowski's `m = 2` scheme achieves rank `7` and
satisfies `S.rank = improvedRosowskiBound 2 2 2`. -/
theorem witness_rosowski_222_rat :
    (rosowskiM2Scheme ℚ (l := 2) (n := 2) (by omega) (by omega)).rank = 7 ∧
    improvedRosowskiBound 2 2 2 = 7 := by
  refine ⟨by simp, ?_⟩
  rw [improvedRosowskiBound_of_not_odd 2 2 2 (by decide)]

end Witnesses

end Papers.arxiv_2506_22113
