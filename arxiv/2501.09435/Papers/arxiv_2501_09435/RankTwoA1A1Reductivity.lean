module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhichao Chen, Zixu Li, "A cluster theory
   approach from mutation invariants to Diophantine equations", arXiv:2501.09435,
   https://arxiv.org/abs/2501.09435v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09435.LaurentReductivity
public import Papers.arxiv_2501_09435.RankTwoLaurentTables

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reductivity Results for Reducible Type `A₁ × A₁`

Formalizes the cluster-product and pair-product reductivity lemmas for reducible type
`A₁ × A₁` (4-cluster ring with `L₄ = (1, 2, 4, 3)`) needed for the sharp Theorem 4.5
classification in `RankTwoDiophantine.lean`:

1. Explicit pair and 3-cluster prefix products (`a1a1Cluster_pair01_eq_and_reductive`,
   `a1a1Cluster_pair03_eq_and_reductive`, `a1a1Cluster_prefix3_eq_and_reductive`,
   `a1a1Cluster_prod4_eq`).
2. `a1a1_mem_support_of_mem_support` and multi-term / two-term / pair reductivity for
   `eval2Laurent F` over `a1a1LaurentClusters`.

## Main declarations

- `Papers.«arxiv-2501.09435».a1a1Cluster_pair01_eq_and_reductive`,
  `Papers.«arxiv-2501.09435».a1a1Cluster_pair03_eq_and_reductive`,
  `Papers.«arxiv-2501.09435».a1a1Cluster_prefix3_eq_and_reductive`,
  `Papers.«arxiv-2501.09435».a1a1Cluster_prod4_eq`
- `Papers.«arxiv-2501.09435».a1a1_multiTerm_prod_isReductiveLaurent`,
  `Papers.«arxiv-2501.09435».a1a1_twoTerm_prod_isReductiveLaurent`,
  `Papers.«arxiv-2501.09435».a1a1_pair01_or_pair03_eval2Laurent_isReductiveLaurent`

## Formalization notes

See `README.md#formalization-notes` for why single-monomial symmetric invariants on
`A₁ × A₁` (like `u₁ u₂ u₃ u₄` with `F = X₁ X₂`) can become constant rather than reductive.
-/

public section

namespace Papers.arxiv_2501_09435

section A1A1Reductivity

/-- **Step 2 (`A₁ × A₁`)**: `F_{1,1} F_{1,2} = 2` and `F_{2,1} F_{2,2} = x₂²` (reductive). -/
theorem a1a1Cluster_pair01_eq_and_reductive :
    (a1a1LaurentClusters 0).1 * (a1a1LaurentClusters 1).1 = 2 ∧
    (a1a1LaurentClusters 0).2 * (a1a1LaurentClusters 1).2 = ly ^ 2 ∧
    IsReductiveLaurent ((a1a1LaurentClusters 0).2 * (a1a1LaurentClusters 1).2) := by
  have hfst : (a1a1LaurentClusters 0).1 * (a1a1LaurentClusters 1).1 = 2 := by
    simp only [a1a1LaurentClusters_apply]
    calc lmon 1 0 * (2 * lmon (-1) 0) = 2 * (lmon 1 0 * lmon (-1) 0) := by ring
      _ = 2 := by simp
  have hsnd : (a1a1LaurentClusters 0).2 * (a1a1LaurentClusters 1).2 = ly ^ 2 := by
    simp only [a1a1LaurentClusters_apply, ly_def, sq, lmon_mul]
  refine ⟨hfst, hsnd, ?_⟩
  rw [hsnd, ly_def, lmon_pow]
  exact (isReductiveLaurent_iff _).mpr
    ⟨isNonnegLaurent_lmon _ _, (0, 2), mem_support_lmon.mpr rfl, by decide⟩

/-- **Step 2 (`A₁ × A₁`)**: `F_{1,1} F_{1,4} = x₁²` (reductive) and `F_{2,1} F_{2,4} = 2`. -/
theorem a1a1Cluster_pair03_eq_and_reductive :
    (a1a1LaurentClusters 0).1 * (a1a1LaurentClusters 3).1 = lx ^ 2 ∧
    (a1a1LaurentClusters 0).2 * (a1a1LaurentClusters 3).2 = 2 ∧
    IsReductiveLaurent ((a1a1LaurentClusters 0).1 * (a1a1LaurentClusters 3).1) := by
  have hfst : (a1a1LaurentClusters 0).1 * (a1a1LaurentClusters 3).1 = lx ^ 2 := by
    simp only [a1a1LaurentClusters_apply, lx_def, sq, lmon_mul]
  have hsnd : (a1a1LaurentClusters 0).2 * (a1a1LaurentClusters 3).2 = 2 := by
    simp only [a1a1LaurentClusters_apply]
    calc lmon 0 1 * (2 * lmon 0 (-1)) = 2 * (lmon 0 1 * lmon 0 (-1)) := by ring
      _ = 2 := by simp
  refine ⟨hfst, hsnd, ?_⟩
  rw [hfst, lx_def, lmon_pow]
  exact (isReductiveLaurent_iff _).mpr
    ⟨isNonnegLaurent_lmon _ _, (2, 0), mem_support_lmon.mpr rfl, by decide⟩

/-- **Step 2 (`A₁ × A₁`)**: the 3-cluster prefix products along `(0, 1, 3)` equal `2 x₁` and
`2 x₂`, hence both are reductive. -/
theorem a1a1Cluster_prefix3_eq_and_reductive :
    (∏ j : Fin 3, (a1a1LaurentClusters (a1a1ClusterSeq (Fin.castLE (by decide) j))).1) =
      2 * lx ∧
    (∏ j : Fin 3, (a1a1LaurentClusters (a1a1ClusterSeq (Fin.castLE (by decide) j))).2) =
      2 * ly ∧
    IsReductiveLaurent
      (∏ j : Fin 3, (a1a1LaurentClusters (a1a1ClusterSeq (Fin.castLE (by decide) j))).1) ∧
    IsReductiveLaurent
      (∏ j : Fin 3, (a1a1LaurentClusters (a1a1ClusterSeq (Fin.castLE (by decide) j))).2) := by
  have hfst :
      (∏ j : Fin 3, (a1a1LaurentClusters (a1a1ClusterSeq (Fin.castLE (by decide) j))).1) =
        2 * lx := by
    rw [Fin.prod_univ_three]
    dsimp only [Fin.castLE]
    simp only [Fin.isValue, a1a1ClusterSeq_apply]
    rw [a1a1Cluster_pair01_eq_and_reductive.1]
    simp [lx_def]
  have hsnd :
      (∏ j : Fin 3, (a1a1LaurentClusters (a1a1ClusterSeq (Fin.castLE (by decide) j))).2) =
        2 * ly := by
    rw [Fin.prod_univ_three]
    dsimp only [Fin.castLE]
    simp only [Fin.isValue, a1a1ClusterSeq_apply]
    rw [a1a1Cluster_pair01_eq_and_reductive.2.1]
    simp only [a1a1LaurentClusters_apply, ly_def, sq, lmon_mul]
    calc lmon 0 2 * (2 * lmon 0 (-1)) = 2 * (lmon 0 2 * lmon 0 (-1)) := by ring
      _ = 2 * lmon 0 1 := by simp [lmon_mul]
  refine ⟨hfst, hsnd, ?_, ?_⟩
  · rw [hfst, lx_def]
    refine (isReductiveLaurent_iff _).mpr
      ⟨isNonnegLaurent_natCast_mul_lmon 2 1 0, (1, 0), ?_, by decide⟩
    rw [Finsupp.mem_support_iff]
    have hc : ((2 : LaurentPoly2) * lmon 1 0).coeff (1, 0) = 2 := by
      simpa using coeff_natCast_mul_lmon 2 1 0 (1, 0)
    rw [hc]; norm_num
  · rw [hsnd, ly_def]
    refine (isReductiveLaurent_iff _).mpr
      ⟨isNonnegLaurent_natCast_mul_lmon 2 0 1, (0, 1), ?_, by decide⟩
    rw [Finsupp.mem_support_iff]
    have hc : ((2 : LaurentPoly2) * lmon 0 1).coeff (0, 1) = 2 := by
      simpa using coeff_natCast_mul_lmon 2 0 1 (0, 1)
    rw [hc]; norm_num

/-- **Step 2 (`A₁ × A₁`)**: the 4-cluster product equals `4` in both coordinates. -/
theorem a1a1Cluster_prod4_eq :
    (∏ j : Fin 4, (a1a1LaurentClusters j).1) = 4 ∧
    (∏ j : Fin 4, (a1a1LaurentClusters j).2) = 4 := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [a1a1LaurentClusters_apply]
  constructor
  · calc lmon 1 0 * (2 * lmon (-1) 0) * (2 * lmon (-1) 0) * lmon 1 0
        = 4 * ((lmon 1 0 * lmon (-1) 0) * (lmon 1 0 * lmon (-1) 0)) := by ring
      _ = 4 := by simp
  · calc lmon 0 1 * lmon 0 1 * (2 * lmon 0 (-1)) * (2 * lmon 0 (-1))
        = 4 * ((lmon 0 1 * lmon 0 (-1)) * (lmon 0 1 * lmon 0 (-1))) := by ring
      _ = 4 := by simp

private lemma smul_lmon_coeff (c : ℚ) (a b : ℤ) (p : ℤ × ℤ) :
    (c • lmon a b).coeff p = if (a, b) = p then c else 0 := by
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_lmon]
  split_ifs <;> simp

private lemma a1a1_mem_support_of_mem_support {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ u, 0 ≤ F.coeff u) {u : Fin 2 →₀ ℕ} (hu : u ∈ F.support) (j : Fin 4) :
    (match j with
      | 0 => ((u 0 : ℤ), (u 1 : ℤ))
      | 1 => (-(u 0 : ℤ), (u 1 : ℤ))
      | 2 => (-(u 0 : ℤ), -(u 1 : ℤ))
      | 3 => ((u 0 : ℤ), -(u 1 : ℤ))) ∈
      (eval2Laurent F (a1a1LaurentClusters j)).coeff.support := by
  let c : ℚ := F.coeff u
  have hc : 0 < c := lt_of_le_of_ne (hfnn u) (MvPolynomial.mem_support_iff.mp hu).symm
  let F' : MvPolynomial (Fin 2) ℚ := F - MvPolynomial.monomial u c
  have hF'nn : ∀ t, 0 ≤ F'.coeff t := fun t ↦ by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial]
    split_ifs with htu
    · subst htu; simp [c]
    · simp [hfnn t]
  have hF_eq : F = MvPolynomial.monomial u c + F' := by simp [F']
  have heval_eq : eval2Laurent F (a1a1LaurentClusters j) =
      eval2Laurent (MvPolynomial.monomial u c) (a1a1LaurentClusters j) +
        eval2Laurent F' (a1a1LaurentClusters j) := by
    rw [eval2Laurent_apply, eval2Laurent_apply, eval2Laurent_apply, hF_eq, map_add]
  have hnn_rem : IsNonnegLaurent (eval2Laurent F' (a1a1LaurentClusters j)) :=
    isNonnegLaurent_eval2Laurent hF'nn
      (a1a1LaurentClusters_isNonneg j).1 (a1a1LaurentClusters_isNonneg j).2
  have hmon : eval2Laurent (MvPolynomial.monomial u c) (a1a1LaurentClusters j) =
      c • ((a1a1LaurentClusters j).1 ^ u 0 * (a1a1LaurentClusters j).2 ^ u 1) := by
    rw [eval2Laurent_apply, MvPolynomial.aeval_monomial,
      Finsupp.prod_of_support_subset u (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two, Algebra.smul_def]
    rfl
  rw [heval_eq]
  have hleft :
      IsNonnegLaurent (eval2Laurent (MvPolynomial.monomial u c) (a1a1LaurentClusters j)) := by
    rw [hmon]
    exact (((a1a1LaurentClusters_isNonneg j).1.pow _).mul
      ((a1a1LaurentClusters_isNonneg j).2.pow _)).smul hc.le
  refine hleft.mem_support_add_left hnn_rem ?_
  rw [hmon]
  have h2eq : (2 : LaurentPoly2) = algebraMap ℚ LaurentPoly2 (2 : ℚ) :=
    (map_ofNat (algebraMap ℚ LaurentPoly2) 2).symm
  fin_cases j <;> simp only [a1a1LaurentClusters_apply]
  · have hpow : c • (lmon 1 0 ^ u 0 * lmon 0 1 ^ u 1) = c • lmon (u 0) (u 1) := by
      simp [lmon_pow, lmon_mul]
    rw [hpow, Finsupp.mem_support_iff, smul_lmon_coeff]
    simp [hc.ne']
  · have hpow : c • ((2 * lmon (-1) 0) ^ u 0 * lmon 0 1 ^ u 1) =
        (c * (2 : ℚ) ^ u 0) • lmon (-(u 0 : ℤ)) (u 1) := by
      rw [mul_pow, lmon_pow, lmon_pow, mul_assoc, lmon_mul, h2eq,
        ← map_pow, ← Algebra.smul_def, smul_smul]
      simp [mul_comm c]
    rw [hpow, Finsupp.mem_support_iff, smul_lmon_coeff]
    have hpos : c * (2 : ℚ) ^ u 0 ≠ 0 := mul_ne_zero hc.ne' (pow_ne_zero _ two_ne_zero)
    simp [hpos]
  · have hpow : c • ((2 * lmon (-1) 0) ^ u 0 * (2 * lmon 0 (-1)) ^ u 1) =
        (c * (2 : ℚ) ^ u 0 * (2 : ℚ) ^ u 1) • lmon (-(u 0 : ℤ)) (-(u 1 : ℤ)) := by
      rw [mul_pow, mul_pow, lmon_pow, lmon_pow,
        show ((2 : LaurentPoly2) ^ u 0 * lmon (u 0 * -1) (u 0 * 0)) *
            ((2 : LaurentPoly2) ^ u 1 * lmon (u 1 * 0) (u 1 * -1)) =
          ((2 : LaurentPoly2) ^ u 0 * (2 : LaurentPoly2) ^ u 1) *
            (lmon (u 0 * -1) (u 0 * 0) * lmon (u 1 * 0) (u 1 * -1)) by ring,
        lmon_mul, h2eq, ← map_pow, ← map_pow, ← map_mul, ← Algebra.smul_def, smul_smul]
      simp [mul_assoc, mul_comm c]
    rw [hpow, Finsupp.mem_support_iff, smul_lmon_coeff]
    have hpos : c * (2 : ℚ) ^ u 0 * (2 : ℚ) ^ u 1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc.ne' (pow_ne_zero _ two_ne_zero)) (pow_ne_zero _ two_ne_zero)
    simp [hpos]
  · have hpow : c • (lmon 1 0 ^ u 0 * (2 * lmon 0 (-1)) ^ u 1) =
        (c * (2 : ℚ) ^ u 1) • lmon (u 0) (-(u 1 : ℤ)) := by
      rw [mul_pow, lmon_pow, lmon_pow,
        show lmon (u 0 * 1) (u 0 * 0) * ((2 : LaurentPoly2) ^ u 1 * lmon (u 1 * 0) (u 1 * -1)) =
          (2 : LaurentPoly2) ^ u 1 * (lmon (u 0 * 1) (u 0 * 0) * lmon (u 1 * 0) (u 1 * -1)) by ring,
        lmon_mul, h2eq, ← map_pow, ← Algebra.smul_def, smul_smul]
      simp [mul_comm c]
    rw [hpow, Finsupp.mem_support_iff, smul_lmon_coeff]
    have hpos : c * (2 : ℚ) ^ u 1 ≠ 0 := mul_ne_zero hc.ne' (pow_ne_zero _ two_ne_zero)
    simp [hpos]

/-- **Step 2 (`A₁ × A₁`, multi-term polynomial)**: if `F ∈ ℚ_{≥ 0}[X₁, X₂]` contains at least
two distinct monomials `u₁, u₂ ∈ F.support`, then the 4-cluster product of `eval2Laurent F` is
reductive. -/
theorem a1a1_multiTerm_prod_isReductiveLaurent {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ u, 0 ≤ F.coeff u) {u₁ u₂ : Fin 2 →₀ ℕ} (hu₁ : u₁ ∈ F.support) (hu₂ : u₂ ∈ F.support)
    (hne : u₁ ≠ u₂) :
    IsReductiveLaurent (∏ j : Fin 4, eval2Laurent F (a1a1LaurentClusters j)) := by
  let L : Fin 4 → LaurentPoly2 := fun j ↦ eval2Laurent F (a1a1LaurentClusters j)
  have hL : ∀ j : Fin 4, IsNonnegLaurent (L j) := fun j ↦
    isNonnegLaurent_eval2Laurent hfnn
      (a1a1LaurentClusters_isNonneg j).1 (a1a1LaurentClusters_isNonneg j).2
  have hprod_nn : IsNonnegLaurent (∏ j : Fin 4, L j) := isNonnegLaurent_prod _ _ fun j _ ↦ hL j
  have hprod_mem : ∀ p₀ p₁ p₂ p₃ : ℤ × ℤ,
      p₀ ∈ (L 0).coeff.support → p₁ ∈ (L 1).coeff.support →
      p₂ ∈ (L 2).coeff.support → p₃ ∈ (L 3).coeff.support →
      p₀ + p₁ + p₂ + p₃ ∈ (∏ j : Fin 4, L j).coeff.support := by
    intro p₀ p₁ p₂ p₃ hp₀ hp₁ hp₂ hp₃
    rw [Fin.prod_univ_four]
    exact (((hL 0).mul (hL 1)).mul (hL 2)).mem_support_mul (hL 3)
      (((hL 0).mul (hL 1)).mem_support_mul (hL 2) ((hL 0).mem_support_mul (hL 1) hp₀ hp₁) hp₂)
      hp₃
  have hxy : u₁ 0 ≠ u₂ 0 ∨ u₁ 1 ≠ u₂ 1 := by
    by_contra hboth
    push Not at hboth
    apply hne
    ext i; fin_cases i <;> [exact hboth.1; exact hboth.2]
  rcases hxy with hx | hy
  · have hcase : ∀ a b : Fin 2 →₀ ℕ, a ∈ F.support → b ∈ F.support → b 0 < a 0 →
        IsReductiveLaurent (∏ j : Fin 4, L j) := by
      intro a b ha hb hlt
      have hm := hprod_mem ((a 0 : ℤ), (a 1 : ℤ)) (-(b 0 : ℤ), (b 1 : ℤ))
        (-(b 0 : ℤ), -(b 1 : ℤ)) ((a 0 : ℤ), -(a 1 : ℤ))
        (a1a1_mem_support_of_mem_support hfnn ha 0)
        (a1a1_mem_support_of_mem_support hfnn hb 1)
        (a1a1_mem_support_of_mem_support hfnn hb 2)
        (a1a1_mem_support_of_mem_support hfnn ha 3)
      refine (isReductiveLaurent_iff _).mpr ⟨hprod_nn, _, hm, ?_, ?_, ?_⟩
      · simp only [Prod.fst_add]; omega
      · simp only [Prod.snd_add]; omega
      · intro h0
        have := congrArg Prod.fst h0
        simp only [Prod.fst_add] at this
        omega
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact hcase u₂ u₁ hu₂ hu₁ hlt
    · exact hcase u₁ u₂ hu₁ hu₂ hgt
  · have hcase : ∀ a b : Fin 2 →₀ ℕ, a ∈ F.support → b ∈ F.support → b 1 < a 1 →
        IsReductiveLaurent (∏ j : Fin 4, L j) := by
      intro a b ha hb hlt
      have hm := hprod_mem ((a 0 : ℤ), (a 1 : ℤ)) (-(a 0 : ℤ), (a 1 : ℤ))
        (-(b 0 : ℤ), -(b 1 : ℤ)) ((b 0 : ℤ), -(b 1 : ℤ))
        (a1a1_mem_support_of_mem_support hfnn ha 0)
        (a1a1_mem_support_of_mem_support hfnn ha 1)
        (a1a1_mem_support_of_mem_support hfnn hb 2)
        (a1a1_mem_support_of_mem_support hfnn hb 3)
      refine (isReductiveLaurent_iff _).mpr ⟨hprod_nn, _, hm, ?_, ?_, ?_⟩
      · simp only [Prod.fst_add]; omega
      · simp only [Prod.snd_add]; omega
      · intro h0
        have := congrArg Prod.snd h0
        simp only [Prod.snd_add] at this
        omega
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact hcase u₂ u₁ hu₂ hu₁ hlt
    · exact hcase u₁ u₂ hu₁ hu₂ hgt

/-- **Step 2 (`A₁ × A₁`, two-term polynomial)**: if `(s, t) ≠ (p, q)` and `c₁, c₂ > 0`, the
4-cluster product of `c₁ X₁^s X₂^t + c₂ X₁^p X₂^q` over `A₁ × A₁` is reductive. -/
theorem a1a1_twoTerm_prod_isReductiveLaurent {s t p q : ℕ} (hne : (s, t) ≠ (p, q))
    {c₁ c₂ : ℚ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsReductiveLaurent (∏ j : Fin 4, eval2Laurent
      (MvPolynomial.monomial (Finsupp.single 0 s + Finsupp.single 1 t) c₁ +
        MvPolynomial.monomial (Finsupp.single 0 p + Finsupp.single 1 q) c₂)
      (a1a1LaurentClusters j)) := by
  let u₁ : Fin 2 →₀ ℕ := Finsupp.single 0 s + Finsupp.single 1 t
  let u₂ : Fin 2 →₀ ℕ := Finsupp.single 0 p + Finsupp.single 1 q
  let F : MvPolynomial (Fin 2) ℚ := MvPolynomial.monomial u₁ c₁ + MvPolynomial.monomial u₂ c₂
  have hfnn : ∀ u, 0 ≤ F.coeff u := fun u ↦ by
    simp only [F, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
    exact _root_.add_nonneg (by split_ifs <;> [exact hc₁.le; exact le_rfl])
      (by split_ifs <;> [exact hc₂.le; exact le_rfl])
  have hune : u₁ ≠ u₂ := fun heq ↦ by
    apply hne
    have h0 : u₁ 0 = u₂ 0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
    have h1 : u₁ 1 = u₂ 1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
    simp only [u₁, u₂, Finsupp.add_apply, Finsupp.single_apply] at h0 h1
    exact Prod.ext (by simpa using h0) (by simpa using h1)
  have hu₁ : u₁ ∈ F.support := by
    rw [MvPolynomial.mem_support_iff,
      show F.coeff u₁ = c₁ + (MvPolynomial.monomial u₂ c₂).coeff u₁ by
        simp [F, AddMonoidAlgebra.coeff_add]]
    have : 0 ≤ (MvPolynomial.monomial u₂ c₂).coeff u₁ := by
      rw [MvPolynomial.coeff_monomial]; split_ifs <;> [exact hc₂.le; exact le_rfl]
    linarith
  have hu₂ : u₂ ∈ F.support := by
    rw [MvPolynomial.mem_support_iff,
      show F.coeff u₂ = (MvPolynomial.monomial u₁ c₁).coeff u₂ + c₂ by
        simp [F, AddMonoidAlgebra.coeff_add]]
    have : 0 ≤ (MvPolynomial.monomial u₁ c₁).coeff u₂ := by
      rw [MvPolynomial.coeff_monomial]; split_ifs <;> [exact hc₁.le; exact le_rfl]
    linarith
  exact a1a1_multiTerm_prod_isReductiveLaurent hfnn hu₁ hu₂ hune

/-- **Step 2 (`A₁ × A₁`, quadratic pairs)**: for any non-constant `F ∈ ℚ_{≥ 0}[X₁, X₂]`, at least
one of the pair products `(c₀, c₁)` or `(c₀, c₃)` of `eval2Laurent F` is reductive. -/
theorem a1a1_pair01_or_pair03_eval2Laurent_isReductiveLaurent {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ u, 0 ≤ F.coeff u) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c) :
    IsReductiveLaurent (eval2Laurent F (a1a1LaurentClusters 0) *
        eval2Laurent F (a1a1LaurentClusters 1)) ∨
      IsReductiveLaurent (eval2Laurent F (a1a1LaurentClusters 0) *
        eval2Laurent F (a1a1LaurentClusters 3)) := by
  have hs : ∃ s ∈ F.support, s ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hfnc (F.coeff 0)
    ext t
    rw [MvPolynomial.coeff_C]
    split_ifs with ht0
    · rw [← ht0]
    · by_contra hne
      exact Ne.symm ht0 (hnone t (MvPolynomial.mem_support_iff.mpr hne))
  obtain ⟨u, hu, hune⟩ := hs
  have h0 : IsNonnegLaurent (eval2Laurent F (a1a1LaurentClusters 0)) :=
    isNonnegLaurent_eval2Laurent hfnn
      (a1a1LaurentClusters_isNonneg 0).1 (a1a1LaurentClusters_isNonneg 0).2
  have h1 : IsNonnegLaurent (eval2Laurent F (a1a1LaurentClusters 1)) :=
    isNonnegLaurent_eval2Laurent hfnn
      (a1a1LaurentClusters_isNonneg 1).1 (a1a1LaurentClusters_isNonneg 1).2
  have h3 : IsNonnegLaurent (eval2Laurent F (a1a1LaurentClusters 3)) :=
    isNonnegLaurent_eval2Laurent hfnn
      (a1a1LaurentClusters_isNonneg 3).1 (a1a1LaurentClusters_isNonneg 3).2
  have h01 : 0 < u 0 ∨ 0 < u 1 := by
    by_contra hnone
    push Not at hnone
    apply hune
    ext i; fin_cases i <;> simp <;> omega
  rcases h01 with hu0 | hu1
  · refine Or.inr ((isReductiveLaurent_iff _).mpr
      ⟨h0.mul h3, ((u 0 : ℤ), (u 1 : ℤ)) + ((u 0 : ℤ), -(u 1 : ℤ)),
      h0.mem_support_mul h3 (a1a1_mem_support_of_mem_support hfnn hu 0)
        (a1a1_mem_support_of_mem_support hfnn hu 3), ?_, ?_, ?_⟩)
    · simp only [Prod.fst_add]; omega
    · simp only [Prod.snd_add]; omega
    · intro heq; have := congrArg Prod.fst heq; simp only [Prod.fst_add] at this; omega
  · refine Or.inl ((isReductiveLaurent_iff _).mpr
      ⟨h0.mul h1, ((u 0 : ℤ), (u 1 : ℤ)) + (-(u 0 : ℤ), (u 1 : ℤ)),
      h0.mem_support_mul h1 (a1a1_mem_support_of_mem_support hfnn hu 0)
        (a1a1_mem_support_of_mem_support hfnn hu 1), ?_, ?_, ?_⟩)
    · simp only [Prod.fst_add]; omega
    · simp only [Prod.snd_add]; omega
    · intro heq; have := congrArg Prod.snd heq; simp only [Prod.snd_add] at this; omega

end A1A1Reductivity

end Papers.arxiv_2501_09435
