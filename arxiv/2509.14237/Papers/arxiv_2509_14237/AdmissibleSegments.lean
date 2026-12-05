module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leah Hoogstra, Katherine Slyman, Bjorn
   Sandstede, "Quantitative metrics for trait and identity distributions", arXiv:2509.14237
   (v1), https://arxiv.org/abs/2509.14237. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2509_14237.QuadraticBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Trait Attainable Region Vertices and Boundary Segments (Lemma 2, Part 1)

Formalizes the attainable set $\mathcal{A}$, the boundary vertices $P_1, P_2, P_3, P_4$, the
three explicit parametric probability families realizing the boundary segments $L_{14}$, $L_{23}$,
and $L_{12}$, and the tight upper/lower boundary equations for two traits ($T = 2$) from Section 2
(`sec:definitions`, Lemma `lemma:admissible`) and Section 4 (`sec:proofs`) of Hoogstra, Slyman,
and Sandstede (`arXiv:2509.14237v1`).

## Main declarations

- `Papers.arxiv_2509_14237.attainableRegion`: the attainable set $\mathcal{A}$ of pairs
  $(\mathcal{D}(p), \mathcal{S}(p))$.
- `Papers.arxiv_2509_14237.vertexP1`, `vertexP2`, `vertexP3`, `vertexP4`: the four corner
  vertices $P_1, P_2, P_3, P_4$ of Lemma 2.
- `Papers.arxiv_2509_14237.segment_P1_P4_subset_attainableRegion`: realization of $L_{14}$
  along the lower bound line $\mathcal{S} = 1 - \frac{C - 1}{C} \mathcal{D}$.
- `Papers.arxiv_2509_14237.segment_P2_P3_subset_attainableRegion`: realization of $L_{23}$
  and tight right-upper bound `attainableRegion_right_upper_bound`.
- `Papers.arxiv_2509_14237.segment_P1_P2_subset_attainableRegion`: realization of $L_{12}$
  along the upper bound line $\mathcal{S} = 1 - \frac{C - 1}{2 C} \mathcal{D}$.

## Source correspondence

- `manuscript.tex`, Section 2 (`sec:definitions`, Lemma
  `lemma:admissible`, Figure `subfig:lemma2viz`) and Section 4 (`sec:proofs`).
-/

@[expose] public section

namespace Papers.arxiv_2509_14237

open scoped BigOperators
open Finset

/-! ### Two-Trait Indexing and Attainable Set $\mathcal{A}$ -/

/-- Construct an aggregate identity for $T = 2$ traits from individual trait values
$w_0 \in \mathrm{Fin}\, v_0$ and $w_1 \in \mathrm{Fin}\, v_1$. -/
def mkIdentity2 (v : Fin 2 → ℕ) (w₀ : Fin (v 0)) (w₁ : Fin (v 1)) : AggregateIdentity v :=
  Fin.cases (motive := fun t ↦ Fin (v t)) w₀
    (fun i ↦ Fin.cases (motive := fun j ↦ Fin (v j.succ)) w₁ (fun j ↦ Fin.elim0 j) i)

@[simp]
lemma mkIdentity2_zero (v : Fin 2 → ℕ) (w₀ : Fin (v 0)) (w₁ : Fin (v 1)) :
    mkIdentity2 v w₀ w₁ 0 = w₀ := rfl

@[simp]
lemma mkIdentity2_one (v : Fin 2 → ℕ) (w₀ : Fin (v 0)) (w₁ : Fin (v 1)) :
    mkIdentity2 v w₀ w₁ 1 = w₁ := rfl

lemma numAggregateIdentities_two (v : Fin 2 → ℕ) :
    numAggregateIdentities v = v 0 * v 1 := by
  rw [numAggregateIdentities_def, Fin.prod_univ_two]

lemma sharedIdentityMin_two {v : Fin 2 → ℕ} (hv : ∀ t, 0 < v t) :
    sharedIdentityMin v = ((v 0 : ℝ) + (v 1 : ℝ)) / (2 * (numAggregateIdentities v : ℝ)) := by
  rw [sharedIdentityMin_def, Fin.sum_univ_two, numAggregateIdentities_two, Nat.cast_mul]
  have hv0 : (v 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hv 0))
  have hv1 : (v 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hv 1))
  field_simp
  ring

lemma sum_aggregateIdentity_two {α : Type*} [AddCommMonoid α] (v : Fin 2 → ℕ)
    (f : AggregateIdentity v → α) :
    ∑ c : AggregateIdentity v, f c =
      ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), f (mkIdentity2 v w₀ w₁) := by
  have hprod : ∑ p : Fin (v 0) × Fin (v 1), f (mkIdentity2 v p.1 p.2) =
      ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), f (mkIdentity2 v w₀ w₁) :=
    Fintype.sum_prod_type _
  rw [← hprod]
  refine Finset.sum_bij (fun c _ ↦ (c 0, c 1)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro c₁ _ c₂ _ h
    rcases Prod.mk.inj h with ⟨h0, h1⟩
    funext t
    fin_cases t
    · exact h0
    · exact h1
  · rintro ⟨w₀, w₁⟩ _
    exact ⟨mkIdentity2 v w₀ w₁, Finset.mem_univ _, rfl⟩
  · intro c _
    congr 1
    funext t
    fin_cases t <;> rfl

lemma traitMarginal_two_zero (v : Fin 2 → ℕ) (p : AggregateIdentity v → ℝ) (w₀ : Fin (v 0)) :
    traitMarginal v p 0 w₀ = ∑ w₁ : Fin (v 1), p (mkIdentity2 v w₀ w₁) := by
  rw [traitMarginal_def]
  refine Finset.sum_bij (fun c _ ↦ c 1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro c₁ hc₁ c₂ hc₂ h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    funext t
    fin_cases t
    · exact hc₁.trans hc₂.symm
    · exact h1
  · intro w₁ _
    refine ⟨mkIdentity2 v w₀ w₁, ?_, rfl⟩
    simp
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    congr 1
    funext t
    fin_cases t <;> simp [hc]

lemma traitMarginal_two_one (v : Fin 2 → ℕ) (p : AggregateIdentity v → ℝ) (w₁ : Fin (v 1)) :
    traitMarginal v p 1 w₁ = ∑ w₀ : Fin (v 0), p (mkIdentity2 v w₀ w₁) := by
  rw [traitMarginal_def]
  refine Finset.sum_bij (fun c _ ↦ c 0) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro c₁ hc₁ c₂ hc₂ h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    funext t
    fin_cases t
    · exact h0
    · exact hc₁.trans hc₂.symm
  · intro w₀ _
    refine ⟨mkIdentity2 v w₀ w₁, ?_, rfl⟩
    simp
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    congr 1
    funext t
    fin_cases t <;> simp [hc]

lemma sharedIdentity_two_eq (v : Fin 2 → ℕ) (p : AggregateIdentity v → ℝ) :
    sharedIdentity v p =
      (1 / 2 : ℝ) *
        ((∑ w₀ : Fin (v 0), (traitMarginal v p 0 w₀) ^ 2) +
          (∑ w₁ : Fin (v 1), (traitMarginal v p 1 w₁) ^ 2)) := by
  rw [sharedIdentity_def, Fin.sum_univ_two]
  norm_num

lemma sum_fin_ite_zero {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    ∑ w : Fin n, (if w.1 = 0 then a else b) = a + ((n : ℝ) - 1) * b := by
  have hsplit : ∀ w : Fin n,
      (if w.1 = 0 then a else b) =
        (if w = ⟨0, hn⟩ then a else 0) + (if w ≠ ⟨0, hn⟩ then b else 0) := by
    intro w
    by_cases hw : w = ⟨0, hn⟩
    · subst hw; simp
    · have hw0 : w.1 ≠ 0 := fun h ↦ hw (Fin.ext h)
      simp [hw, hw0]
  have h1 : ∑ w : Fin n, (if w = ⟨0, hn⟩ then a else 0) = a := by
    simp
  have h2 : ∑ w : Fin n, (if w ≠ ⟨0, hn⟩ then b else 0) = ((n : ℝ) - 1) * b := by
    rw [← Finset.sum_filter, Finset.filter_ne', Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, h1, h2]

/-- The attainable set $\mathcal{A} := \{(\mathcal{D}(p), \mathcal{S}(p)) : p \in \mathcal{P}\}$
of all diversity/shared-identity pairs realized by probability distributions on
$\boldsymbol{\mathcal{C}}$. -/
def attainableRegion (v : Fin 2 → ℕ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | ∃ p : AggregateIdentity v → ℝ,
    ProbabilityTheory.IsProbDist p ∧
    intersectionalDiversity v p = q.1 ∧
    sharedIdentity v p = q.2}

lemma mem_attainableRegion_iff (v : Fin 2 → ℕ) (q : ℝ × ℝ) :
    q ∈ attainableRegion v ↔ ∃ p : AggregateIdentity v → ℝ,
      ProbabilityTheory.IsProbDist p ∧
      intersectionalDiversity v p = q.1 ∧
      sharedIdentity v p = q.2 := Iff.rfl

theorem attainableRegion_subset_admissiblePolygonR {v : Fin 2 → ℕ}
    (hv : ∀ t, 0 < v t) (hC : 1 < numAggregateIdentities v) :
    attainableRegion v ⊆ admissiblePolygonR v := by
  rintro ⟨d, s⟩ ⟨p, hp, rfl, rfl⟩
  exact mem_admissiblePolygonR Nat.two_pos hv hC hp

/-! ### Vertices $P_1, P_2, P_3, P_4$ of Lemma 2 -/

/-- Vertex $P_1 = (0, 1)$ realized by any Dirac distribution. -/
def vertexP1 : ℝ × ℝ := (0, 1)

/-- Vertex $P_2 = \left(\frac{v_1(v_2 - 1)}{C - 1}, \frac{v_2 + 1}{2 v_2}\right)$ of Lemma 2. -/
noncomputable def vertexP2 (v : Fin 2 → ℕ) : ℝ × ℝ :=
  (((v 0 : ℝ) * ((v 1 : ℝ) - 1)) / ((numAggregateIdentities v : ℝ) - 1),
    ((v 1 : ℝ) + 1) / (2 * (v 1 : ℝ)))

/-- Vertex $P_3 = \left(1, \frac{v_1 + v_2}{2 C}\right)$ realized by the uniform distribution. -/
noncomputable def vertexP3 (v : Fin 2 → ℕ) : ℝ × ℝ :=
  (1, ((v 0 : ℝ) + (v 1 : ℝ)) / (2 * (numAggregateIdentities v : ℝ)))

/-- Vertex $P_4 = \left(\frac{(v_1 - 1) v_2}{C - 1}, \frac{1}{v_1}\right)$ of Lemma 2. -/
noncomputable def vertexP4 (v : Fin 2 → ℕ) : ℝ × ℝ :=
  ((((v 0 : ℝ) - 1) * (v 1 : ℝ)) / ((numAggregateIdentities v : ℝ) - 1),
    1 / (v 0 : ℝ))

/-! ### Segment $L_{14}$: Diagonal Distribution Family Between $P_1$ and $P_4$ -/

/-- Diagonal probability family $x(\alpha) = (1 - \alpha) e_1 + \frac{\alpha}{v_1 - 1}
\sum_{i=1}^{v_1 - 1} e_{1 + i(v_2 + 1)}$ for $0 \le \alpha \le \frac{v_1 - 1}{v_1}$ (`sec:proofs`).
-/
noncomputable def diagLineDist (v : Fin 2 → ℕ) (_hle : v 0 ≤ v 1) (α : ℝ)
    (c : AggregateIdentity v) : ℝ :=
  if (c 0).1 = 0 ∧ (c 1).1 = 0 then 1 - α
  else if (c 0).1 = (c 1).1 then α / ((v 0 : ℝ) - 1)
  else 0

private lemma sum_row_diagLineDist {v : Fin 2 → ℕ} (hle : v 0 ≤ v 1) (α : ℝ)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) (w₀ : Fin (v 0)) :
    ∑ w₁ : Fin (v 1), f (diagLineDist v hle α (mkIdentity2 v w₀ w₁)) =
      if w₀.1 = 0 then f (1 - α) else f (α / ((v 0 : ℝ) - 1)) := by
  let w₁₀ : Fin (v 1) := ⟨w₀.1, lt_of_lt_of_le w₀.2 hle⟩
  rw [Finset.sum_eq_single w₁₀]
  · by_cases hw0 : w₀.1 = 0 <;> simp [diagLineDist, w₁₀, hw0]
  · intro w₁ _ hne
    have hne_val : w₀.1 ≠ w₁.1 := fun h ↦ hne (Fin.ext h.symm)
    have h0 : ¬ (w₀.1 = 0 ∧ w₁.1 = 0) := fun ⟨a, b⟩ ↦ hne_val (a.trans b.symm)
    simp [diagLineDist, hne_val, h0, hf0]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma isProbDist_diagLineDist {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hle : v 0 ≤ v 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ ((v 0 : ℝ) - 1) / (v 0 : ℝ)) :
    ProbabilityTheory.IsProbDist (diagLineDist v hle α) := by
  have hv0' : (1 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv0
  have hv0pos : (0 : ℝ) < (v 0 : ℝ) := by linarith
  have hsub : 0 < (v 0 : ℝ) - 1 := by linarith
  have hα_lt_one : α < 1 := by
    have : ((v 0 : ℝ) - 1) / (v 0 : ℝ) < 1 := by rw [div_lt_one hv0pos]; linarith
    linarith
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun c ↦ ?_, ?_⟩
  · simp only [diagLineDist]
    split_ifs
    · linarith
    · exact div_nonneg hα0 (le_of_lt hsub)
    · exact le_rfl
  · rw [sum_aggregateIdentity_two]
    simp_rw [sum_row_diagLineDist hle α (fun x ↦ x) rfl]
    rw [sum_fin_ite_zero (Nat.zero_lt_of_lt hv0)]
    have hsub_ne : (v 0 : ℝ) - 1 ≠ 0 := ne_of_gt hsub
    field_simp
    ring

lemma sum_sq_diagLineDist {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hle : v 0 ≤ v 1) (α : ℝ) :
    ∑ c : AggregateIdentity v, (diagLineDist v hle α c) ^ 2 =
      (1 - α) ^ 2 + α ^ 2 / ((v 0 : ℝ) - 1) := by
  have hv0' : (1 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv0
  have hsub : (v 0 : ℝ) - 1 ≠ 0 := by linarith
  rw [sum_aggregateIdentity_two]
  simp_rw [sum_row_diagLineDist hle α (fun x ↦ x ^ 2) (by norm_num)]
  rw [sum_fin_ite_zero (Nat.zero_lt_of_lt hv0)]
  field_simp

lemma sharedIdentity_diagLineDist {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hle : v 0 ≤ v 1) (α : ℝ) :
    sharedIdentity v (diagLineDist v hle α) =
      (1 - α) ^ 2 + α ^ 2 / ((v 0 : ℝ) - 1) := by
  have hv0' : (1 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv0
  have hsub : (v 0 : ℝ) - 1 ≠ 0 := by linarith
  have hmarg0 : ∀ w₀ : Fin (v 0),
      traitMarginal v (diagLineDist v hle α) 0 w₀ =
        if w₀.1 = 0 then 1 - α else α / ((v 0 : ℝ) - 1) := by
    intro w₀
    rw [traitMarginal_two_zero]
    exact sum_row_diagLineDist hle α id rfl w₀
  have hmarg1 : ∀ w₁ : Fin (v 1),
      traitMarginal v (diagLineDist v hle α) 1 w₁ =
        if w₁.1 = 0 then 1 - α
        else if w₁.1 < v 0 then α / ((v 0 : ℝ) - 1)
        else 0 := by
    intro w₁
    rw [traitMarginal_two_one]
    by_cases hw1_lt : w₁.1 < v 0
    · let w₀₁ : Fin (v 0) := ⟨w₁.1, hw1_lt⟩
      rw [Finset.sum_eq_single w₀₁]
      · by_cases hw1 : w₁.1 = 0 <;> simp [diagLineDist, w₀₁, hw1, hw1_lt]
      · intro w₀ _ hne
        have hne_val : w₀.1 ≠ w₁.1 := fun h ↦ hne (Fin.ext h)
        have h0 : ¬ (w₀.1 = 0 ∧ w₁.1 = 0) := fun ⟨a, b⟩ ↦ hne_val (a.trans b.symm)
        simp [diagLineDist, hne_val, h0]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · have hw1_ne0 : w₁.1 ≠ 0 := by omega
      simp only [hw1_ne0, ite_false, hw1_lt]
      refine Finset.sum_eq_zero fun w₀ _ ↦ ?_
      have hne_val : w₀.1 ≠ w₁.1 := by omega
      have h0 : ¬ (w₀.1 = 0 ∧ w₁.1 = 0) := fun ⟨_, b⟩ ↦ hw1_ne0 b
      simp [diagLineDist, hne_val, h0]
  have hsum0 : ∑ w₀ : Fin (v 0), (traitMarginal v (diagLineDist v hle α) 0 w₀) ^ 2 =
      (1 - α) ^ 2 + α ^ 2 / ((v 0 : ℝ) - 1) := by
    have hsq : ∀ w₀ : Fin (v 0), (traitMarginal v (diagLineDist v hle α) 0 w₀) ^ 2 =
        if w₀.1 = 0 then (1 - α) ^ 2 else (α / ((v 0 : ℝ) - 1)) ^ 2 := by
      intro w₀; rw [hmarg0]; split_ifs <;> rfl
    simp_rw [hsq, sum_fin_ite_zero (Nat.zero_lt_of_lt hv0)]
    field_simp
  have hsum1 : ∑ w₁ : Fin (v 1), (traitMarginal v (diagLineDist v hle α) 1 w₁) ^ 2 =
      (1 - α) ^ 2 + α ^ 2 / ((v 0 : ℝ) - 1) := by
    have hsplit : ∀ w₁ : Fin (v 1),
        (traitMarginal v (diagLineDist v hle α) 1 w₁) ^ 2 =
          if w₁.1 < v 0 then
            (if w₁.1 = 0 then (1 - α) ^ 2 else (α / ((v 0 : ℝ) - 1)) ^ 2)
          else 0 := by
      intro w₁
      rw [hmarg1]
      by_cases hlt : w₁.1 < v 0
      · by_cases h0 : w₁.1 = 0
        · simp only [h0, ite_true, Nat.zero_lt_of_lt hv0]
        · simp [hlt, h0]
      · split_ifs with h1
        · omega
        · norm_num
    simp_rw [hsplit, ← Finset.sum_filter]
    have hbij : ∑ w₁ ∈ Finset.univ.filter (fun w₁ : Fin (v 1) ↦ w₁.1 < v 0),
        (if w₁.1 = 0 then (1 - α) ^ 2 else (α / ((v 0 : ℝ) - 1)) ^ 2) =
        ∑ w₀ : Fin (v 0),
          (if w₀.1 = 0 then (1 - α) ^ 2 else (α / ((v 0 : ℝ) - 1)) ^ 2) := by
      refine Finset.sum_bij (fun w₁ hw₁ ↦ (⟨w₁.1, (Finset.mem_filter.mp hw₁).2⟩ : Fin (v 0)))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro w₀ _
        refine ⟨⟨w₀.1, lt_of_lt_of_le w₀.2 hle⟩, ?_, rfl⟩
        simp
      · intro w₁ _
        rfl
    rw [hbij, sum_fin_ite_zero (Nat.zero_lt_of_lt hv0)]
    field_simp
  rw [sharedIdentity_two_eq, hsum0, hsum1]
  ring

private lemma two_trait_C_props {v : Fin 2 → ℕ} (hv0 : 0 < v 0) (hv1 : 0 < v 1)
    (h1 : 1 < v 0 * v 1) :
    (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) ∧
    (0 : ℝ) < (numAggregateIdentities v : ℝ) ∧
    (numAggregateIdentities v : ℝ) ≠ 0 ∧
    (numAggregateIdentities v : ℝ) - 1 ≠ 0 ∧
    (v 0 : ℝ) * (v 1 : ℝ) - 1 ≠ 0 := by
  have hv0pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.mpr hv0
  have hv1pos : (0 : ℝ) < (v 1 : ℝ) := Nat.cast_pos.mpr hv1
  have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
    rw [numAggregateIdentities_two, Nat.cast_mul]
  have hC1 : (1 : ℝ) < (numAggregateIdentities v : ℝ) := by
    rw [numAggregateIdentities_two]; exact_mod_cast h1
  have hCpos : (0 : ℝ) < (numAggregateIdentities v : ℝ) := by positivity
  exact ⟨hC_eq, hCpos, ne_of_gt hCpos, by linarith, by linarith⟩

theorem segment_P1_P4_subset_attainableRegion {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hle : v 0 ≤ v 1) :
    segment ℝ vertexP1 (vertexP4 v) ⊆ attainableRegion v := by
  have hv0' : (1 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv0
  have hv0pos : (0 : ℝ) < (v 0 : ℝ) := by linarith
  have hv0ne : (v 0 : ℝ) ≠ 0 := ne_of_gt hv0pos
  have hsub : 0 < (v 0 : ℝ) - 1 := by linarith
  rcases two_trait_C_props (Nat.zero_lt_of_lt hv0) (by omega) (by nlinarith) with
    ⟨hC_eq, _, _, _, hCsub⟩
  rintro q ⟨a, b, ha, hb, hab, rfl⟩
  let α : ℝ := (((v 0 : ℝ) - 1) / (v 0 : ℝ)) * (1 - Real.sqrt a)
  have ha_le : a ≤ 1 := by linarith
  have hsqa0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hsqa1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha_le
  have hα0 : 0 ≤ α := mul_nonneg (div_nonneg (le_of_lt hsub) (le_of_lt hv0pos)) (by linarith)
  have hα1 : α ≤ ((v 0 : ℝ) - 1) / (v 0 : ℝ) := by
    have hfac : 0 ≤ ((v 0 : ℝ) - 1) / (v 0 : ℝ) := div_nonneg (le_of_lt hsub) (le_of_lt hv0pos)
    nlinarith
  have hval : (1 - α) ^ 2 + α ^ 2 / ((v 0 : ℝ) - 1) = a + b * (1 / (v 0 : ℝ)) := by
    have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hb_eq : b = 1 - a := by linarith
    have hsub_ne : (v 0 : ℝ) - 1 ≠ 0 := ne_of_gt hsub
    simp only [α, hb_eq]
    field_simp
    ring_nf
    rw [hsq]
  refine ⟨diagLineDist v hle α, isProbDist_diagLineDist hv0 hle hα0 hα1, ?_, ?_⟩
  · rw [intersectionalDiversity_def, sum_sq_diagLineDist hv0 hle α, hval, hC_eq]
    simp only [vertexP1, vertexP4, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero,
      zero_add, hC_eq]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    field_simp
    ring
  · rw [sharedIdentity_diagLineDist hv0 hle α, hval]
    simp [vertexP1, vertexP4]

/-! ### Segment $L_{23}$: Row-Biased Distribution Family Between $P_2$ and $P_3$ -/

/-- Row-biased probability family $x(\alpha) = \frac{1}{C} e + \alpha x^{v_2}$ with
$x^{v_2} = ((v_1 - 1)\epsilon, -\epsilon, \dots, -\epsilon)^*$ for $0 \le \alpha \le \frac{1}{C}$
(`sec:proofs`). -/
noncomputable def rowBiasDist (v : Fin 2 → ℕ) (α : ℝ) (c : AggregateIdentity v) : ℝ :=
  if (c 0).1 = 0 then
    1 / (numAggregateIdentities v : ℝ) + α * ((v 0 : ℝ) - 1)
  else
    1 / (numAggregateIdentities v : ℝ) - α

lemma isProbDist_rowBiasDist {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hv1 : 0 < v 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (numAggregateIdentities v : ℝ)) :
    ProbabilityTheory.IsProbDist (rowBiasDist v α) := by
  have hv0' : (1 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv0
  have hCpos : (0 : ℝ) < (numAggregateIdentities v : ℝ) :=
    Nat.cast_pos.mpr (by rw [numAggregateIdentities_two]; exact Nat.mul_pos (by omega) hv1)
  have hCne : (numAggregateIdentities v : ℝ) ≠ 0 := ne_of_gt hCpos
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun c ↦ ?_, ?_⟩
  · simp only [rowBiasDist]
    split_ifs
    · have : 0 ≤ α * ((v 0 : ℝ) - 1) := mul_nonneg hα0 (by linarith)
      positivity
    · linarith
  · rw [sum_aggregateIdentity_two]
    suffices h :
        (v 1 : ℝ) * ∑ w₀ : Fin (v 0),
          (if w₀.1 = 0 then 1 / (numAggregateIdentities v : ℝ) + α * ((v 0 : ℝ) - 1)
          else 1 / (numAggregateIdentities v : ℝ) - α) = 1 by
      simpa [rowBiasDist, Finset.mul_sum, mul_ite, mul_add, mul_sub] using h
    rw [sum_fin_ite_zero (Nat.zero_lt_of_lt hv0)]
    have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
      rw [numAggregateIdentities_two, Nat.cast_mul]
    rw [hC_eq]
    have hv0ne : (v 0 : ℝ) ≠ 0 := by linarith
    have hv1ne : (v 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv1)
    field_simp
    ring

lemma sum_sq_rowBiasDist {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hv1 : 0 < v 1) (α : ℝ) :
    ∑ c : AggregateIdentity v, (rowBiasDist v α c) ^ 2 =
      1 / (numAggregateIdentities v : ℝ) +
        α ^ 2 * (numAggregateIdentities v : ℝ) * ((v 0 : ℝ) - 1) := by
  have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
    rw [numAggregateIdentities_two, Nat.cast_mul]
  have hv0' : (1 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv0
  have hv0ne : (v 0 : ℝ) ≠ 0 := by linarith
  have hv1ne : (v 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv1)
  rw [sum_aggregateIdentity_two]
  suffices h :
      (v 1 : ℝ) * ∑ w₀ : Fin (v 0),
        (if w₀.1 = 0 then (1 / (numAggregateIdentities v : ℝ) + α * ((v 0 : ℝ) - 1)) ^ 2
        else (1 / (numAggregateIdentities v : ℝ) - α) ^ 2) =
      1 / (numAggregateIdentities v : ℝ) +
        α ^ 2 * (numAggregateIdentities v : ℝ) * ((v 0 : ℝ) - 1) by
    simpa [rowBiasDist, Finset.mul_sum, mul_ite, ite_pow] using h
  rw [sum_fin_ite_zero (Nat.zero_lt_of_lt hv0), hC_eq]
  field_simp
  ring

lemma sharedIdentity_rowBiasDist {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hv1 : 0 < v 1) (α : ℝ) :
    sharedIdentity v (rowBiasDist v α) =
      sharedIdentityMin v +
        (1 / 2 : ℝ) * α ^ 2 * (numAggregateIdentities v : ℝ) * (v 1 : ℝ) * ((v 0 : ℝ) - 1) := by
  have hv0' : (1 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv0
  have hv0ne : (v 0 : ℝ) ≠ 0 := by linarith
  have hv1ne : (v 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv1)
  have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
    rw [numAggregateIdentities_two, Nat.cast_mul]
  have hmarg0 : ∀ w₀ : Fin (v 0),
      traitMarginal v (rowBiasDist v α) 0 w₀ =
        if w₀.1 = 0 then 1 / (v 0 : ℝ) + α * (v 1 : ℝ) * ((v 0 : ℝ) - 1)
        else 1 / (v 0 : ℝ) - α * (v 1 : ℝ) := by
    intro w₀
    rw [traitMarginal_two_zero]
    suffices h :
        (v 1 : ℝ) *
          (if w₀.1 = 0 then 1 / (numAggregateIdentities v : ℝ) + α * ((v 0 : ℝ) - 1)
          else 1 / (numAggregateIdentities v : ℝ) - α) =
        if w₀.1 = 0 then 1 / (v 0 : ℝ) + α * (v 1 : ℝ) * ((v 0 : ℝ) - 1)
        else 1 / (v 0 : ℝ) - α * (v 1 : ℝ) by
      simpa [rowBiasDist, mul_ite, mul_add, mul_sub] using h
    by_cases hw0 : w₀.1 = 0 <;> simp [hw0, hC_eq] <;> field_simp
  have hmarg1 : ∀ w₁ : Fin (v 1),
      traitMarginal v (rowBiasDist v α) 1 w₁ = 1 / (v 1 : ℝ) := by
    intro w₁
    rw [traitMarginal_two_one]
    suffices h :
        (∑ w₀ : Fin (v 0),
          if w₀.1 = 0 then 1 / (numAggregateIdentities v : ℝ) + α * ((v 0 : ℝ) - 1)
          else 1 / (numAggregateIdentities v : ℝ) - α) = 1 / (v 1 : ℝ) by
      simpa [rowBiasDist] using h
    rw [sum_fin_ite_zero (Nat.zero_lt_of_lt hv0), hC_eq]
    field_simp
    ring
  have hsum0 : ∑ w₀ : Fin (v 0), (traitMarginal v (rowBiasDist v α) 0 w₀) ^ 2 =
      1 / (v 0 : ℝ) + α ^ 2 * (v 0 : ℝ) * (v 1 : ℝ) ^ 2 * ((v 0 : ℝ) - 1) := by
    have hsq : ∀ w₀ : Fin (v 0), (traitMarginal v (rowBiasDist v α) 0 w₀) ^ 2 =
        if w₀.1 = 0 then (1 / (v 0 : ℝ) + α * (v 1 : ℝ) * ((v 0 : ℝ) - 1)) ^ 2
        else (1 / (v 0 : ℝ) - α * (v 1 : ℝ)) ^ 2 := by
      intro w₀; rw [hmarg0]; split_ifs <;> rfl
    simp_rw [hsq, sum_fin_ite_zero (Nat.zero_lt_of_lt hv0)]
    field_simp
    ring
  have hsum1 : ∑ w₁ : Fin (v 1), (traitMarginal v (rowBiasDist v α) 1 w₁) ^ 2 =
      1 / (v 1 : ℝ) := by
    simp_rw [hmarg1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hv_pos : ∀ t, 0 < v t := by
    intro t; fin_cases t
    · exact Nat.zero_lt_of_lt hv0
    · exact hv1
  rw [sharedIdentity_two_eq, hsum0, hsum1, sharedIdentityMin_two hv_pos, hC_eq]
  field_simp
  ring

theorem segment_P2_P3_subset_attainableRegion {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hv1 : 1 < v 1) :
    segment ℝ (vertexP2 v) (vertexP3 v) ⊆ attainableRegion v := by
  have hv0' : (1 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv0
  have hv1' : (1 : ℝ) < (v 1 : ℝ) := by exact_mod_cast hv1
  rcases two_trait_C_props (Nat.zero_lt_of_lt hv0) (Nat.zero_lt_of_lt hv1) (by nlinarith) with
    ⟨hC_eq, hCpos, hCne, _, hCsub⟩
  have hv1ne : (v 1 : ℝ) ≠ 0 := by linarith
  have hv_pos : ∀ t, 0 < v t := by
    intro t; fin_cases t
    · exact Nat.zero_lt_of_lt hv0
    · exact Nat.zero_lt_of_lt hv1
  rintro q ⟨a, b, ha, hb, hab, rfl⟩
  let α : ℝ := (1 / (numAggregateIdentities v : ℝ)) * Real.sqrt a
  have ha_le : a ≤ 1 := by linarith
  have hsqa0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hsqa1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha_le
  have hα0 : 0 ≤ α := mul_nonneg (one_div_nonneg.mpr (le_of_lt hCpos)) hsqa0
  have hα1 : α ≤ 1 / (numAggregateIdentities v : ℝ) := by
    have : 0 ≤ 1 / (numAggregateIdentities v : ℝ) := one_div_nonneg.mpr (le_of_lt hCpos)
    nlinarith
  have hαsq : α ^ 2 = (1 / (numAggregateIdentities v : ℝ)) ^ 2 * a := by
    simp only [α, mul_pow, Real.sq_sqrt ha]
  refine ⟨rowBiasDist v α, isProbDist_rowBiasDist hv0 (Nat.zero_lt_of_lt hv1) hα0 hα1, ?_, ?_⟩
  · rw [intersectionalDiversity_def, sum_sq_rowBiasDist hv0 (Nat.zero_lt_of_lt hv1) α, hαsq]
    simp only [vertexP2, vertexP3, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq, hC_eq]
    field_simp
    ring
  · rw [sharedIdentity_rowBiasDist hv0 (Nat.zero_lt_of_lt hv1) α, hαsq,
      sharedIdentityMin_two hv_pos]
    simp only [vertexP2, vertexP3, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq, hC_eq]
    field_simp
    ring

/-! ### Segment $L_{12}$: Single-Row Distribution Family Between $P_1$ and $P_2$ -/

/-- Single-row probability family
$x(\alpha) = (\frac{1}{v_2}\epsilon + \alpha v_1 z, 0, \dots, 0)^*$ with
$z = (v_2 - 1, -1, \dots, -1)^*$ for $0 \le \alpha \le \frac{1}{C}$ (`sec:proofs`). -/
noncomputable def firstRowDist (v : Fin 2 → ℕ) (α : ℝ) (c : AggregateIdentity v) : ℝ :=
  if (c 0).1 = 0 ∧ (c 1).1 = 0 then
    1 / (v 1 : ℝ) + α * (v 0 : ℝ) * ((v 1 : ℝ) - 1)
  else if (c 0).1 = 0 then
    1 / (v 1 : ℝ) - α * (v 0 : ℝ)
  else 0

lemma isProbDist_firstRowDist {v : Fin 2 → ℕ} (hv0 : 0 < v 0) (hv1 : 1 < v 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / (numAggregateIdentities v : ℝ)) :
    ProbabilityTheory.IsProbDist (firstRowDist v α) := by
  have hv0pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.mpr hv0
  have hv1' : (1 : ℝ) < (v 1 : ℝ) := by exact_mod_cast hv1
  have hv1ne : (v 1 : ℝ) ≠ 0 := by linarith
  have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
    rw [numAggregateIdentities_two, Nat.cast_mul]
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun c ↦ ?_, ?_⟩
  · simp only [firstRowDist]
    split_ifs
    · have : 0 ≤ α * (v 0 : ℝ) * ((v 1 : ℝ) - 1) :=
        mul_nonneg (mul_nonneg hα0 (le_of_lt hv0pos)) (by linarith)
      positivity
    · have hle : α * (v 0 : ℝ) ≤ 1 / (v 1 : ℝ) := by
        rw [hC_eq] at hα1
        have hmul := mul_le_mul_of_nonneg_right hα1 (le_of_lt hv0pos)
        calc α * (v 0 : ℝ) ≤ (1 / ((v 0 : ℝ) * (v 1 : ℝ))) * (v 0 : ℝ) := hmul
          _ = 1 / (v 1 : ℝ) := by
              have hv0ne : (v 0 : ℝ) ≠ 0 := ne_of_gt hv0pos
              field_simp
      linarith
    · exact le_rfl
  · rw [sum_aggregateIdentity_two]
    let z₀ : Fin (v 0) := ⟨0, hv0⟩
    rw [Finset.sum_eq_single z₀]
    · have hrow0 : ∀ w₁ : Fin (v 1),
          firstRowDist v α (mkIdentity2 v z₀ w₁) =
            if w₁.1 = 0 then 1 / (v 1 : ℝ) + α * (v 0 : ℝ) * ((v 1 : ℝ) - 1)
            else 1 / (v 1 : ℝ) - α * (v 0 : ℝ) := by
        intro w₁; simp [firstRowDist, z₀]
      simp_rw [hrow0]
      rw [sum_fin_ite_zero (Nat.zero_lt_of_lt hv1)]
      field_simp
      ring
    · intro w₀ _ hne
      have hw0 : w₀.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      refine Finset.sum_eq_zero fun w₁ _ ↦ ?_
      simp [firstRowDist, hw0]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma sum_sq_firstRowDist {v : Fin 2 → ℕ} (hv0 : 0 < v 0) (hv1 : 1 < v 1) (α : ℝ) :
    ∑ c : AggregateIdentity v, (firstRowDist v α c) ^ 2 =
      1 / (v 1 : ℝ) + α ^ 2 * (numAggregateIdentities v : ℝ) * (v 0 : ℝ) * ((v 1 : ℝ) - 1) := by
  have hv1' : (1 : ℝ) < (v 1 : ℝ) := by exact_mod_cast hv1
  have hv1ne : (v 1 : ℝ) ≠ 0 := by linarith
  have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
    rw [numAggregateIdentities_two, Nat.cast_mul]
  rw [sum_aggregateIdentity_two]
  let z₀ : Fin (v 0) := ⟨0, hv0⟩
  rw [Finset.sum_eq_single z₀]
  · have hrow0 : ∀ w₁ : Fin (v 1),
        (firstRowDist v α (mkIdentity2 v z₀ w₁)) ^ 2 =
          if w₁.1 = 0 then (1 / (v 1 : ℝ) + α * (v 0 : ℝ) * ((v 1 : ℝ) - 1)) ^ 2
          else (1 / (v 1 : ℝ) - α * (v 0 : ℝ)) ^ 2 := by
      intro w₁; by_cases hw1 : w₁.1 = 0 <;> simp [firstRowDist, z₀, hw1]
    simp_rw [hrow0]
    rw [sum_fin_ite_zero (Nat.zero_lt_of_lt hv1), hC_eq]
    field_simp
    ring
  · intro w₀ _ hne
    have hw0 : w₀.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    refine Finset.sum_eq_zero fun w₁ _ ↦ ?_
    simp [firstRowDist, hw0]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma sharedIdentity_firstRowDist {v : Fin 2 → ℕ} (hv0 : 0 < v 0) (hv1 : 1 < v 1) (α : ℝ) :
    sharedIdentity v (firstRowDist v α) =
      ((v 1 : ℝ) + 1) / (2 * (v 1 : ℝ)) +
        (1 / 2 : ℝ) * α ^ 2 * (numAggregateIdentities v : ℝ) * (v 0 : ℝ) * ((v 1 : ℝ) - 1) := by
  have hv1' : (1 : ℝ) < (v 1 : ℝ) := by exact_mod_cast hv1
  have hv1ne : (v 1 : ℝ) ≠ 0 := by linarith
  have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
    rw [numAggregateIdentities_two, Nat.cast_mul]
  have hmarg0 : ∀ w₀ : Fin (v 0),
      traitMarginal v (firstRowDist v α) 0 w₀ = if w₀.1 = 0 then 1 else 0 := by
    intro w₀
    rw [traitMarginal_two_zero]
    by_cases hw0 : w₀.1 = 0
    · simp only [firstRowDist, mkIdentity2_zero, mkIdentity2_one, hw0, true_and, ite_true]
      rw [sum_fin_ite_zero (Nat.zero_lt_of_lt hv1)]
      field_simp
      ring
    · simp only [hw0, ite_false]
      refine Finset.sum_eq_zero fun w₁ _ ↦ ?_
      simp [firstRowDist, hw0]
  have hmarg1 : ∀ w₁ : Fin (v 1),
      traitMarginal v (firstRowDist v α) 1 w₁ =
        if w₁.1 = 0 then 1 / (v 1 : ℝ) + α * (v 0 : ℝ) * ((v 1 : ℝ) - 1)
        else 1 / (v 1 : ℝ) - α * (v 0 : ℝ) := by
    intro w₁
    rw [traitMarginal_two_one]
    let z₀ : Fin (v 0) := ⟨0, hv0⟩
    rw [Finset.sum_eq_single z₀]
    · simp [firstRowDist, z₀]
    · intro w₀ _ hne
      have hw0 : w₀.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [firstRowDist, hw0]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hsum0 : ∑ w₀ : Fin (v 0), (traitMarginal v (firstRowDist v α) 0 w₀) ^ 2 = 1 := by
    let z₀ : Fin (v 0) := ⟨0, hv0⟩
    rw [Finset.sum_eq_single z₀]
    · simp [hmarg0, z₀]
    · intro w₀ _ hne
      have hw0 : w₀.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [hmarg0, hw0]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hsum1 : ∑ w₁ : Fin (v 1), (traitMarginal v (firstRowDist v α) 1 w₁) ^ 2 =
      1 / (v 1 : ℝ) + α ^ 2 * (numAggregateIdentities v : ℝ) * (v 0 : ℝ) * ((v 1 : ℝ) - 1) := by
    have hsq : ∀ w₁ : Fin (v 1), (traitMarginal v (firstRowDist v α) 1 w₁) ^ 2 =
        if w₁.1 = 0 then (1 / (v 1 : ℝ) + α * (v 0 : ℝ) * ((v 1 : ℝ) - 1)) ^ 2
        else (1 / (v 1 : ℝ) - α * (v 0 : ℝ)) ^ 2 := by
      intro w₁; rw [hmarg1]; split_ifs <;> rfl
    simp_rw [hsq, sum_fin_ite_zero (Nat.zero_lt_of_lt hv1), hC_eq]
    field_simp
    ring
  rw [sharedIdentity_two_eq, hsum0, hsum1, hC_eq]
  field_simp
  ring

theorem segment_P1_P2_subset_attainableRegion {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hv1 : 1 < v 1) :
    segment ℝ vertexP1 (vertexP2 v) ⊆ attainableRegion v := by
  have hv0' : (1 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv0
  have hv1' : (1 : ℝ) < (v 1 : ℝ) := by exact_mod_cast hv1
  rcases two_trait_C_props (Nat.zero_lt_of_lt hv0) (Nat.zero_lt_of_lt hv1) (by nlinarith) with
    ⟨hC_eq, hCpos, hCne, _, hCsub⟩
  have hv1ne : (v 1 : ℝ) ≠ 0 := by linarith
  rintro q ⟨a, b, ha, hb, hab, rfl⟩
  let α : ℝ := (1 / (numAggregateIdentities v : ℝ)) * Real.sqrt a
  have ha_le : a ≤ 1 := by linarith
  have hsqa0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hsqa1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha_le
  have hα0 : 0 ≤ α := mul_nonneg (one_div_nonneg.mpr (le_of_lt hCpos)) hsqa0
  have hα1 : α ≤ 1 / (numAggregateIdentities v : ℝ) := by
    have : 0 ≤ 1 / (numAggregateIdentities v : ℝ) := one_div_nonneg.mpr (le_of_lt hCpos)
    nlinarith
  have hαsq : α ^ 2 = (1 / (numAggregateIdentities v : ℝ)) ^ 2 * a := by
    simp only [α, mul_pow, Real.sq_sqrt ha]
  refine ⟨firstRowDist v α, isProbDist_firstRowDist (Nat.zero_lt_of_lt hv0) hv1 hα0 hα1, ?_, ?_⟩
  · rw [intersectionalDiversity_def, sum_sq_firstRowDist (Nat.zero_lt_of_lt hv0) hv1 α, hαsq]
    simp only [vertexP1, vertexP2, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq, hC_eq]
    field_simp
    ring
  · rw [sharedIdentity_firstRowDist (Nat.zero_lt_of_lt hv0) hv1 α, hαsq]
    simp only [vertexP1, vertexP2, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq, hC_eq]
    field_simp
    ring

/-! ### Boundary Line Equations and Right-Upper Edge Bound -/

/-- The upper bound line $\mathcal{S} = 1 - \frac{C - 1}{2 C} \mathcal{D}$ from Theorem 1(i)
contains the segment $L_{12}$. -/
theorem segment_P1_P2_on_upper_line {v : Fin 2 → ℕ} (hv0 : 0 < v 0) (hv1 : 1 < v 1)
    {q : ℝ × ℝ} (hq : q ∈ segment ℝ vertexP1 (vertexP2 v)) :
    q.2 =
      1 - (((numAggregateIdentities v : ℝ) - 1) / (2 * (numAggregateIdentities v : ℝ))) * q.1 := by
  have hv1' : (1 : ℝ) < (v 1 : ℝ) := by exact_mod_cast hv1
  rcases two_trait_C_props hv0 (Nat.zero_lt_of_lt hv1) (by nlinarith) with
    ⟨hC_eq, _, _, _, hCsub⟩
  have hv1ne : (v 1 : ℝ) ≠ 0 := by linarith
  rw [mul_comm] at hCsub
  rcases hq with ⟨a, b, _, _, hab, rfl⟩
  simp only [vertexP1, vertexP2, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add,
    mul_one, hC_eq]
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq]
  field_simp
  ring

/-- The lower bound line $\mathcal{S} = 1 - \frac{C - 1}{C} \mathcal{D}$ from Theorem 1(i)
contains the segment $L_{14}$. -/
theorem segment_P1_P4_on_lower_line {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hv1 : 0 < v 1)
    {q : ℝ × ℝ} (hq : q ∈ segment ℝ vertexP1 (vertexP4 v)) :
    q.2 = 1 - (((numAggregateIdentities v : ℝ) - 1) / (numAggregateIdentities v : ℝ)) * q.1 := by
  have hv0' : (1 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv0
  rcases two_trait_C_props (Nat.zero_lt_of_lt hv0) hv1 (by nlinarith) with
    ⟨hC_eq, _, _, _, hCsub⟩
  have hv0ne : (v 0 : ℝ) ≠ 0 := by linarith
  rcases hq with ⟨a, b, _, _, hab, rfl⟩
  simp only [vertexP1, vertexP4, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add,
    mul_one, hC_eq]
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq]
  field_simp
  ring

/-- Every point $(d, s)$ on the segment $L_{23}$ satisfies
$2 C s = (v_1 + v_2) + v_2 (C - 1)(1 - d)$. -/
theorem segment_P2_P3_on_right_upper_line {v : Fin 2 → ℕ} (hv0 : 1 < v 0) (hv1 : 1 < v 1)
    {q : ℝ × ℝ} (hq : q ∈ segment ℝ (vertexP2 v) (vertexP3 v)) :
    2 * (numAggregateIdentities v : ℝ) * q.2 =
      ((v 0 : ℝ) + (v 1 : ℝ)) + (v 1 : ℝ) * ((numAggregateIdentities v : ℝ) - 1) * (1 - q.1) := by
  have hv1' : (1 : ℝ) < (v 1 : ℝ) := by exact_mod_cast hv1
  rcases two_trait_C_props (Nat.zero_lt_of_lt hv0) (Nat.zero_lt_of_lt hv1) (by nlinarith) with
    ⟨hC_eq, _, _, _, hCsub⟩
  have hv1ne : (v 1 : ℝ) ≠ 0 := by linarith
  rcases hq with ⟨a, b, _, _, hab, rfl⟩
  simp only [vertexP2, vertexP3, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, hC_eq]
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]
  field_simp
  ring

/-- Sharp right-upper edge bound for $T = 2$ and $v_1 \le v_2$: every attainable pair
$(d, s) \in \mathcal{A}$ satisfies $2 C s \le (v_1 + v_2) + v_2 (C - 1)(1 - d)$, with equality
along $L_{23}$. -/
theorem attainableRegion_right_upper_bound {v : Fin 2 → ℕ} (hv0 : 0 < v 0) (hle : v 0 ≤ v 1)
    {q : ℝ × ℝ} (hq : q ∈ attainableRegion v) :
    2 * (numAggregateIdentities v : ℝ) * q.2 ≤
      ((v 0 : ℝ) + (v 1 : ℝ)) + (v 1 : ℝ) * ((numAggregateIdentities v : ℝ) - 1) * (1 - q.1) := by
  have hv0pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.mpr hv0
  have hv1pos : (0 : ℝ) < (v 1 : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hv0 hle)
  have hv0ne : (v 0 : ℝ) ≠ 0 := ne_of_gt hv0pos
  have hv1ne : (v 1 : ℝ) ≠ 0 := ne_of_gt hv1pos
  have hC_eq : (numAggregateIdentities v : ℝ) = (v 0 : ℝ) * (v 1 : ℝ) := by
    rw [numAggregateIdentities_two, Nat.cast_mul]
  have hCpos : (0 : ℝ) < (numAggregateIdentities v : ℝ) := by rw [hC_eq]; positivity
  have hCne : (numAggregateIdentities v : ℝ) ≠ 0 := ne_of_gt hCpos
  rcases q with ⟨d₀, s₀⟩
  rcases hq with ⟨p, hp, rfl, rfl⟩
  let C : ℝ := (numAggregateIdentities v : ℝ)
  let d : Fin (v 0) → Fin (v 1) → ℝ := fun w₀ w₁ ↦ p (mkIdentity2 v w₀ w₁) - 1 / C
  let R : Fin (v 0) → ℝ := fun w₀ ↦ ∑ w₁ : Fin (v 1), d w₀ w₁
  let K : Fin (v 1) → ℝ := fun w₁ ↦ ∑ w₀ : Fin (v 0), d w₀ w₁
  let e : Fin (v 0) → Fin (v 1) → ℝ :=
    fun w₀ w₁ ↦ d w₀ w₁ - R w₀ / (v 1 : ℝ) - K w₁ / (v 0 : ℝ)
  have hd_sum : ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), d w₀ w₁ = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← sum_aggregateIdentity_two, hp.sum_eq_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← hC_eq]
    change 1 - C * (1 / C) = 0
    have hCne' : C ≠ 0 := hCne
    field_simp
    ring
  have hR_sum : ∑ w₀ : Fin (v 0), R w₀ = 0 := hd_sum
  have hK_sum : ∑ w₁ : Fin (v 1), K w₁ = 0 := by
    rw [Finset.sum_comm]; exact hd_sum
  have horth :
      ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), d w₀ w₁ ^ 2 =
        (1 / (v 1 : ℝ)) * ∑ w₀ : Fin (v 0), R w₀ ^ 2 +
        (1 / (v 0 : ℝ)) * ∑ w₁ : Fin (v 1), K w₁ ^ 2 +
        ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), e w₀ w₁ ^ 2 := by
    have hd_eq : ∀ w₀ w₁, d w₀ w₁ = e w₀ w₁ + R w₀ / (v 1 : ℝ) + K w₁ / (v 0 : ℝ) := by
      intro w₀ w₁; simp only [e]; ring
    have he_row : ∀ w₀, ∑ w₁ : Fin (v 1), e w₀ w₁ = 0 := by
      intro w₀
      simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.sum_div, hK_sum, zero_div, sub_zero]
      change R w₀ - (v 1 : ℝ) * (R w₀ / (v 1 : ℝ)) = 0
      field_simp
      ring
    have he_col : ∀ w₁, ∑ w₀ : Fin (v 0), e w₀ w₁ = 0 := by
      intro w₁
      simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.sum_div, hR_sum, zero_div, sub_zero]
      change K w₁ - (v 0 : ℝ) * (K w₁ / (v 0 : ℝ)) = 0
      field_simp
      ring
    have hsq_exp : ∀ w₀ w₁,
        d w₀ w₁ ^ 2 =
          e w₀ w₁ ^ 2 + (R w₀ / (v 1 : ℝ)) ^ 2 + (K w₁ / (v 0 : ℝ)) ^ 2 +
          2 * (R w₀ / (v 1 : ℝ)) * e w₀ w₁ +
          2 * (K w₁ / (v 0 : ℝ)) * e w₀ w₁ +
          2 * (R w₀ / (v 1 : ℝ)) * (K w₁ / (v 0 : ℝ)) := by
      intro w₀ w₁; rw [hd_eq]; ring
    simp_rw [hsq_exp, Finset.sum_add_distrib]
    have hc1 : ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), 2 * (R w₀ / (v 1 : ℝ)) * e w₀ w₁ = 0 := by
      refine Finset.sum_eq_zero fun w₀ _ ↦ ?_
      rw [← Finset.mul_sum, he_row, mul_zero]
    have hc2 : ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), 2 * (K w₁ / (v 0 : ℝ)) * e w₀ w₁ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun w₁ _ ↦ ?_
      rw [← Finset.mul_sum, he_col, mul_zero]
    have hc3 : ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1),
        2 * (R w₀ / (v 1 : ℝ)) * (K w₁ / (v 0 : ℝ)) = 0 := by
      have h1 : ∀ w₀ : Fin (v 0),
          ∑ w₁ : Fin (v 1), 2 * (R w₀ / (v 1 : ℝ)) * (K w₁ / (v 0 : ℝ)) = 0 := by
        intro w₀
        have : ∑ w₁ : Fin (v 1), 2 * (R w₀ / (v 1 : ℝ)) * (K w₁ / (v 0 : ℝ)) =
            (2 * (R w₀ / (v 1 : ℝ)) / (v 0 : ℝ)) * ∑ w₁ : Fin (v 1), K w₁ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w₁ _ ↦ by ring
        rw [this, hK_sum, mul_zero]
      simp_rw [h1, Finset.sum_const_zero]
    have hR2 : ∑ w₀ : Fin (v 0), ∑ _w₁ : Fin (v 1), (R w₀ / (v 1 : ℝ)) ^ 2 =
        (1 / (v 1 : ℝ)) * ∑ w₀ : Fin (v 0), R w₀ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₀ _ ↦ ?_
      field_simp
    have hK2 : ∑ _w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), (K w₁ / (v 0 : ℝ)) ^ 2 =
        (1 / (v 0 : ℝ)) * ∑ w₁ : Fin (v 1), K w₁ ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
      field_simp
    rw [hc1, hc2, hc3, hR2, hK2]
    ring
  have hp_sq : ∑ c : AggregateIdentity v, p c ^ 2 =
      1 / C + ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), d w₀ w₁ ^ 2 := by
    rw [sum_aggregateIdentity_two]
    have hp_eq : ∀ w₀ w₁, p (mkIdentity2 v w₀ w₁) ^ 2 =
        (1 / C) ^ 2 + 2 * (1 / C) * d w₀ w₁ + d w₀ w₁ ^ 2 := by
      intro w₀ w₁; simp only [d]; ring
    simp_rw [hp_eq, Finset.sum_add_distrib]
    have hlin : ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), 2 * (1 / C) * d w₀ w₁ = 0 := by
      have : ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), 2 * (1 / C) * d w₀ w₁ =
          (2 * (1 / C)) * ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), d w₀ w₁ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w₀ _ ↦ (Finset.mul_sum ..).symm
      rw [this, hd_sum, mul_zero]
    have hconst : ∑ _w₀ : Fin (v 0), ∑ _w₁ : Fin (v 1), (1 / C) ^ 2 = 1 / C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hC_eq' : (v 0 : ℝ) * (v 1 : ℝ) = C := hC_eq.symm
      have hCne' : C ≠ 0 := hCne
      calc (v 0 : ℝ) * ((v 1 : ℝ) * (1 / C) ^ 2)
          = ((v 0 : ℝ) * (v 1 : ℝ)) * (1 / C) ^ 2 := by ring
        _ = C * (1 / C) ^ 2 := by rw [hC_eq']
        _ = 1 / C := by field_simp
    rw [hconst, hlin]
    ring
  have hmarg0_sq : ∑ w₀ : Fin (v 0), (traitMarginal v p 0 w₀) ^ 2 =
      1 / (v 0 : ℝ) + ∑ w₀ : Fin (v 0), R w₀ ^ 2 := by
    have hm : ∀ w₀, traitMarginal v p 0 w₀ = 1 / (v 0 : ℝ) + R w₀ := by
      intro w₀
      rw [traitMarginal_two_zero]
      simp only [R, d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hC_eq' : C = (v 0 : ℝ) * (v 1 : ℝ) := hC_eq
      rw [hC_eq']
      field_simp
      ring
    have hm2 : ∀ w₀, (traitMarginal v p 0 w₀) ^ 2 =
        (1 / (v 0 : ℝ)) ^ 2 + 2 * (1 / (v 0 : ℝ)) * R w₀ + R w₀ ^ 2 := by
      intro w₀; rw [hm]; ring
    simp_rw [hm2, Finset.sum_add_distrib]
    have hlin : ∑ w₀ : Fin (v 0), 2 * (1 / (v 0 : ℝ)) * R w₀ = 0 := by
      rw [← Finset.mul_sum, hR_sum, mul_zero]
    have hconst : ∑ _w₀ : Fin (v 0), (1 / (v 0 : ℝ)) ^ 2 = 1 / (v 0 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hconst, hlin]
    ring
  have hmarg1_sq : ∑ w₁ : Fin (v 1), (traitMarginal v p 1 w₁) ^ 2 =
      1 / (v 1 : ℝ) + ∑ w₁ : Fin (v 1), K w₁ ^ 2 := by
    have hm : ∀ w₁, traitMarginal v p 1 w₁ = 1 / (v 1 : ℝ) + K w₁ := by
      intro w₁
      rw [traitMarginal_two_one]
      simp only [K, d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hC_eq' : C = (v 0 : ℝ) * (v 1 : ℝ) := hC_eq
      rw [hC_eq']
      field_simp
      ring
    have hm2 : ∀ w₁, (traitMarginal v p 1 w₁) ^ 2 =
        (1 / (v 1 : ℝ)) ^ 2 + 2 * (1 / (v 1 : ℝ)) * K w₁ + K w₁ ^ 2 := by
      intro w₁; rw [hm]; ring
    simp_rw [hm2, Finset.sum_add_distrib]
    have hlin : ∑ w₁ : Fin (v 1), 2 * (1 / (v 1 : ℝ)) * K w₁ = 0 := by
      rw [← Finset.mul_sum, hK_sum, mul_zero]
    have hconst : ∑ _w₁ : Fin (v 1), (1 / (v 1 : ℝ)) ^ 2 = 1 / (v 1 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hconst, hlin]
    ring
  have hD_rel : ((numAggregateIdentities v : ℝ) - 1) * (1 - intersectionalDiversity v p) =
      C * (∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), d w₀ w₁ ^ 2) := by
    rw [intersectionalDiversity_def, hp_sq]
    change (C - 1) * (1 - (C / (C - 1)) * (1 - (1 / C + ∑ w₀, ∑ w₁, d w₀ w₁ ^ 2))) =
      C * ∑ w₀, ∑ w₁, d w₀ w₁ ^ 2
    have hCne' : C ≠ 0 := hCne
    by_cases hCsub0 : C - 1 = 0
    · rw [hCsub0]
      simp only [div_zero, zero_mul, sub_zero, zero_eq_mul]
      have hC1 : C = 1 := by linarith
      have : v 0 * v 1 = 1 := by exact_mod_cast (hC_eq.symm.trans hC1)
      have hv01 : v 0 = 1 := by nlinarith
      have hv11 : v 1 = 1 := by nlinarith
      have hd0 : ∀ w₀ w₁, d w₀ w₁ = 0 := by
        intro w₀ w₁
        have hsum1 : ∑ a : Fin (v 0), ∑ b : Fin (v 1), d a b = 0 := hd_sum
        have hw0 : w₀ = ⟨0, hv0⟩ := Fin.ext (by omega)
        have hw1 : w₁ = ⟨0, lt_of_lt_of_le hv0 hle⟩ := Fin.ext (by omega)
        subst hw0 hw1
        have huniq0 : (Finset.univ : Finset (Fin (v 0))) = {⟨0, hv0⟩} := by
          ext x; simp [Fin.ext_iff, show x.1 = 0 by omega]
        have huniq1 : (Finset.univ : Finset (Fin (v 1))) = {⟨0, lt_of_lt_of_le hv0 hle⟩} := by
          ext x; simp [Fin.ext_iff, show x.1 = 0 by omega]
        rw [huniq0, huniq1] at hsum1
        simpa using hsum1
      simp [hd0]
    · field_simp
      ring
  have hS_rel : 2 * (numAggregateIdentities v : ℝ) * sharedIdentity v p =
      ((v 0 : ℝ) + (v 1 : ℝ)) +
        C * (∑ w₀ : Fin (v 0), R w₀ ^ 2) +
        C * (∑ w₁ : Fin (v 1), K w₁ ^ 2) := by
    rw [sharedIdentity_two_eq, hmarg0_sq, hmarg1_sq]
    change 2 * C * ((1 / 2) * ((1 / (v 0 : ℝ) + ∑ w₀, R w₀ ^ 2) +
      (1 / (v 1 : ℝ) + ∑ w₁, K w₁ ^ 2))) = _
    have hC_eq' : C = (v 0 : ℝ) * (v 1 : ℝ) := hC_eq
    rw [hC_eq']
    field_simp
    ring
  simp only
  rw [hS_rel, mul_assoc (v 1 : ℝ), hD_rel, horth]
  have hvle : (v 0 : ℝ) ≤ (v 1 : ℝ) := by exact_mod_cast hle
  have hK_nonneg : 0 ≤ ∑ w₁ : Fin (v 1), K w₁ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he_nonneg : 0 ≤ ∑ w₀ : Fin (v 0), ∑ w₁ : Fin (v 1), e w₀ w₁ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiff : ((v 0 : ℝ) + (v 1 : ℝ)) +
      (v 1 : ℝ) * (C * ((1 / (v 1 : ℝ)) * (∑ w₀, R w₀ ^ 2) +
        (1 / (v 0 : ℝ)) * (∑ w₁, K w₁ ^ 2) + ∑ w₀, ∑ w₁, e w₀ w₁ ^ 2)) -
      (((v 0 : ℝ) + (v 1 : ℝ)) + C * (∑ w₀, R w₀ ^ 2) + C * (∑ w₁, K w₁ ^ 2)) =
      C * (((v 1 : ℝ) - (v 0 : ℝ)) / (v 0 : ℝ) * (∑ w₁, K w₁ ^ 2) +
        (v 1 : ℝ) * (∑ w₀, ∑ w₁, e w₀ w₁ ^ 2)) := by
    field_simp
    ring
  have hnonneg : 0 ≤ C * (((v 1 : ℝ) - (v 0 : ℝ)) / (v 0 : ℝ) * (∑ w₁, K w₁ ^ 2) +
      (v 1 : ℝ) * (∑ w₀, ∑ w₁, e w₀ w₁ ^ 2)) := by
    refine mul_nonneg (le_of_lt hCpos) (add_nonneg ?_ ?_)
    · exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hv0pos)) hK_nonneg
    · exact mul_nonneg (le_of_lt hv1pos) he_nonneg
  linarith

end Papers.arxiv_2509_14237
