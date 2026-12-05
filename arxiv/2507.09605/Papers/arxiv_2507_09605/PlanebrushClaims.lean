module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Izabella Łaba, Mukul Rai Choudhuri, Joshua
   Zahl, "A bound for plany Kakeya sets in $\mathbb{F}_q^4$ using the planebrush method",
   arXiv:2507.09605 (source 2025-07-12-planebrush.tex, pub. 2025-07-13; no vN tag in
   SOURCE_LICENSE.txt), https://arxiv.org/abs/2507.09605, DOI:
   https://doi.org/10.1007/s40687-025-00594-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09605.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planebrush Multiplicity, Base Selection, Separation, and Foliation Claims

This module formalizes the core structural claims of Section 5 of Łaba–Rai Choudhuri–Zahl on
plany families of lines in $\mathbb{F}_q^n$: point multiplicities, rich points, Claim 1
(multiplicity retention), Claim 2 (existence of the planebrush base point $x_1$), the planebrush
line lower bound, Claim 3 (separating high-multiplicity planebrush points from complementary
lines), and the $3$-space foliation around a $2$-plane, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_09605.pointMult`, `Papers.arxiv_2507_09605.richPoints`,
  `Papers.arxiv_2507_09605.sum_pointMult_eq`: point multiplicity in a line family, total
  incidence sum, and the rich-point subset $X'$.
- `Papers.arxiv_2507_09605.claim_multiplicity`: Claim 1, showing at least $99\%$ of point–line
  incidences remain on $X'$.
- `Papers.arxiv_2507_09605.claim_planebrush_base`: Claim 2, finding a base point $x_1 \in X'$
  such that at least half the lines through $x_1$ have at least $q/2$ points in $X'$.
- `Papers.arxiv_2507_09605.planebrushLines`,
  `Papers.arxiv_2507_09605.planebrushLines_nonempty`,
  `Papers.arxiv_2507_09605.card_planebrushLines_ge`: the planebrush line family
  $\mathcal{L}_1$, its nonemptiness, and its cardinality lower bound.
- `Papers.arxiv_2507_09605.planebrushMultiPoints`,
  `Papers.arxiv_2507_09605.planebrushComplLines`,
  `Papers.arxiv_2507_09605.mem_planebrushLines_of_mem_planebrushMultiPoints`,
  `Papers.arxiv_2507_09605.disjoint_planebrushMultiPoints_compl`,
  `Papers.arxiv_2507_09605.card_planebrushMultiPoints_add_compl_le`: Claim 3, separating
  multiplicity-$\ge 2$ planebrush points $P_1'$ from complementary lines $\mathcal{L}_1^c$.
- `Papers.arxiv_2507_09605.exists_unique_three_flat_of_mem_planebrushLines_not_le`,
  `Papers.arxiv_2507_09605.disjoint_flatPoints_sdiff_of_isFlatOfDim_three`,
  `Papers.arxiv_2507_09605.pairwiseDisjoint_flatPoints_sdiff_of_isFlatOfDim_three`: the
  $3$-space foliation around a $2$-plane $P$.

## Source correspondence

- `2025-07-12-planebrush.tex`:
  - Section 5, setup and rich points (lines 303–311): `pointMult`, `sum_pointMult_eq`,
    `richPoints`.
  - Claim 1 (lines 316–341, `\eqref{1}`): `claim_multiplicity`.
  - Claim 2 (lines 350–370, `\eqref{atLeastHalfLines}`): `claim_planebrush_base`.
  - Planebrush lower bound (lines 384–402, `\eqref{pbcount}`): `planebrushLines`,
    `planebrushLines_nonempty`, `card_planebrushLines_ge`.
  - Claim 3 (lines 427–447, `\eqref{disjunipb}`): `planebrushMultiPoints`, `planebrushComplLines`,
    `mem_planebrushLines_of_mem_planebrushMultiPoints`, `disjoint_planebrushMultiPoints_compl`,
    `card_planebrushMultiPoints_add_compl_le`.
  - 3-space foliation around $\Pi_{x_1}$ (lines 474–487):
    `exists_unique_three_flat_of_mem_planebrushLines_not_le`,
    `disjoint_flatPoints_sdiff_of_isFlatOfDim_three`,
    `pairwiseDisjoint_flatPoints_sdiff_of_isFlatOfDim_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09605

open AffineSubspace

section MultiplicityAndRichPoints

variable {F : Type*} [Field F] {n : ℕ}

/-- The multiplicity $\mu(p)$ of a point $p \in F^n$ with respect to a finite line collection
$\mathcal{L}$ is the number of lines in $\mathcal{L}$ containing $p$. -/
noncomputable def pointMult (L : Finset (AffineSubspace F (Fin n → F))) (p : Fin n → F) : ℕ := by
  classical exact (L.filter (fun l ↦ p ∈ l)).card

/-- Unapplied definitional unfolding of `pointMult`. -/
lemma pointMult_def (L : Finset (AffineSubspace F (Fin n → F))) :
    pointMult L = fun p ↦ by classical exact (L.filter (fun l ↦ p ∈ l)).card := by
  ext p
  unfold pointMult
  rfl

/-- Characterization of `pointMult L p` as a filtered cardinality. -/
@[simp]
lemma pointMult_eq (L : Finset (AffineSubspace F (Fin n → F))) (p : Fin n → F)
    [DecidablePred fun l : AffineSubspace F (Fin n → F) ↦ p ∈ l] :
    pointMult L p = (L.filter (fun l ↦ p ∈ l)).card := by
  unfold pointMult
  congr 1
  apply Finset.filter_congr_decidable

/-- Double counting of point–line incidences: $\sum_{p \in X} \mu(p) = q |\mathcal{L}|$. -/
lemma sum_pointMult_eq [Fintype F] (L : Finset (AffineSubspace F (Fin n → F)))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1) :
    ∑ p ∈ lineUnion L, pointMult L p = Fintype.card F * L.card := by
  classical
  have hswap :
      ∑ p ∈ lineUnion L, pointMult L p =
        ∑ l ∈ L, ((lineUnion L).filter (fun p ↦ p ∈ l)).card := by
    calc ∑ p ∈ lineUnion L, pointMult L p
        = ∑ p ∈ lineUnion L, ∑ l ∈ L, (if p ∈ l then 1 else 0) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [pointMult_eq, Finset.card_filter]
      _ = ∑ l ∈ L, ∑ p ∈ lineUnion L, (if p ∈ l then 1 else 0) := Finset.sum_comm
      _ = ∑ l ∈ L, ((lineUnion L).filter (fun p ↦ p ∈ l)).card := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← Finset.card_filter]
  rw [hswap]
  have hterm : ∀ l ∈ L, ((lineUnion L).filter (fun p ↦ p ∈ l)).card = Fintype.card F := by
    intro l hl
    have heq : (lineUnion L).filter (fun p ↦ p ∈ l) = flatPoints l := by
      ext p
      simp only [Finset.mem_filter, mem_flatPoints, and_iff_right_iff_imp]
      intro hpl
      exact flatPoints_subset_lineUnion hl (mem_flatPoints.mpr hpl)
    rw [heq, card_flatPoints_of_isFlatOfDim (hlines l hl), pow_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The set $X'$ of rich points in $X = \bigcup_{l \in \mathcal{L}} l$ whose multiplicity is at
least $\frac{1}{100} \frac{q |\mathcal{L}|}{|X|}$. -/
noncomputable def richPoints [Fintype F] (L : Finset (AffineSubspace F (Fin n → F))) :
    Finset (Fin n → F) := by
  classical
  exact (lineUnion L).filter
    (fun p ↦ (Fintype.card F : ℝ) * (L.card : ℝ) / (100 * ((lineUnion L).card : ℝ)) ≤
      (pointMult L p : ℝ))

/-- Definitional unfolding of `richPoints`. -/
lemma richPoints_def [Fintype F] (L : Finset (AffineSubspace F (Fin n → F)))
    [DecidablePred fun p : Fin n → F ↦
      (Fintype.card F : ℝ) * (L.card : ℝ) / (100 * ((lineUnion L).card : ℝ)) ≤
        (pointMult L p : ℝ)] :
    richPoints L =
      (lineUnion L).filter
        (fun p ↦ (Fintype.card F : ℝ) * (L.card : ℝ) / (100 * ((lineUnion L).card : ℝ)) ≤
          (pointMult L p : ℝ)) := by
  unfold richPoints
  apply Finset.filter_congr_decidable

/-- Membership characterization of `richPoints`. -/
@[simp]
lemma mem_richPoints_iff [Fintype F] {L : Finset (AffineSubspace F (Fin n → F))}
    {p : Fin n → F} :
    p ∈ richPoints L ↔
      p ∈ lineUnion L ∧
        (Fintype.card F : ℝ) * (L.card : ℝ) / (100 * ((lineUnion L).card : ℝ)) ≤
          (pointMult L p : ℝ) := by
  classical
  rw [richPoints_def, Finset.mem_filter]

/-- Every rich point lies in `lineUnion L`. -/
lemma richPoints_subset_lineUnion [Fintype F] (L : Finset (AffineSubspace F (Fin n → F))) :
    richPoints L ⊆ lineUnion L :=
  fun _ hp ↦ (mem_richPoints_iff.mp hp).1

end MultiplicityAndRichPoints

section ClaimOneAndTwo

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- **Multiplicity retention**: at least $99\%$ of point–line pairs are retained when shrinking
from $\bigcup_{l \in \mathcal{L}} l$ to `richPoints L` (stated in cleared-denominator form so empty
$\mathcal{L}$ holds trivially). -/
lemma claim_multiplicity (L : Finset (AffineSubspace F (Fin n → F)))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1) :
    (99 / 100 : ℝ) * (Fintype.card F : ℝ) * (L.card : ℝ) ≤
      ∑ l ∈ L, (flatPointCount (richPoints L) l : ℝ) := by
  classical
  simp_rw [flatPointCount_eq_card_inter]
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp
  · obtain ⟨l₀, hl₀⟩ := hL
    obtain ⟨p₀, hp₀⟩ := (hlines l₀ hl₀).nonempty
    have hX_ne : (lineUnion L).Nonempty := ⟨p₀, mem_lineUnion.mpr ⟨l₀, hl₀, hp₀⟩⟩
    have hX_pos : (0 : ℝ) < ((lineUnion L).card : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
    set X := lineUnion L
    set X' := richPoints L
    set q : ℝ := (Fintype.card F : ℝ)
    have hswap :
        ∑ p ∈ X \ X', pointMult L p = ∑ l ∈ L, (flatPoints l ∩ (X \ X')).card := by
      calc ∑ p ∈ X \ X', pointMult L p
          = ∑ p ∈ X \ X', ∑ l ∈ L, (if p ∈ l then 1 else 0) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [pointMult_eq, Finset.card_filter]
        _ = ∑ l ∈ L, ∑ p ∈ X \ X', (if p ∈ l then 1 else 0) := Finset.sum_comm
        _ = ∑ l ∈ L, (flatPoints l ∩ (X \ X')).card := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              have heq : (X \ X').filter (fun p ↦ p ∈ l) = flatPoints l ∩ (X \ X') := by
                ext p
                simp only [Finset.mem_filter, Finset.mem_inter, mem_flatPoints]
                tauto
              rw [← Finset.card_filter, heq]
    have hlow_sum :
        (∑ p ∈ X \ X', (pointMult L p : ℝ)) ≤ q * (L.card : ℝ) / 100 := by
      set thresh : ℝ := q * (L.card : ℝ) / (100 * (X.card : ℝ))
      have hthresh_nn : 0 ≤ thresh := by positivity
      have hterm : ∀ p ∈ X \ X', (pointMult L p : ℝ) ≤ thresh := by
        intro p hp
        rw [Finset.mem_sdiff] at hp
        exact le_of_not_ge fun hle ↦ hp.2 (mem_richPoints_iff.mpr ⟨hp.1, hle⟩)
      have hcard_le : ((X \ X').card : ℝ) ≤ (X.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      calc ∑ p ∈ X \ X', (pointMult L p : ℝ)
          ≤ ∑ _p ∈ X \ X', thresh := Finset.sum_le_sum hterm
        _ = ((X \ X').card : ℝ) * thresh := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (X.card : ℝ) * thresh := mul_le_mul_of_nonneg_right hcard_le hthresh_nn
        _ = q * (L.card : ℝ) / 100 := by
              dsimp [thresh]
              field_simp [hX_pos.ne']
    have hsplit :
        ∀ l ∈ L, ((flatPoints l ∩ X').card : ℝ) + ((flatPoints l ∩ (X \ X')).card : ℝ) = q := by
      intro l hl
      have hdisj : Disjoint (flatPoints l ∩ X') (flatPoints l ∩ (X \ X')) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hp1 hp2
        exact hp2.2.2 hp1.2
      have hunion : (flatPoints l ∩ X') ∪ (flatPoints l ∩ (X \ X')) = flatPoints l := by
        ext p
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, mem_flatPoints]
        constructor
        · rintro (⟨hpl, _⟩ | ⟨hpl, _⟩) <;> exact hpl
        · intro hpl
          have hpX : p ∈ X := flatPoints_subset_lineUnion hl (mem_flatPoints.mpr hpl)
          by_cases hpX' : p ∈ X'
          · exact Or.inl ⟨hpl, hpX'⟩
          · exact Or.inr ⟨hpl, hpX, hpX'⟩
      have hnat : (flatPoints l ∩ X').card + (flatPoints l ∩ (X \ X')).card = Fintype.card F := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion,
          card_flatPoints_of_isFlatOfDim (hlines l hl), pow_one]
      have hcast :
          ((flatPoints l ∩ X').card : ℝ) + ((flatPoints l ∩ (X \ X')).card : ℝ) =
            (Fintype.card F : ℝ) := by
        exact_mod_cast hnat
      exact hcast
    have hsum_eq :
        (∑ l ∈ L, ((flatPoints l ∩ X').card : ℝ)) +
            (∑ l ∈ L, ((flatPoints l ∩ (X \ X')).card : ℝ)) =
          q * (L.card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ l ∈ L, (((flatPoints l ∩ X').card : ℝ) + ((flatPoints l ∩ (X \ X')).card : ℝ))
          = ∑ _l ∈ L, q := Finset.sum_congr rfl hsplit
        _ = (L.card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = q * (L.card : ℝ) := mul_comm _ _
    have hbad :
        (∑ l ∈ L, ((flatPoints l ∩ (X \ X')).card : ℝ)) ≤ q * (L.card : ℝ) / 100 := by
      have hcast :
          (∑ l ∈ L, ((flatPoints l ∩ (X \ X')).card : ℝ)) =
            ∑ p ∈ X \ X', (pointMult L p : ℝ) := by
        exact_mod_cast hswap.symm
      rw [hcast]
      exact hlow_sum
    have hgood :
        (99 / 100 : ℝ) * q * (L.card : ℝ) ≤ ∑ l ∈ L, ((flatPoints l ∩ X').card : ℝ) := by
      linarith
    convert hgood using 1

/-- **Planebrush base point selection**: if $\mathcal{L}$ is nonempty, there exists $x_1 \in X'$
such that at least half of the lines in $\mathcal{L}$ through $x_1$ contain at least $q/2$ points
of $X'$. -/
lemma claim_planebrush_base (L : Finset (AffineSubspace F (Fin n → F))) (hL : L.Nonempty)
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1) :
    ∃ x₁ ∈ richPoints L,
      (1 / 2 : ℝ) * (pointMult L x₁ : ℝ) ≤
        (({l ∈ (L : Set (AffineSubspace F (Fin n → F))) |
            x₁ ∈ l ∧
              (Fintype.card F : ℝ) / 2 ≤ (flatPointCount (richPoints L) l : ℝ)}).ncard : ℝ) := by
  classical
  by_contra hnone
  push Not at hnone
  set X' := richPoints L
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hL_pos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL.card_pos
  have hT_eq :
      ∑ l ∈ L, ((flatPoints l ∩ X').card : ℝ) ^ 2 =
        ∑ x ∈ X', ∑ l ∈ L.filter (fun l ↦ x ∈ l), ((flatPoints l ∩ X').card : ℝ) := by
    have h1 : ∀ l ∈ L,
        ((flatPoints l ∩ X').card : ℝ) ^ 2 =
          ∑ x ∈ X', (if x ∈ l then ((flatPoints l ∩ X').card : ℝ) else 0) := by
      intro l _
      have hf : X'.filter (fun x ↦ x ∈ l) = flatPoints l ∩ X' := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter, mem_flatPoints]
        exact and_comm
      rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, sq]
    calc ∑ l ∈ L, ((flatPoints l ∩ X').card : ℝ) ^ 2
        = ∑ l ∈ L, ∑ x ∈ X', (if x ∈ l then ((flatPoints l ∩ X').card : ℝ) else 0) :=
            Finset.sum_congr rfl h1
      _ = ∑ x ∈ X', ∑ l ∈ L, (if x ∈ l then ((flatPoints l ∩ X').card : ℝ) else 0) :=
            Finset.sum_comm
      _ = ∑ x ∈ X', ∑ l ∈ L.filter (fun l ↦ x ∈ l), ((flatPoints l ∩ X').card : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_filter]
  have hx_bound : ∀ x ∈ X',
      ∑ l ∈ L.filter (fun l ↦ x ∈ l), ((flatPoints l ∩ X').card : ℝ) ≤
        (3 / 4 : ℝ) * q * (pointMult L x : ℝ) := by
    intro x hx
    set Lx := L.filter (fun l ↦ x ∈ l)
    set Lgood := Lx.filter (fun l ↦ q / 2 ≤ ((flatPoints l ∩ X').card : ℝ))
    set Lbad := Lx.filter (fun l ↦ ¬ q / 2 ≤ ((flatPoints l ∩ X').card : ℝ))
    have hgood_ncard :
        ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) |
            x ∈ l ∧ q / 2 ≤ (flatPointCount X' l : ℝ)}).ncard = Lgood.card := by
      have heq :
          {l ∈ (L : Set (AffineSubspace F (Fin n → F))) |
              x ∈ l ∧ q / 2 ≤ (flatPointCount X' l : ℝ)} =
            ((Lgood : Finset (AffineSubspace F (Fin n → F))) :
              Set (AffineSubspace F (Fin n → F))) := by
        ext l
        simp [Lgood, Lx, flatPointCount_eq_card_inter, and_assoc]
      rw [heq, Set.ncard_coe_finset]
    have hlt : (Lgood.card : ℝ) < (1 / 2 : ℝ) * (pointMult L x : ℝ) := by
      have hnone_x := hnone x hx
      rw [← hgood_ncard]
      simpa [q, X'] using hnone_x
    have hcard_sum : (Lgood.card : ℝ) + (Lbad.card : ℝ) = (pointMult L x : ℝ) := by
      have hnat : Lgood.card + Lbad.card = pointMult L x := by
        rw [pointMult_eq]
        exact Finset.card_filter_add_card_filter_not _
      exact_mod_cast hnat
    have hsum_split :
        ∑ l ∈ Lx, ((flatPoints l ∩ X').card : ℝ) =
          (∑ l ∈ Lgood, ((flatPoints l ∩ X').card : ℝ)) +
            (∑ l ∈ Lbad, ((flatPoints l ∩ X').card : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not Lx
        (fun l ↦ q / 2 ≤ ((flatPoints l ∩ X').card : ℝ))
        (fun l ↦ ((flatPoints l ∩ X').card : ℝ))).symm
    have hgood_sum : ∑ l ∈ Lgood, ((flatPoints l ∩ X').card : ℝ) ≤ (Lgood.card : ℝ) * q := by
      calc ∑ l ∈ Lgood, ((flatPoints l ∩ X').card : ℝ)
          ≤ ∑ _l ∈ Lgood, q := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              have hlL : l ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
              have hle : (flatPoints l ∩ X').card ≤ Fintype.card F := by
                calc (flatPoints l ∩ X').card
                    ≤ (flatPoints l).card := Finset.card_le_card Finset.inter_subset_left
                  _ = Fintype.card F := by
                      rw [card_flatPoints_of_isFlatOfDim (hlines l hlL), pow_one]
              have hcast : ((flatPoints l ∩ X').card : ℝ) ≤ (Fintype.card F : ℝ) := by
                exact_mod_cast hle
              exact hcast
        _ = (Lgood.card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
    have hbad_sum : ∑ l ∈ Lbad, ((flatPoints l ∩ X').card : ℝ) ≤ (Lbad.card : ℝ) * (q / 2) := by
      calc ∑ l ∈ Lbad, ((flatPoints l ∩ X').card : ℝ)
          ≤ ∑ _l ∈ Lbad, (q / 2) := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hl).2)
        _ = (Lbad.card : ℝ) * (q / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcomb :
        (Lgood.card : ℝ) * q + (Lbad.card : ℝ) * (q / 2) =
          ((pointMult L x : ℝ) / 2 + (Lgood.card : ℝ) / 2) * q := by
      nlinarith
    have hfin : ((pointMult L x : ℝ) / 2 + (Lgood.card : ℝ) / 2) * q ≤
        (3 / 4 : ℝ) * q * (pointMult L x : ℝ) := by
      nlinarith
    linarith
  have hT_le :
      ∑ l ∈ L, ((flatPoints l ∩ X').card : ℝ) ^ 2 ≤ (3 / 4 : ℝ) * q ^ 2 * (L.card : ℝ) := by
    have hsum_mult : ∑ x ∈ X', (pointMult L x : ℝ) ≤ (Fintype.card F : ℝ) * (L.card : ℝ) := by
      have hsub : ∑ x ∈ X', pointMult L x ≤ ∑ x ∈ lineUnion L, pointMult L x :=
        Finset.sum_le_sum_of_subset (richPoints_subset_lineUnion L)
      rw [sum_pointMult_eq L hlines] at hsub
      exact_mod_cast hsub
    change ∑ x ∈ X', (pointMult L x : ℝ) ≤ q * (L.card : ℝ) at hsum_mult
    calc ∑ l ∈ L, ((flatPoints l ∩ X').card : ℝ) ^ 2
        = ∑ x ∈ X', ∑ l ∈ L.filter (fun l ↦ x ∈ l), ((flatPoints l ∩ X').card : ℝ) := hT_eq
      _ ≤ ∑ x ∈ X', (3 / 4 : ℝ) * q * (pointMult L x : ℝ) := Finset.sum_le_sum hx_bound
      _ = (3 / 4 : ℝ) * q * ∑ x ∈ X', (pointMult L x : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (3 / 4 : ℝ) * q * (q * (L.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_mult (by positivity)
      _ = (3 / 4 : ℝ) * q ^ 2 * (L.card : ℝ) := by ring
  have hcs :
      (∑ l ∈ L, ((flatPoints l ∩ X').card : ℝ)) ^ 2 ≤
        (L.card : ℝ) * ∑ l ∈ L, ((flatPoints l ∩ X').card : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq L (fun _ ↦ (1 : ℝ))
      (fun l ↦ ((flatPoints l ∩ X').card : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hcl1 : (99 / 100 : ℝ) * q * (L.card : ℝ) ≤ ∑ l ∈ L, ((flatPoints l ∩ X').card : ℝ) := by
    have h0 := claim_multiplicity L hlines
    simp_rw [flatPointCount_eq_card_inter] at h0
    exact h0
  have hsq_low :
      ((99 / 100 : ℝ) * q * (L.card : ℝ)) ^ 2 ≤
        (L.card : ℝ) * ((3 / 4 : ℝ) * q ^ 2 * (L.card : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) hcl1 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg _)))
  have hpos_sq : 0 < q ^ 2 * (L.card : ℝ) ^ 2 := by positivity
  nlinarith

end ClaimOneAndTwo

section PlanebrushLinesBound

variable {F : Type*} [Field F] {n : ℕ}

/-- The planebrush line family $\mathcal{L}_1$ relative to a $2$-plane $P$: lines
$l \in \mathcal{L}$ that either intersect $P$ or are parallel to $P$
(`l.direction ≤ P.direction`). -/
noncomputable def planebrushLines (L : Finset (AffineSubspace F (Fin n → F)))
    (P : AffineSubspace F (Fin n → F)) : Finset (AffineSubspace F (Fin n → F)) := by
  classical exact L.filter (fun l ↦ (∃ p, p ∈ l ∧ p ∈ P) ∨ l.direction ≤ P.direction)

/-- Definitional unfolding of `planebrushLines`. -/
lemma planebrushLines_def (L : Finset (AffineSubspace F (Fin n → F)))
    (P : AffineSubspace F (Fin n → F))
    [DecidablePred fun l : AffineSubspace F (Fin n → F) ↦
      (∃ p, p ∈ l ∧ p ∈ P) ∨ l.direction ≤ P.direction] :
    planebrushLines L P =
      L.filter (fun l ↦ (∃ p, p ∈ l ∧ p ∈ P) ∨ l.direction ≤ P.direction) := by
  unfold planebrushLines
  apply Finset.filter_congr_decidable

/-- Membership characterization of `planebrushLines`. -/
@[simp]
lemma mem_planebrushLines_iff {L : Finset (AffineSubspace F (Fin n → F))}
    {P l : AffineSubspace F (Fin n → F)} :
    l ∈ planebrushLines L P ↔ l ∈ L ∧ ((∃ p, p ∈ l ∧ p ∈ P) ∨ l.direction ≤ P.direction) := by
  classical
  rw [planebrushLines_def, Finset.mem_filter]

/-- `planebrushLines L P` is a subset of `L`. -/
lemma planebrushLines_subset (L : Finset (AffineSubspace F (Fin n → F)))
    (P : AffineSubspace F (Fin n → F)) :
    planebrushLines L P ⊆ L :=
  fun _ hl ↦ (mem_planebrushLines_iff.mp hl).1

/-- Whenever $x_1 \in \bigcup_{l \in \mathcal{L}} l$ and $P$ contains every line of $\mathcal{L}$
through $x_1$, the planebrush family `planebrushLines L P` is nonempty. -/
lemma planebrushLines_nonempty [Fintype F] {L : Finset (AffineSubspace F (Fin n → F))}
    {P : AffineSubspace F (Fin n → F)} {x₁ : Fin n → F}
    (hx₁ : x₁ ∈ lineUnion L) (hcov : ∀ l ∈ L, x₁ ∈ l → l ≤ P) :
    (planebrushLines L P).Nonempty := by
  obtain ⟨l, hlL, hxl⟩ := mem_lineUnion.mp hx₁
  exact ⟨l, mem_planebrushLines_iff.mpr ⟨hlL, Or.inl ⟨x₁, hxl, hcov l hlL hxl hxl⟩⟩⟩

/-- **Planebrush line-count lower bound**: under the $q > 600$, nonemptiness, rich-point, $2$-plane
covering, $2$-plane density ($\le 2q$), and base-point density assumptions, the planebrush family
$\mathcal{L}_1$ satisfies
$|\mathcal{L}_1| \ge 10^{-5} \frac{q^3 |\mathcal{L}|^2}{|X|^2} - 2q^2$, where $X = \bigcup_{l \in
\mathcal{L}} l$. -/
lemma card_planebrushLines_ge [Fintype F] (L : Finset (AffineSubspace F (Fin n → F)))
    (P : AffineSubspace F (Fin n → F)) (x₁ : Fin n → F)
    (hq : 600 < Fintype.card F) (hL : L.Nonempty)
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (hx₁ : x₁ ∈ richPoints L)
    (hcov : ∀ l ∈ L, x₁ ∈ l → l ≤ P)
    (hP_le : ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P}).ncard ≤
      2 * Fintype.card F)
    (hbase : (1 / 2 : ℝ) * (pointMult L x₁ : ℝ) ≤
      (({l ∈ (L : Set (AffineSubspace F (Fin n → F))) |
          x₁ ∈ l ∧
            (Fintype.card F : ℝ) / 2 ≤ (flatPointCount (richPoints L) l : ℝ)}).ncard : ℝ)) :
    (1 / 100000 : ℝ) * (Fintype.card F : ℝ) ^ 3 * (L.card : ℝ) ^ 2 /
        ((lineUnion L).card : ℝ) ^ 2 - 2 * (Fintype.card F : ℝ) ^ 2 ≤
      ((planebrushLines L P).card : ℝ) := by
  classical
  obtain ⟨l_ne, hl_ne⟩ := hL
  obtain ⟨p_ne, hp_ne⟩ := (hlines l_ne hl_ne).nonempty
  have hX_pos : (0 : ℝ) < ((lineUnion L).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨p_ne, mem_lineUnion.mpr ⟨l_ne, hl_ne, hp_ne⟩⟩)
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt : (600 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq
  change (600 : ℝ) < q at hq_gt
  have hq_pos : 0 < q := by linarith
  set X' := richPoints L
  set Lhalf := L.filter (fun l ↦ x₁ ∈ l ∧ q / 2 ≤ ((flatPoints l ∩ X').card : ℝ))
  have hx₁_rich : q * (L.card : ℝ) / (100 * ((lineUnion L).card : ℝ)) ≤ (pointMult L x₁ : ℝ) :=
    (mem_richPoints_iff.mp hx₁).2
  have hLhalf_low :
      (1 / 200 : ℝ) * (q * (L.card : ℝ) / ((lineUnion L).card : ℝ)) ≤ (Lhalf.card : ℝ) := by
    have hLhalf_ncard :
        ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) |
            x₁ ∈ l ∧ q / 2 ≤ (flatPointCount X' l : ℝ)}).ncard = Lhalf.card := by
      have heq :
          {l ∈ (L : Set (AffineSubspace F (Fin n → F))) |
              x₁ ∈ l ∧ q / 2 ≤ (flatPointCount X' l : ℝ)} =
            ((Lhalf : Finset (AffineSubspace F (Fin n → F))) :
              Set (AffineSubspace F (Fin n → F))) := by
        ext l
        simp [Lhalf, flatPointCount_eq_card_inter]
      rw [heq, Set.ncard_coe_finset]
    have h1 : (1 / 2 : ℝ) * (pointMult L x₁ : ℝ) ≤ (Lhalf.card : ℝ) := by
      rw [← hLhalf_ncard]
      simpa [q, X'] using hbase
    have hx₁_rich' : (1 / 100 : ℝ) * (q * (L.card : ℝ) / ((lineUnion L).card : ℝ)) ≤
        (pointMult L x₁ : ℝ) := by
      calc (1 / 100 : ℝ) * (q * (L.card : ℝ) / ((lineUnion L).card : ℝ))
          = q * (L.card : ℝ) / (100 * ((lineUnion L).card : ℝ)) := by ring
        _ ≤ (pointMult L x₁ : ℝ) := hx₁_rich
    linarith
  set B := Lhalf.biUnion (fun l ↦ (flatPoints l ∩ X').erase x₁)
  have hB_disj : (Lhalf : Set (AffineSubspace F (Fin n → F))).PairwiseDisjoint
      (fun l ↦ (flatPoints l ∩ X').erase x₁) := by
    intro l₁ hl₁ l₂ hl₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_erase, Finset.mem_inter, mem_flatPoints] at hp₁ hp₂
    simp only [Finset.mem_coe, Lhalf, Finset.mem_filter] at hl₁ hl₂
    exact hp₁.1 (eq_of_mem_of_ne_isFlatOfDim_one (hlines l₁ hl₁.1) (hlines l₂ hl₂.1) hne
      hp₁.2.1 hp₂.2.1 hl₁.2.1 hl₂.2.1)
  have hB_card :
      (Lhalf.card : ℝ) * (q / 5) ≤ (B.card : ℝ) := by
    have hnat : B.card = ∑ l ∈ Lhalf, ((flatPoints l ∩ X').erase x₁).card :=
      Finset.card_biUnion hB_disj
    have hcast : (B.card : ℝ) = ∑ l ∈ Lhalf, (((flatPoints l ∩ X').erase x₁).card : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    have hterm : ∀ l ∈ Lhalf, q / 5 ≤ (((flatPoints l ∩ X').erase x₁).card : ℝ) := by
      intro l hl
      have hl_mem := Finset.mem_filter.mp hl
      have hx₁_inter : x₁ ∈ flatPoints l ∩ X' :=
        Finset.mem_inter.mpr ⟨mem_flatPoints.mpr hl_mem.2.1, hx₁⟩
      have herase : ((flatPoints l ∩ X').erase x₁).card = (flatPoints l ∩ X').card - 1 :=
        Finset.card_erase_of_mem hx₁_inter
      have hpos_card : 1 ≤ (flatPoints l ∩ X').card := Finset.card_pos.mpr ⟨x₁, hx₁_inter⟩
      have hcast_er :
          (((flatPoints l ∩ X').erase x₁).card : ℝ) = ((flatPoints l ∩ X').card : ℝ) - 1 := by
        rw [herase, Nat.cast_sub hpos_card, Nat.cast_one]
      have hrich_l : q / 2 ≤ ((flatPoints l ∩ X').card : ℝ) := hl_mem.2.2
      linarith
    calc (Lhalf.card : ℝ) * (q / 5)
        = ∑ _l ∈ Lhalf, (q / 5) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ l ∈ Lhalf, (((flatPoints l ∩ X').erase x₁).card : ℝ) := Finset.sum_le_sum hterm
  have hB_low :
      (1 / 1000 : ℝ) * q ^ 2 * (L.card : ℝ) / ((lineUnion L).card : ℝ) ≤ (B.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hLhalf_low (by positivity : 0 ≤ q / 5)
    have hid :
        (1 / 200 : ℝ) * (q * (L.card : ℝ) / ((lineUnion L).card : ℝ)) * (q / 5) =
          (1 / 1000 : ℝ) * q ^ 2 * (L.card : ℝ) / ((lineUnion L).card : ℝ) := by ring
    linarith
  have hB_rich : ∀ p ∈ B, p ∈ X' := by
    intro p hp
    obtain ⟨l, _, hpl⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_inter.mp (Finset.mem_erase.mp hpl).2).2
  have hB_sub_P : B ⊆ flatPoints P := by
    intro p hp
    obtain ⟨l, hl, hpl⟩ := Finset.mem_biUnion.mp hp
    have hl_mem := Finset.mem_filter.mp hl
    have hpl' : p ∈ l := mem_flatPoints.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hpl).2).1
    exact mem_flatPoints.mpr (hcov l hl_mem.1 hl_mem.2.1 hpl')
  have hsum_low :
      (1 / 100000 : ℝ) * q ^ 3 * (L.card : ℝ) ^ 2 / ((lineUnion L).card : ℝ) ^ 2 ≤
        ∑ p ∈ B, (pointMult L p : ℝ) := by
    set thr : ℝ := q * (L.card : ℝ) / (100 * ((lineUnion L).card : ℝ))
    have hthr_nn : 0 ≤ thr := by positivity
    have hterm : ∀ p ∈ B, thr ≤ (pointMult L p : ℝ) :=
      fun p hp ↦ (mem_richPoints_iff.mp (hB_rich p hp)).2
    have hmul : (1 / 1000 : ℝ) * q ^ 2 * (L.card : ℝ) / ((lineUnion L).card : ℝ) * thr ≤
        (B.card : ℝ) * thr := mul_le_mul_of_nonneg_right hB_low hthr_nn
    have hid :
        (1 / 1000 : ℝ) * q ^ 2 * (L.card : ℝ) / ((lineUnion L).card : ℝ) * thr =
          (1 / 100000 : ℝ) * q ^ 3 * (L.card : ℝ) ^ 2 / ((lineUnion L).card : ℝ) ^ 2 := by
      dsimp [thr]
      ring
    calc (1 / 100000 : ℝ) * q ^ 3 * (L.card : ℝ) ^ 2 / ((lineUnion L).card : ℝ) ^ 2
        ≤ (B.card : ℝ) * thr := by linarith
      _ = ∑ _p ∈ B, thr := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ B, (pointMult L p : ℝ) := Finset.sum_le_sum hterm
  set L₀ := L.filter (· ≤ P)
  set L₁' := planebrushLines L P \ L₀
  have hB_filt_eq : ∀ p ∈ B,
      L.filter (fun l ↦ p ∈ l) =
        L₁'.filter (fun l ↦ p ∈ l) ∪ L₀.filter (fun l ↦ p ∈ l) := by
    intro p hp
    have hpP : p ∈ P := mem_flatPoints.mp (hB_sub_P hp)
    ext l
    simp only [Finset.mem_filter, Finset.mem_union, L₁', L₀, Finset.mem_sdiff,
      mem_planebrushLines_iff]
    constructor
    · rintro ⟨hlL, hpl⟩
      by_cases hlP : l ≤ P
      · exact Or.inr ⟨⟨hlL, hlP⟩, hpl⟩
      · exact Or.inl ⟨⟨⟨hlL, Or.inl ⟨p, hpl, hpP⟩⟩, fun h ↦ hlP h.2⟩, hpl⟩
    · rintro (⟨⟨⟨hlL, _⟩, _⟩, hpl⟩ | ⟨⟨hlL, _⟩, hpl⟩) <;> exact ⟨hlL, hpl⟩
  have hdisj_filt : ∀ p ∈ B,
      Disjoint (L₁'.filter (fun l ↦ p ∈ l)) (L₀.filter (fun l ↦ p ∈ l)) := by
    intro p _
    rw [Finset.disjoint_left]
    intro l hl1 hl0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hl1).1).2 (Finset.mem_filter.mp hl0).1
  have hsum_split :
      ∑ p ∈ B, pointMult L p =
        (∑ p ∈ B, (L₁'.filter (fun l ↦ p ∈ l)).card) +
          (∑ p ∈ B, (L₀.filter (fun l ↦ p ∈ l)).card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [pointMult_eq, hB_filt_eq p hp, Finset.card_union_of_disjoint (hdisj_filt p hp)]
  have hL₁'_bound : ∑ p ∈ B, (L₁'.filter (fun l ↦ p ∈ l)).card ≤ (planebrushLines L P).card := by
    have hswap1 :
        ∑ p ∈ B, (L₁'.filter (fun l ↦ p ∈ l)).card =
          ∑ l ∈ L₁', (B.filter (fun p ↦ p ∈ l)).card := by
      calc ∑ p ∈ B, (L₁'.filter (fun l ↦ p ∈ l)).card
          = ∑ p ∈ B, ∑ l ∈ L₁', (if p ∈ l then 1 else 0) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.card_filter]
        _ = ∑ l ∈ L₁', ∑ p ∈ B, (if p ∈ l then 1 else 0) := Finset.sum_comm
        _ = ∑ l ∈ L₁', (B.filter (fun p ↦ p ∈ l)).card := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [← Finset.card_filter]
    rw [hswap1]
    have hterm1 : ∀ l ∈ L₁', (B.filter (fun p ↦ p ∈ l)).card ≤ 1 := by
      intro l hl
      have hl_sdiff := Finset.mem_sdiff.mp hl
      have hlL : l ∈ L := planebrushLines_subset L P hl_sdiff.1
      have hnot : ¬ l ≤ P := fun hle ↦ hl_sdiff.2 (Finset.mem_filter.mpr ⟨hlL, hle⟩)
      have hsub : B.filter (fun p ↦ p ∈ l) ⊆ flatPoints l ∩ flatPoints P := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact Finset.mem_inter.mpr ⟨mem_flatPoints.mpr hp'.2, hB_sub_P hp'.1⟩
      exact (Finset.card_le_card hsub).trans
        (card_flatPoints_inter_le_one_of_not_le (hlines l hlL) hnot)
    calc ∑ l ∈ L₁', (B.filter (fun p ↦ p ∈ l)).card
        ≤ ∑ _l ∈ L₁', 1 := Finset.sum_le_sum hterm1
      _ = L₁'.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ (planebrushLines L P).card := Finset.card_le_card Finset.sdiff_subset
  have hL₀_bound : ∑ p ∈ B, (L₀.filter (fun l ↦ p ∈ l)).card ≤ 2 * Fintype.card F ^ 2 := by
    have hswap0 :
        ∑ p ∈ B, (L₀.filter (fun l ↦ p ∈ l)).card =
          ∑ l ∈ L₀, (B.filter (fun p ↦ p ∈ l)).card := by
      calc ∑ p ∈ B, (L₀.filter (fun l ↦ p ∈ l)).card
          = ∑ p ∈ B, ∑ l ∈ L₀, (if p ∈ l then 1 else 0) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.card_filter]
        _ = ∑ l ∈ L₀, ∑ p ∈ B, (if p ∈ l then 1 else 0) := Finset.sum_comm
        _ = ∑ l ∈ L₀, (B.filter (fun p ↦ p ∈ l)).card := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [← Finset.card_filter]
    rw [hswap0]
    have hterm0 : ∀ l ∈ L₀, (B.filter (fun p ↦ p ∈ l)).card ≤ Fintype.card F := by
      intro l hl
      have hlL : l ∈ L := (Finset.mem_filter.mp hl).1
      have hsub : B.filter (fun p ↦ p ∈ l) ⊆ flatPoints l :=
        fun p hp ↦ mem_flatPoints.mpr (Finset.mem_filter.mp hp).2
      calc (B.filter (fun p ↦ p ∈ l)).card
          ≤ (flatPoints l).card := Finset.card_le_card hsub
        _ = Fintype.card F := by rw [card_flatPoints_of_isFlatOfDim (hlines l hlL), pow_one]
    have hL₀_le : L₀.card ≤ 2 * Fintype.card F := by
      have heq : {l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P} =
          ((L₀ : Finset (AffineSubspace F (Fin n → F))) :
            Set (AffineSubspace F (Fin n → F))) := by
        ext l
        simp [L₀]
      have hP_le' := hP_le
      rw [heq, Set.ncard_coe_finset] at hP_le'
      exact hP_le'
    calc ∑ l ∈ L₀, (B.filter (fun p ↦ p ∈ l)).card
        ≤ ∑ _l ∈ L₀, Fintype.card F := Finset.sum_le_sum hterm0
      _ = L₀.card * Fintype.card F := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * Fintype.card F) * Fintype.card F := Nat.mul_le_mul_right _ hL₀_le
      _ = 2 * Fintype.card F ^ 2 := by ring
  have hsum_up_nat :
      ∑ p ∈ B, pointMult L p ≤ (planebrushLines L P).card + 2 * Fintype.card F ^ 2 :=
    hsum_split ▸ Nat.add_le_add hL₁'_bound hL₀_bound
  have hsum_up :
      (∑ p ∈ B, (pointMult L p : ℝ)) ≤
        ((planebrushLines L P).card : ℝ) + 2 * (Fintype.card F : ℝ) ^ 2 := by
    exact_mod_cast hsum_up_nat
  change (∑ p ∈ B, (pointMult L p : ℝ)) ≤ ((planebrushLines L P).card : ℝ) + 2 * q ^ 2 at hsum_up
  linarith

end PlanebrushLinesBound

section ClaimThreeSeparating

variable {F : Type*} [Field F] {n : ℕ}

/-- The set $P_1'$ of points lying on at least two lines of the planebrush `planebrushLines L P`. -/
noncomputable def planebrushMultiPoints [Fintype F]
    (L : Finset (AffineSubspace F (Fin n → F)))
    (P : AffineSubspace F (Fin n → F)) : Finset (Fin n → F) := by
  classical
  exact (lineUnion (planebrushLines L P)).filter
    (fun p ↦ 2 ≤ ((planebrushLines L P).filter (fun l ↦ p ∈ l)).card)

/-- Definitional unfolding of `planebrushMultiPoints`. -/
lemma planebrushMultiPoints_def [Fintype F]
    (L : Finset (AffineSubspace F (Fin n → F))) (P : AffineSubspace F (Fin n → F))
    [DecidablePred fun p : Fin n → F ↦
      2 ≤ (by classical exact ((planebrushLines L P).filter (fun l ↦ p ∈ l)).card)] :
    planebrushMultiPoints L P =
      (lineUnion (planebrushLines L P)).filter
        (fun p ↦ 2 ≤ (by classical exact ((planebrushLines L P).filter (fun l ↦ p ∈ l)).card)) := by
  unfold planebrushMultiPoints
  apply Finset.filter_congr_decidable

/-- Membership characterization of `planebrushMultiPoints`. -/
@[simp]
lemma mem_planebrushMultiPoints_iff [Fintype F]
    {L : Finset (AffineSubspace F (Fin n → F))}
    {P : AffineSubspace F (Fin n → F)} {p : Fin n → F} :
    p ∈ planebrushMultiPoints L P ↔
      p ∈ lineUnion (planebrushLines L P) ∧ 2 ≤ pointMult (planebrushLines L P) p := by
  classical
  unfold planebrushMultiPoints
  simp only [Finset.mem_filter, pointMult_eq]

/-- Every point of `planebrushMultiPoints L P` lies on `lineUnion (planebrushLines L P)`. -/
lemma planebrushMultiPoints_subset_lineUnion [Fintype F]
    (L : Finset (AffineSubspace F (Fin n → F))) (P : AffineSubspace F (Fin n → F)) :
    planebrushMultiPoints L P ⊆ lineUnion (planebrushLines L P) :=
  fun _ hp ↦ (mem_planebrushMultiPoints_iff.mp hp).1

private lemma mem_planebrush_of_plane_witness {P Q l₃ : AffineSubspace F (Fin n → F)}
    {p q₁ u : Fin n → F} (hQ : Q.IsFlatOfDim 2) (hpQ : p ∈ Q) (hpP : p ∉ P)
    (hq₁Q : q₁ ∈ Q) (hq₁P : q₁ ∈ P) (huQ : u ∈ Q.direction) (huP : u ∈ P.direction)
    (hu0 : u ≠ 0) (hl₃Q : l₃ ≤ Q) (hl₃ : l₃.IsFlatOfDim 1) (hpl₃ : p ∈ l₃) :
    (∃ q, q ∈ l₃ ∧ q ∈ P) ∨ l₃.direction ≤ P.direction := by
  let v : Fin n → F := p - q₁
  have hvQ : v ∈ Q.direction := vsub_mem_direction hpQ hq₁Q
  have hv_not_mem : v ∉ F ∙ u := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hp_in_P : p ∈ P := by
      have hsum : p = c • u +ᵥ q₁ := by
        rw [vadd_eq_add]
        calc p = (p - q₁) + q₁ := by abel
          _ = c • u + q₁ := by rw [hc]
      rw [hsum]
      exact vadd_mem_of_mem_direction (P.direction.smul_mem c huP) hq₁P
    exact hpP hp_in_P
  have hfin_sup : Module.finrank F ↥((F ∙ u) ⊔ (F ∙ v)) = 2 := by
    rw [Submodule.finrank_sup_span_singleton hv_not_mem, finrank_span_singleton hu0]
  have hsup_le : (F ∙ u) ⊔ (F ∙ v) ≤ Q.direction :=
    sup_le ((Submodule.span_singleton_le_iff_mem u Q.direction).mpr huQ)
      ((Submodule.span_singleton_le_iff_mem v Q.direction).mpr hvQ)
  have hQ_eq : (F ∙ u) ⊔ (F ∙ v) = Q.direction :=
    Submodule.eq_of_le_of_finrank_eq hsup_le (hfin_sup.trans hQ.finrank_direction.symm)
  have hl₃_nz : ∃ w ∈ l₃.direction, w ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hbot : l₃.direction = ⊥ := (Submodule.eq_bot_iff _).mpr hzero
    have hfr := hl₃.finrank_direction
    rw [hbot, finrank_bot] at hfr
    omega
  obtain ⟨w, hw_dir, hw0⟩ := hl₃_nz
  have hl₃_eq : F ∙ w = l₃.direction :=
    Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem w l₃.direction).mpr hw_dir)
      ((finrank_span_singleton hw0).trans hl₃.finrank_direction.symm)
  have hw_Q : w ∈ (F ∙ u) ⊔ (F ∙ v) := hQ_eq ▸ (direction_le hl₃Q hw_dir)
  rw [Submodule.mem_sup] at hw_Q
  obtain ⟨x, hx, y, hy, hxy⟩ := hw_Q
  rw [Submodule.mem_span_singleton] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  by_cases hb : b = 0
  · right
    rw [← hl₃_eq, Submodule.span_singleton_le_iff_mem]
    rw [← hxy, hb, zero_smul, add_zero]
    exact P.direction.smul_mem a huP
  · left
    refine ⟨(-b⁻¹) • w +ᵥ p,
      vadd_mem_of_mem_direction (l₃.direction.smul_mem (-b⁻¹) hw_dir) hpl₃, ?_⟩
    have hq_eq : (-b⁻¹) • w +ᵥ p = (-b⁻¹ * a) • u +ᵥ q₁ := by
      rw [vadd_eq_add, vadd_eq_add, ← hxy, smul_add, smul_smul, smul_smul,
        neg_mul b⁻¹ b, inv_mul_cancel₀ hb]
      dsimp only [v]
      simp only [neg_smul, one_smul, smul_sub]
      abel
    rw [hq_eq]
    exact vadd_mem_of_mem_direction (P.direction.smul_mem (-b⁻¹ * a) huP) hq₁P

private lemma mem_planebrush_of_two_planebrush_lines {L : Finset (AffineSubspace F (Fin n → F))}
    {P Q l₁ l₂ l₃ : AffineSubspace F (Fin n → F)} {p : Fin n → F}
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (hQ : Q.IsFlatOfDim 2) (hpP : p ∉ P)
    (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (hl₃ : l₃ ∈ L)
    (hne : l₁ ≠ l₂) (hpl₁ : p ∈ l₁) (hpl₂ : p ∈ l₂) (hpl₃ : p ∈ l₃)
    (hl₁Q : l₁ ≤ Q) (hl₂Q : l₂ ≤ Q) (hl₃Q : l₃ ≤ Q)
    (hc₁ : (∃ q, q ∈ l₁ ∧ q ∈ P) ∨ l₁.direction ≤ P.direction)
    (hc₂ : (∃ q, q ∈ l₂ ∧ q ∈ P) ∨ l₂.direction ≤ P.direction) :
    (∃ q, q ∈ l₃ ∧ q ∈ P) ∨ l₃.direction ≤ P.direction := by
  have hdim₁ := hlines l₁ hl₁
  have hdim₂ := hlines l₂ hl₂
  have hdim₃ := hlines l₃ hl₃
  have hpQ : p ∈ Q := hl₁Q hpl₁
  rcases hc₁ with ⟨q₁, hq₁l₁, hq₁P⟩ | hdir₁
  · have hq₁Q : q₁ ∈ Q := hl₁Q hq₁l₁
    rcases hc₂ with ⟨q₂, hq₂l₂, hq₂P⟩ | hdir₂
    · have hq₂Q : q₂ ∈ Q := hl₂Q hq₂l₂
      have hqne : q₁ ≠ q₂ := by
        intro heq
        subst heq
        have hpq : p ≠ q₁ := fun hpq ↦ hpP (hpq ▸ hq₁P)
        exact hpq (eq_of_mem_of_ne_isFlatOfDim_one hdim₁ hdim₂ hne hpl₁ hpl₂ hq₁l₁ hq₂l₂)
      exact mem_planebrush_of_plane_witness hQ hpQ hpP hq₁Q hq₁P
        (vsub_mem_direction hq₂Q hq₁Q) (vsub_mem_direction hq₂P hq₁P)
        (sub_ne_zero.mpr hqne.symm) hl₃Q hdim₃ hpl₃
    · have hl₂_nz : ∃ u ∈ l₂.direction, u ≠ 0 := by
        by_contra hzero
        push Not at hzero
        have hbot : l₂.direction = ⊥ := (Submodule.eq_bot_iff _).mpr hzero
        have hfr := hdim₂.finrank_direction
        rw [hbot, finrank_bot] at hfr
        omega
      obtain ⟨u, hu₂, hu0⟩ := hl₂_nz
      exact mem_planebrush_of_plane_witness hQ hpQ hpP hq₁Q hq₁P
        (direction_le hl₂Q hu₂) (hdir₂ hu₂) hu0 hl₃Q hdim₃ hpl₃
  · rcases hc₂ with ⟨q₂, hq₂l₂, hq₂P⟩ | hdir₂
    · have hq₂Q : q₂ ∈ Q := hl₂Q hq₂l₂
      have hl₁_nz : ∃ u ∈ l₁.direction, u ≠ 0 := by
        by_contra hzero
        push Not at hzero
        have hbot : l₁.direction = ⊥ := (Submodule.eq_bot_iff _).mpr hzero
        have hfr := hdim₁.finrank_direction
        rw [hbot, finrank_bot] at hfr
        omega
      obtain ⟨u, hu₁, hu0⟩ := hl₁_nz
      exact mem_planebrush_of_plane_witness hQ hpQ hpP hq₂Q hq₂P
        (direction_le hl₁Q hu₁) (hdir₁ hu₁) hu0 hl₃Q hdim₃ hpl₃
    · right
      have hdir_ne : l₁.direction ≠ l₂.direction := by
        intro heq
        apply hne
        calc l₁ = mk' p l₁.direction := eq_mk'_of_mem_isFlatOfDim hpl₁
          _ = mk' p l₂.direction := by rw [heq]
          _ = l₂ := (eq_mk'_of_mem_isFlatOfDim hpl₂).symm
      have hinf_bot : l₁.direction ⊓ l₂.direction = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v ⟨hv₁, hv₂⟩
        by_contra hv0
        have hsp₁ : F ∙ v = l₁.direction :=
          Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem v l₁.direction).mpr hv₁)
            ((finrank_span_singleton hv0).trans hdim₁.finrank_direction.symm)
        have hsp₂ : F ∙ v = l₂.direction :=
          Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem v l₂.direction).mpr hv₂)
            ((finrank_span_singleton hv0).trans hdim₂.finrank_direction.symm)
        exact hdir_ne (hsp₁.symm.trans hsp₂)
      have hfin_sup : Module.finrank F ↥(l₁.direction ⊔ l₂.direction) = 2 := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq l₁.direction l₂.direction
        rw [hinf_bot, finrank_bot, add_zero, hdim₁.finrank_direction,
          hdim₂.finrank_direction] at hsum
        exact hsum
      have hQ_eq : l₁.direction ⊔ l₂.direction = Q.direction :=
        Submodule.eq_of_le_of_finrank_eq
          (sup_le (direction_le hl₁Q) (direction_le hl₂Q))
          (hfin_sup.trans hQ.finrank_direction.symm)
      exact (direction_le hl₃Q).trans (hQ_eq ▸ sup_le hdir₁ hdir₂)

/-- **Planebrush separation (core geometric step)**: if $\mathcal{L}$ is plany, $p \in P_1'$ lies
on at least two lines of `planebrushLines L P`, and $l_3 \in \mathcal{L}$ passes through $p$,
then $l_3 \in \mathcal{L}_1$. -/
lemma mem_planebrushLines_of_mem_planebrushMultiPoints [Fintype F]
    {L : Finset (AffineSubspace F (Fin n → F))} {P l₃ : AffineSubspace F (Fin n → F)}
    {p : Fin n → F}
    (hplany : IsPlanyLines L) (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (hp : p ∈ planebrushMultiPoints L P)
    (hl₃ : l₃ ∈ L) (hpl₃ : p ∈ l₃) :
    l₃ ∈ planebrushLines L P := by
  classical
  by_cases hpP : p ∈ P
  · exact mem_planebrushLines_iff.mpr ⟨hl₃, Or.inl ⟨p, hpl₃, hpP⟩⟩
  · have hp_mult : 2 ≤ ((planebrushLines L P).filter (fun l ↦ p ∈ l)).card := by
      have hm := (mem_planebrushMultiPoints_iff.mp hp).2
      rwa [pointMult_eq] at hm
    obtain ⟨l₁, hl₁f, l₂, hl₂f, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two hp_mult)
    have hl₁p := (Finset.mem_filter.mp hl₁f).1
    have hpl₁ := (Finset.mem_filter.mp hl₁f).2
    have hl₂p := (Finset.mem_filter.mp hl₂f).1
    have hpl₂ := (Finset.mem_filter.mp hl₂f).2
    obtain ⟨hl₁, hc₁⟩ := mem_planebrushLines_iff.mp hl₁p
    obtain ⟨hl₂, hc₂⟩ := mem_planebrushLines_iff.mp hl₂p
    obtain ⟨Q, hQ, hcov⟩ := (isPlanyLines_iff.mp hplany) p ⟨l₃, hl₃, hpl₃⟩
    exact mem_planebrushLines_iff.mpr
      ⟨hl₃, mem_planebrush_of_two_planebrush_lines hlines hQ hpP hl₁ hl₂ hl₃ hne hpl₁ hpl₂ hpl₃
        (hcov l₁ hl₁ hpl₁) (hcov l₂ hl₂ hpl₂) (hcov l₃ hl₃ hpl₃) hc₁ hc₂⟩

/-- The complementary line family $\mathcal{L}_1^c = \mathcal{L} \setminus \mathcal{L}_1$ relative
to a $2$-plane $P$. -/
noncomputable def planebrushComplLines (L : Finset (AffineSubspace F (Fin n → F)))
    (P : AffineSubspace F (Fin n → F)) : Finset (AffineSubspace F (Fin n → F)) := by
  classical exact L \ planebrushLines L P

/-- Definitional unfolding of `planebrushComplLines`. -/
lemma planebrushComplLines_def (L : Finset (AffineSubspace F (Fin n → F)))
    (P : AffineSubspace F (Fin n → F)) [DecidableEq (AffineSubspace F (Fin n → F))] :
    planebrushComplLines L P = L \ planebrushLines L P := by
  unfold planebrushComplLines
  ext l
  simp

/-- Membership characterization of `planebrushComplLines`. -/
@[simp]
lemma mem_planebrushComplLines_iff {L : Finset (AffineSubspace F (Fin n → F))}
    {P l : AffineSubspace F (Fin n → F)} :
    l ∈ planebrushComplLines L P ↔ l ∈ L ∧ l ∉ planebrushLines L P := by
  classical
  rw [planebrushComplLines_def, Finset.mem_sdiff]

/-- `planebrushComplLines L P` is a subset of `L`. -/
lemma planebrushComplLines_subset (L : Finset (AffineSubspace F (Fin n → F)))
    (P : AffineSubspace F (Fin n → F)) :
    planebrushComplLines L P ⊆ L :=
  fun _ hl ↦ (mem_planebrushComplLines_iff.mp hl).1

/-- Cardinality decomposition `|(planebrushLines L P)| + |(planebrushComplLines L P)| = L.card`. -/
lemma card_planebrushLines_add_compl (L : Finset (AffineSubspace F (Fin n → F)))
    (P : AffineSubspace F (Fin n → F)) :
    (planebrushLines L P).card + (planebrushComplLines L P).card = L.card := by
  classical
  rw [planebrushComplLines_def, add_comm]
  exact Finset.card_sdiff_add_card_eq_card (planebrushLines_subset L P)

/-- **Planebrush separation**: if $\mathcal{L}$ is plany, the multiplicity-$\ge 2$ planebrush point
set $P_1'$ is disjoint from $\bigcup_{l \in \mathcal{L} \setminus \mathcal{L}_1} l$. -/
lemma disjoint_planebrushMultiPoints_compl [Fintype F]
    (L : Finset (AffineSubspace F (Fin n → F))) (P : AffineSubspace F (Fin n → F))
    (hplany : IsPlanyLines L) (hlines : ∀ l ∈ L, l.IsFlatOfDim 1) :
    Disjoint (planebrushMultiPoints L P) (lineUnion (planebrushComplLines L P)) := by
  rw [Finset.disjoint_left]
  intro p hpP1 hpc
  obtain ⟨l₃, hl₃_c, hpl₃⟩ := mem_lineUnion.mp hpc
  obtain ⟨hl₃L, hl₃_not⟩ := mem_planebrushComplLines_iff.mp hl₃_c
  exact hl₃_not (mem_planebrushLines_of_mem_planebrushMultiPoints hplany hlines hpP1 hl₃L hpl₃)

/-- **Planebrush–complement cardinality separation**: if $\mathcal{L}$ is plany and
$X = \bigcup_{l \in \mathcal{L}} l$, then
$|P_1'| + \left|\bigcup_{l \in \mathcal{L}_1^c} l\right| \le |X|$. -/
lemma card_planebrushMultiPoints_add_compl_le [Fintype F]
    (L : Finset (AffineSubspace F (Fin n → F))) (P : AffineSubspace F (Fin n → F))
    (hplany : IsPlanyLines L) (hlines : ∀ l ∈ L, l.IsFlatOfDim 1) :
    (planebrushMultiPoints L P).card + (lineUnion (planebrushComplLines L P)).card ≤
      (lineUnion L).card := by
  classical
  have hdisj := disjoint_planebrushMultiPoints_compl L P hplany hlines
  have hsub1 : planebrushMultiPoints L P ⊆ lineUnion L :=
    (planebrushMultiPoints_subset_lineUnion L P).trans
      (lineUnion_mono (planebrushLines_subset L P))
  have hsub2 : lineUnion (planebrushComplLines L P) ⊆ lineUnion L :=
    lineUnion_mono (planebrushComplLines_subset L P)
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)

end ClaimThreeSeparating

section ThreeSpaceFoliation

variable {F : Type*} [Field F] {n : ℕ}

/-- Every planebrush line $l$ not contained in $P$ lies in a unique affine $3$-flat $V$
containing $P$. -/
lemma exists_unique_three_flat_of_mem_planebrushLines_not_le
    {P l : AffineSubspace F (Fin n → F)} (hP : P.IsFlatOfDim 2) (hl : l.IsFlatOfDim 1)
    (hpb : (∃ p, p ∈ l ∧ p ∈ P) ∨ l.direction ≤ P.direction) (hnot : ¬ l ≤ P) :
    ∃! V : AffineSubspace F (Fin n → F), V.IsFlatOfDim 3 ∧ P ≤ V ∧ l ≤ V := by
  have hz_ex : ∃ z : Fin n → F, z ∈ l ∧ z ∉ P := by
    by_contra h
    push Not at h
    exact hnot h
  obtain ⟨z, hzl, hzP⟩ := hz_ex
  let V : AffineSubspace F (Fin n → F) := affineSpan F (insert z (P : Set (Fin n → F)))
  have hV_dim : V.IsFlatOfDim 3 := isFlatOfDim_affineSpan_insert hP hzP
  have hPV : P ≤ V := fun x hx ↦ subset_affineSpan F _ (Set.mem_insert_of_mem z hx)
  have hzV : z ∈ V := subset_affineSpan F _ (Set.mem_insert z _)
  have hlV : l ≤ V := by
    rcases hpb with ⟨p, hpl, hpP⟩ | hdir
    · have hpz : p ≠ z := fun heq ↦ hzP (heq ▸ hpP)
      have hl_eq : line[F, p, z] = l := isFlatOfDim_one_eq_affineSpan_pair hl hpl hzl hpz
      rw [← hl_eq, affineSpan_le]
      exact Set.pair_subset (hPV hpP) hzV
    · intro x hxl
      have hxv : x -ᵥ z ∈ V.direction := (direction_le hPV) (hdir (vsub_mem_direction hxl hzl))
      simpa using vadd_mem_of_mem_direction hxv hzV
  refine ⟨V, ⟨hV_dim, hPV, hlV⟩, ?_⟩
  rintro V' ⟨hV'_dim, hPV', hlV'⟩
  exact eq_affineSpan_insert_of_isFlatOfDim hP hV'_dim hPV' (hlV' hzl) hzP

/-- Distinct $3$-flats containing a $2$-plane $P$ have disjoint complements of `flatPoints P` in
$F^n$. -/
lemma disjoint_flatPoints_sdiff_of_isFlatOfDim_three [Fintype F]
    [DecidableEq (Fin n → F)] {P V₁ V₂ : AffineSubspace F (Fin n → F)}
    (hP : P.IsFlatOfDim 2) (h₁ : V₁.IsFlatOfDim 3) (h₂ : V₂.IsFlatOfDim 3)
    (hPV₁ : P ≤ V₁) (hPV₂ : P ≤ V₂) (hne : V₁ ≠ V₂) :
    Disjoint (flatPoints V₁ \ flatPoints P) (flatPoints V₂ \ flatPoints P) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_sdiff, mem_flatPoints] at hx₁ hx₂
  have hdisj := disjoint_sdiff_of_isFlatOfDim_succ hP h₁ h₂ hPV₁ hPV₂ hne
  exact (Set.disjoint_left.mp hdisj) hx₁ hx₂

/-- Any collection of $3$-flats containing a common $2$-plane $P$ has pairwise disjoint
complements `flatPoints V \ flatPoints P`. -/
lemma pairwiseDisjoint_flatPoints_sdiff_of_isFlatOfDim_three [Fintype F]
    [DecidableEq (Fin n → F)] {P : AffineSubspace F (Fin n → F)} (hP : P.IsFlatOfDim 2)
    (𝒱 : Set (AffineSubspace F (Fin n → F)))
    (h𝒱 : ∀ V ∈ 𝒱, V.IsFlatOfDim 3 ∧ P ≤ V) :
    𝒱.PairwiseDisjoint (fun V ↦ flatPoints V \ flatPoints P) := by
  intro V₁ hV₁ V₂ hV₂ hne
  exact disjoint_flatPoints_sdiff_of_isFlatOfDim_three hP (h𝒱 V₁ hV₁).1 (h𝒱 V₂ hV₂).1
    (h𝒱 V₁ hV₁).2 (h𝒱 V₂ hV₂).2 hne

end ThreeSpaceFoliation

end Papers.arxiv_2507_09605
