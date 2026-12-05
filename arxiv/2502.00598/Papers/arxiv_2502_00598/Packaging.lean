module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao and Tianhao Wang, "Strong marker
   sets and applications", arXiv:2502.00598 (v1), https://arxiv.org/abs/2502.00598. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntRect

import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packaging, Spacing, One-Direction Markers, and Rectangle Subdivision

This module formalizes the Section 3 packaging, spacing, one-direction marker, and grid-division
lemmas on generalized integer rectangles $R \subseteq \mathbb{Z}^n$, together with an
axis-aligned $k$-ary rectangle subdivision helper used in the multi-direction strong marker
constructions.

## Main declarations

- `Arxiv250200598.lem_1direction`, `Arxiv250200598.lem_1direction_of_sideLen`: one-direction
  $d$-separated marker set $M \subseteq R$ hitting every line parallel to $\mathbf{e}_i$ through
  $R$ whenever coordinate $i$ has cardinality (or side length) at least $2 d^n - d$.
- `Arxiv250200598.lem_dim1packagingandspacing`: 1D packaging and spacing of $k$ subintervals of
  length at least $d$ inside $[A, B]$ at distance at least $d$ from one another and from $m$
  forbidden intervals of length at most $d$.
- `Arxiv250200598.lem_1directionmultiple`: lifting a finite collection $\mathcal{P}$ of
  $(n - 1)$-dimensional generalized subrectangles of $\sigma_i(R)$ to $d$-separated
  $n$-dimensional packages $\mathcal{Q}$ in $R$ avoiding $m$ forbidden coordinate-$i$ intervals.
- `Arxiv250200598.lem_division`: set-difference grid division of $R \setminus \bigcup \mathcal{S}$
  into at most $(2 |\mathcal{S}| + 1)^n$ pairwise disjoint generalized rectangles (bridging
  `Combinatorics.Grid.exists_partition_sdiff_genIntRect_finset`).
- `Arxiv250200598.exists_subdivide_genIntRect_le`: partitioning any generalized integer rectangle
  $R \subseteq \mathbb{Z}^n$ into at most $k^n$ pairwise disjoint generalized subrectangles whose
  side cardinalities in each coordinate $j$ lie in $[\lfloor |R_j| / k \rfloor, \lfloor |R_j| / k
  \rfloor + 1]$.
- `Arxiv250200598.exists_witness_lem_1direction`,
  `Arxiv250200598.exists_witness_lem_dim1packagingandspacing`,
  `Arxiv250200598.exists_witness_lem_1directionmultiple`: non-vacuity witnesses on nondegenerate
  2D integer rectangles and nontrivial intervals.

## Source correspondence

- `main.tex`:
  - `\label{lem:1direction}`: `Arxiv250200598.lem_1direction`,
    `Arxiv250200598.lem_1direction_of_sideLen`. Note that the proof in `main.tex` uses
    $[0, 2 d^n - d - 1]$ (which has cardinality `sideCard = 2 * d ^ n - d` and side length
    `sideLen = 2 * d ^ n - d - 1`), so `lem_1direction` captures the sharper cardinality threshold
    and `lem_1direction_of_sideLen` gives the literal side-length statement.
  - `\label{lem:dim1packagingandspacing}`: `Arxiv250200598.lem_dim1packagingandspacing`.
  - `\label{lem:1directionmultiple}`: `Arxiv250200598.lem_1directionmultiple`.
  - `\label{lem:division}`: `Arxiv250200598.lem_division`.

-/

@[expose] public section

namespace Papers.arxiv_2502_00598

open Combinatorics.Grid

section OneDirectionMarker

/-- If two coordinates $a_1, a_2$ lie in an interval of width $2 d^{m+1} - d - 1$ and two
residues $r_1, r_2$ are distinct, shifting by $2 r_k d^{m+1}$ separates the coordinates by at
least $d$. -/
private lemma mod_shift_sep {m d : ℕ} (hd : 1 ≤ d) {lo a₁ a₂ r₁ r₂ : ℤ}
    (ha₁ : lo ≤ a₁ ∧ a₁ ≤ lo + (2 * (d : ℤ) ^ (m + 1) - (d : ℤ)) - 1)
    (ha₂ : lo ≤ a₂ ∧ a₂ ≤ lo + (2 * (d : ℤ) ^ (m + 1) - (d : ℤ)) - 1)
    (hr : r₁ ≠ r₂) :
    d ≤ ((a₁ + 2 * r₁ * (d : ℤ) ^ (m + 1)) - (a₂ + 2 * r₂ * (d : ℤ) ^ (m + 1))).natAbs := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
  have hpow_pos : (0 : ℤ) < (d : ℤ) ^ (m + 1) := by positivity
  have hr_diff : (1 : ℤ) ≤ |r₁ - r₂| := by
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · rw [le_abs]; right; omega
    · rw [le_abs]; left; omega
  have hshift_diff :
      2 * (d : ℤ) ^ (m + 1) ≤ |2 * r₁ * (d : ℤ) ^ (m + 1) - 2 * r₂ * (d : ℤ) ^ (m + 1)| := by
    have hfac : 2 * r₁ * (d : ℤ) ^ (m + 1) - 2 * r₂ * (d : ℤ) ^ (m + 1) =
        (r₁ - r₂) * (2 * (d : ℤ) ^ (m + 1)) := by ring
    rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * (d : ℤ) ^ (m + 1))]
    nlinarith
  have ha_diff : |a₁ - a₂| ≤ 2 * (d : ℤ) ^ (m + 1) - (d : ℤ) - 1 := by
    rw [abs_le]; omega
  have hsplit : (a₁ + 2 * r₁ * (d : ℤ) ^ (m + 1)) - (a₂ + 2 * r₂ * (d : ℤ) ^ (m + 1)) =
      (a₁ - a₂) + (2 * r₁ * (d : ℤ) ^ (m + 1) - 2 * r₂ * (d : ℤ) ^ (m + 1)) := by ring
  have htri : (d : ℤ) ≤
      |(a₁ + 2 * r₁ * (d : ℤ) ^ (m + 1)) - (a₂ + 2 * r₂ * (d : ℤ) ^ (m + 1))| := by
    rw [hsplit]
    have h4 := abs_add_le
      ((a₁ - a₂) + (2 * r₁ * (d : ℤ) ^ (m + 1) - 2 * r₂ * (d : ℤ) ^ (m + 1))) (-(a₁ - a₂))
    simp only [add_neg_cancel_comm, abs_neg] at h4
    omega
  have hcast : (d : ℤ) ≤
      (((a₁ + 2 * r₁ * (d : ℤ) ^ (m + 1)) - (a₂ + 2 * r₂ * (d : ℤ) ^ (m + 1))).natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs] using htri
  exact_mod_cast hcast

/-- Auxiliary inductive form of `lem_1direction` in dimension $m + 1$. -/
private lemma lem_1direction_succ :
    ∀ {m d : ℕ}, 1 ≤ d → ∀ (i : Fin (m + 1)) (R : GenIntRect (m + 1)),
      2 * d ^ (m + 1) - d ≤ R.sideCard i →
      ∃ M : Finset (Fin (m + 1) → ℤ),
        (M : Set (Fin (m + 1) → ℤ)) ⊆ R.toSet ∧
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
        (∀ x ∈ R.toSet, ∃ a : ℤ, x + a • stdBasisVec (m + 1) i ∈ M)
  | 0, d, _hd, i, R, _hR => by
    refine ⟨{R.lower}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact R.lower_mem_toSet
    · intro x hx y hy hne
      simp only [Finset.mem_singleton] at hx hy
      exact (hne (hx.trans hy.symm)).elim
    · intro x _hx
      refine ⟨R.lower i - x i, ?_⟩
      simp only [Finset.mem_singleton]
      ext k
      have hki : k = i := Fin.ext (by omega)
      subst hki
      simp [stdBasisVec_self]
  | m + 1, d, hd, i, R, hR => by
    classical
    let j : Fin (m + 2) := if i = 0 then ⟨1, by omega⟩ else 0
    have hji : i ≠ j := by
      dsimp only [j]
      split_ifs with hi
      · subst hi; intro h; have hv := congr_arg Fin.val h; simp at hv
      · exact hi
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hji
    have hd_pow_pos : d ≤ d ^ (m + 1) := by
      calc d = d ^ 1 := (pow_one d).symm
        _ ≤ d ^ (m + 1) := Nat.pow_le_pow_right hd (by omega)
    let w : ℕ := 2 * d ^ (m + 1) - d
    have hw_pos : 1 ≤ w := by omega
    have hw_cast : (w : ℤ) = 2 * (d : ℤ) ^ (m + 1) - (d : ℤ) := by
      dsimp only [w]
      have hle : d ≤ 2 * d ^ (m + 1) := by omega
      push_cast [hle]
      rfl
    let R' : GenIntRect (m + 1) :=
      (R.dropCoord j).updateCoord i' (R.lower i) (R.lower i + (w : ℤ) - 1) (by omega)
    have hR'_side : 2 * d ^ (m + 1) - d ≤ R'.sideCard i' := by
      rw [GenIntRect.sideCard_def]
      simp only [R', GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
        Function.update_self]
      omega
    obtain ⟨M', hM'_sub, hM'_sep, hM'_cov⟩ := lem_1direction_succ hd i' R' hR'_side
    let shift : ℤ → ℤ := fun t ↦ 2 * ((t - R.lower j) % (d : ℤ)) * (d : ℤ) ^ (m + 1)
    let lift : (Fin (m + 1) → ℤ) → ℤ → (Fin (m + 2) → ℤ) :=
      fun y t ↦ insertCoord j (y + shift t • stdBasisVec (m + 1) i') t
    let Ij : Finset ℤ := Finset.Icc (R.lower j) (R.upper j)
    let M : Finset (Fin (m + 2) → ℤ) := (M' ×ˢ Ij).image fun p ↦ lift p.1 p.2
    have hside_cast : (R.sideCard i : ℤ) = R.upper i - R.lower i + 1 := R.natCast_sideCard i
    have hR_int : 2 * (d : ℤ) ^ (m + 2) - (d : ℤ) ≤ R.upper i - R.lower i + 1 := by
      have h2 : d ≤ 2 * d ^ (m + 2) := by
        have : d ^ 1 ≤ d ^ (m + 2) := Nat.pow_le_pow_right hd (by omega)
        rw [pow_one] at this; omega
      have h3 : ((2 * d ^ (m + 2) - d : ℕ) : ℤ) ≤ (R.sideCard i : ℤ) := by exact_mod_cast hR
      rw [hside_cast] at h3
      push_cast [h2] at h3
      exact h3
    have hshift_bounds : ∀ t : ℤ,
        0 ≤ shift t ∧ shift t ≤ 2 * ((d : ℤ) - 1) * (d : ℤ) ^ (m + 1) := by
      intro t
      have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
      have hmod_nonneg : 0 ≤ (t - R.lower j) % (d : ℤ) := Int.emod_nonneg _ (ne_of_gt hd_pos)
      have hmod_lt : (t - R.lower j) % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hd_pos
      have hpow_nonneg : (0 : ℤ) ≤ (d : ℤ) ^ (m + 1) := by positivity
      refine ⟨by dsimp only [shift]; positivity, ?_⟩
      dsimp only [shift]
      exact mul_le_mul_of_nonneg_right (by omega) hpow_nonneg
    refine ⟨M, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_coe, M, Finset.mem_image, Finset.mem_product, Ij,
        Finset.mem_Icc] at hx
      obtain ⟨⟨y, t⟩, ⟨hyM', htlo, hthi⟩, rfl⟩ := hx
      have hyR' : y ∈ R'.toSet := hM'_sub hyM'
      intro k
      refine Fin.succAboveCases j ?_ (fun k' ↦ ?_) k
      · simp only [lift, insertCoord_self]; exact ⟨htlo, hthi⟩
      · simp only [lift, insertCoord_succAbove, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hk' : k' = i'
        · subst hk'
          have hyi' := hyR' k'
          simp only [R', GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
            Function.update_self] at hyi'
          have hsb := hshift_bounds t
          rw [stdBasisVec_self, mul_one, hi']
          have hexp : (d : ℤ) ^ (m + 2) = (d : ℤ) * (d : ℤ) ^ (m + 1) := pow_succ' _ _
          exact ⟨by omega, by nlinarith⟩
        · have hyk' := hyR' k'
          simp only [R', GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
            Function.update_of_ne hk', GenIntRect.dropCoord_lower,
            GenIntRect.dropCoord_upper] at hyk'
          rw [stdBasisVec_ne hk', mul_zero, add_zero]
          exact hyk'
    · intro x₁ hx₁ x₂ hx₂ hne
      simp only [M, Finset.mem_image, Finset.mem_product, Ij, Finset.mem_Icc] at hx₁ hx₂
      obtain ⟨⟨y₁, t₁⟩, ⟨hy₁M', _⟩, rfl⟩ := hx₁
      obtain ⟨⟨y₂, t₂⟩, ⟨hy₂M', _⟩, rfl⟩ := hx₂
      by_cases ht : t₁ = t₂
      · subst ht
        have hyne : y₁ ≠ y₂ := fun h ↦ hne (by rw [h])
        have hdist : intLInfDist (lift y₁ t₁) (lift y₂ t₁) = intLInfDist y₁ y₂ := by
          dsimp only [lift]
          rw [intLInfDist_insertCoord, sub_self, Int.natAbs_zero, max_eq_left (Nat.zero_le _),
            intLInfDist_add_right]
        exact hdist ▸ hM'_sep y₁ hy₁M' y₂ hy₂M' hyne
      · by_cases hmod : (t₁ - R.lower j) % (d : ℤ) = (t₂ - R.lower j) % (d : ℤ)
        · have hdvd : (d : ℤ) ∣ t₁ - t₂ := by
            have h1 : (d : ℤ) ∣ (t₁ - R.lower j) - (t₂ - R.lower j) :=
              Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
            simpa only [sub_sub_sub_cancel_right] using h1
          have hle_j : d ≤ (t₁ - t₂).natAbs :=
            Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ht)) (Int.natCast_dvd.mp hdvd)
          have hcoord : (lift y₁ t₁ j - lift y₂ t₂ j).natAbs = (t₁ - t₂).natAbs := by
            simp only [lift, insertCoord_self]
          exact hle_j.trans (hcoord ▸ natAbs_le_intLInfNorm (lift y₁ t₁ - lift y₂ t₂) j)
        · have hy₁i' := (hM'_sub hy₁M') i'
          have hy₂i' := (hM'_sub hy₂M') i'
          simp only [R', GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
            Function.update_self, hw_cast] at hy₁i' hy₂i'
          have hnat := mod_shift_sep hd hy₁i' hy₂i' hmod
          have hcoord_i : lift y₁ t₁ i - lift y₂ t₂ i =
              (y₁ i' + 2 * ((t₁ - R.lower j) % (d : ℤ)) * (d : ℤ) ^ (m + 1)) -
                (y₂ i' + 2 * ((t₂ - R.lower j) % (d : ℤ)) * (d : ℤ) ^ (m + 1)) := by
            rw [← hi']
            simp only [lift, shift, insertCoord_succAbove, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              stdBasisVec_self, mul_one]
          exact hnat.trans (hcoord_i ▸ natAbs_le_intLInfNorm (lift y₁ t₁ - lift y₂ t₂) i)
    · intro x hx
      let t : ℤ := x j
      have ht_mem : t ∈ Ij := Finset.mem_Icc.mpr (hx j)
      let y₀ : Fin (m + 1) → ℤ := Function.update (dropCoord j x) i' (R.lower i)
      have hy₀_mem : y₀ ∈ R'.toSet := by
        intro k'
        by_cases hk' : k' = i'
        · subst hk'
          simp only [y₀, R', GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
            Function.update_self]
          omega
        · simp only [y₀, R', GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
            Function.update_of_ne hk', GenIntRect.dropCoord_lower, GenIntRect.dropCoord_upper,
            dropCoord_apply]
          exact hx (j.succAbove k')
      obtain ⟨a₀, ha₀⟩ := hM'_cov y₀ hy₀_mem
      let y₁ : Fin (m + 1) → ℤ := y₀ + a₀ • stdBasisVec (m + 1) i'
      have hlift_mem : lift y₁ t ∈ M :=
        Finset.mem_image.mpr ⟨(y₁, t), Finset.mem_product.mpr ⟨ha₀, ht_mem⟩, rfl⟩
      refine ⟨lift y₁ t i - x i, ?_⟩
      have heq : x + (lift y₁ t i - x i) • stdBasisVec (m + 2) i = lift y₁ t := by
        ext k
        refine Fin.succAboveCases j ?_ (fun k' ↦ ?_) k
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_ne hji.symm, mul_zero,
            add_zero, lift, insertCoord_self, t]
        · by_cases hk' : k' = i'
          · subst hk'
            rw [hi']
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one]
            omega
          · have hne_ki : j.succAbove k' ≠ i := by
              rw [← hi']
              exact fun h ↦ hk' (Fin.succAbove_right_injective h)
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_ne hne_ki, mul_zero,
              add_zero, lift, insertCoord_succAbove, y₁, stdBasisVec_ne hk', y₀,
              Function.update_of_ne hk', dropCoord_apply]
      rw [heq]
      exact hlift_mem

/-- One-direction strong marker lemma: for $d \ge 1$, a coordinate direction $i : \mathrm{Fin}\,n$,
and any generalized $n$-dimensional integer rectangle $R$ with coordinate-$i$ cardinality
`R.sideCard i ≥ 2 * d ^ n - d`, there exists a finite marker set $M \subseteq R$ whose points are
pairwise at $\ell_\infty$-distance at least $d$ and which intersects every $\mathbf{e}_i$-line
through $R$. -/
theorem lem_1direction {n d : ℕ} (hd : 1 ≤ d) (i : Fin n) (R : GenIntRect n)
    (hR : 2 * d ^ n - d ≤ R.sideCard i) :
    ∃ M : Finset (Fin n → ℤ),
      (M : Set (Fin n → ℤ)) ⊆ R.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
      (∀ x ∈ R.toSet, ∃ a : ℤ, x + a • stdBasisVec n i ∈ M) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m => exact lem_1direction_succ hd i R hR

/-- Side-length form of `lem_1direction`: if a generalized $n$-dimensional rectangle $R$ has side
length `R.sideLen i ≥ 2 * d ^ n - d` in direction $i$ (with $d \ge 1$), then there exists a finite
$d$-separated marker set $M \subseteq R$ hitting every $\mathbf{e}_i$-line through $R$. -/
theorem lem_1direction_of_sideLen {n d : ℕ} (hd : 1 ≤ d) (i : Fin n) (R : GenIntRect n)
    (hR : 2 * d ^ n - d ≤ R.sideLen i) :
    ∃ M : Finset (Fin n → ℤ),
      (M : Set (Fin n → ℤ)) ⊆ R.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d ≤ intLInfDist x y) ∧
      (∀ x ∈ R.toSet, ∃ a : ℤ, x + a • stdBasisVec n i ∈ M) :=
  lem_1direction hd i R (hR.trans (by rw [GenIntRect.sideCard_eq_sideLen_add_one]; omega))

end OneDirectionMarker

section PackagingAndSpacing

/-- One-dimensional packaging and spacing: given an integer interval $[A, B]$ of cardinality at
least $3 d (2 m + k + 1)$ (with $d \ge 1$) and $m$ intervals $J_0, \dots, J_{m-1}$ each of length
at most $d$, there exist $k$ pairwise disjoint subintervals $K_0, \dots, K_{k-1} \subseteq [A, B]$
each of length at least $d$, pairwise at distance at least $d$, and at distance at least $d$ from
every $J_j$. -/
theorem lem_dim1packagingandspacing {m d k : ℕ} (hd : 1 ≤ d) (A B : ℤ)
    (J : Fin m → ℤ × ℤ) (hJ : ∀ j : Fin m, (J j).2 - (J j).1 ≤ (d : ℤ))
    (hAB : (3 * d * (2 * m + k + 1) : ℤ) ≤ B - A + 1) :
    ∃ K : Fin k → { p : ℤ × ℤ // p.1 ≤ p.2 },
      (∀ r : Fin k, Set.Icc (K r).1.1 (K r).1.2 ⊆ Set.Icc A B) ∧
      (∀ r : Fin k, (d : ℤ) ≤ (K r).1.2 - (K r).1.1) ∧
      (Pairwise fun r₁ r₂ : Fin k ↦
        Disjoint (Set.Icc (K r₁).1.1 (K r₁).1.2) (Set.Icc (K r₂).1.1 (K r₂).1.2) ∧
        ∀ x ∈ Set.Icc (K r₁).1.1 (K r₁).1.2, ∀ y ∈ Set.Icc (K r₂).1.1 (K r₂).1.2,
          (d : ℤ) ≤ |x - y|) ∧
      (∀ (j : Fin m) (r : Fin k),
        ∀ x ∈ Set.Icc (J j).1 (J j).2, ∀ y ∈ Set.Icc (K r).1.1 (K r).1.2,
          (d : ℤ) ≤ |x - y|) := by
  classical
  let N : ℕ := 2 * m + k
  let blockLow : Fin N → ℤ := fun q ↦ A + 3 * (d : ℤ) * (q.val : ℤ)
  let blockHigh : Fin N → ℤ := fun q ↦ A + 3 * (d : ℤ) * (q.val : ℤ) + 3 * (d : ℤ) - 1
  have hblock_bounds : ∀ q : Fin N, A ≤ blockLow q ∧ blockHigh q ≤ B := by
    intro q
    have hq_le : (q.val : ℤ) + 1 ≤ (2 * m + k + 1 : ℤ) := by
      have hq : q.val < 2 * m + k := q.isLt; omega
    have hd_nonneg : (0 : ℤ) ≤ 3 * (d : ℤ) := by omega
    have hmul : 3 * (d : ℤ) * ((q.val : ℤ) + 1) ≤ (3 * d * (2 * m + k + 1) : ℤ) :=
      mul_le_mul_of_nonneg_left hq_le hd_nonneg
    dsimp only [blockLow, blockHigh]
    constructor
    · nlinarith
    · linarith
  have hblock_disj : ∀ q₁ q₂ : Fin N, q₁ ≠ q₂ →
      Disjoint (Set.Icc (blockLow q₁) (blockHigh q₁)) (Set.Icc (blockLow q₂) (blockHigh q₂)) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [Set.mem_Icc, blockLow, blockHigh] at hx₁ hx₂
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : (q₁.val : ℤ) + 1 ≤ (q₂.val : ℤ) := by omega
      nlinarith
    · have : (q₂.val : ℤ) + 1 ≤ (q₁.val : ℤ) := by omega
      nlinarith
  let hit : Fin m → Finset (Fin N) := fun j ↦
    Finset.univ.filter fun q : Fin N ↦
      ¬ Disjoint (Set.Icc (J j).1 (J j).2) (Set.Icc (blockLow q) (blockHigh q))
  have hhit_card : ∀ j : Fin m, (hit j).card ≤ 2 := by
    intro j
    by_cases hne : (hit j).Nonempty
    · let q₀ : Fin N := (hit j).min' hne
      have hq₀_mem : q₀ ∈ hit j := Finset.min'_mem (hit j) hne
      have hclose : ∀ q ∈ hit j, q.val ≤ q₀.val + 1 := by
        intro q hq
        have hnd₀ : ¬ Disjoint (Set.Icc (J j).1 (J j).2)
            (Set.Icc (blockLow q₀) (blockHigh q₀)) := (Finset.mem_filter.mp hq₀_mem).2
        have hnd : ¬ Disjoint (Set.Icc (J j).1 (J j).2)
            (Set.Icc (blockLow q) (blockHigh q)) := (Finset.mem_filter.mp hq).2
        rw [Set.not_disjoint_iff] at hnd₀ hnd
        obtain ⟨x, hxJ, hxB⟩ := hnd₀
        obtain ⟨y, hyJ, hyB⟩ := hnd
        simp only [Set.mem_Icc, blockLow, blockHigh] at hxJ hxB hyJ hyB
        have hlen := hJ j
        by_contra hfar
        have h2 : (q₀.val : ℤ) + 2 ≤ (q.val : ℤ) := by omega
        nlinarith
      have himg_sub : (hit j).image Fin.val ⊆ {q₀.val, q₀.val + 1} := by
        intro v hv
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
        have hge : q₀.val ≤ q.val := Finset.min'_le (hit j) q hq
        have hle : q.val ≤ q₀.val + 1 := hclose q hq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      calc
        (hit j).card = ((hit j).image Fin.val).card :=
          (Finset.card_image_of_injective (hit j) Fin.val_injective).symm
        _ ≤ ({q₀.val, q₀.val + 1} : Finset ℕ).card := Finset.card_le_card himg_sub
        _ ≤ 2 := Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  let bad : Finset (Fin N) := Finset.univ.biUnion hit
  have hbad_card : bad.card ≤ 2 * m := by
    calc
      bad.card ≤ ∑ j : Fin m, (hit j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin m, 2 := Finset.sum_le_sum fun j _ ↦ hhit_card j
      _ = 2 * m := by simp [mul_comm]
  let good : Finset (Fin N) := Finset.univ \ bad
  have hgood_card : k ≤ good.card := by
    have hsdiff : good.card = (Finset.univ : Finset (Fin N)).card - bad.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ bad)
    rw [hsdiff, Finset.card_fin]
    dsimp only [N]
    omega
  let e : Fin good.card ≃ good := good.equivFin.symm
  let pick : Fin k → Fin N := fun r ↦ (e ⟨r.val, lt_of_lt_of_le r.isLt hgood_card⟩).val
  have hpick_good : ∀ r : Fin k, pick r ∈ good :=
    fun r ↦ (e ⟨r.val, lt_of_lt_of_le r.isLt hgood_card⟩).property
  have hpick_inj : Function.Injective pick := by
    intro r₁ r₂ h
    have heq : e ⟨r₁.val, lt_of_lt_of_le r₁.isLt hgood_card⟩ =
        e ⟨r₂.val, lt_of_lt_of_le r₂.isLt hgood_card⟩ := Subtype.ext h
    have hfin := e.injective heq
    exact Fin.ext (congr_arg (Fin.val (n := good.card)) hfin)
  let K : Fin k → { p : ℤ × ℤ // p.1 ≤ p.2 } :=
    fun r ↦ ⟨(blockLow (pick r) + (d : ℤ), blockLow (pick r) + 2 * (d : ℤ)), by omega⟩
  have hmid_sub_block : ∀ r : Fin k,
      Set.Icc (K r).1.1 (K r).1.2 ⊆ Set.Icc (blockLow (pick r)) (blockHigh (pick r)) := by
    intro r x hx
    simp only [Set.mem_Icc, K, blockLow, blockHigh] at hx ⊢
    omega
  have hsep_outside : ∀ (q : Fin N) (x y : ℤ),
      x ∉ Set.Icc (blockLow q) (blockHigh q) →
      y ∈ Set.Icc (blockLow q + (d : ℤ)) (blockLow q + 2 * (d : ℤ)) →
      (d : ℤ) ≤ |x - y| := by
    intro q x y hx hy
    simp only [Set.mem_Icc, not_and_or, not_le, blockLow, blockHigh] at hx hy
    rcases hx with hlt | hgt
    · rw [le_abs]; right; omega
    · rw [le_abs]; left; omega
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro r x hx
    have hbx := hmid_sub_block r hx
    have hbb := hblock_bounds (pick r)
    simp only [Set.mem_Icc] at hbx ⊢
    omega
  · intro r; simp only [K]; omega
  · intro r₁ r₂ hne
    have hdist : ∀ x ∈ Set.Icc (K r₁).1.1 (K r₁).1.2, ∀ y ∈ Set.Icc (K r₂).1.1 (K r₂).1.2,
        (d : ℤ) ≤ |x - y| := by
      intro x hx y hy
      have hxB₁ := hmid_sub_block r₁ hx
      have hxnotB₂ : x ∉ Set.Icc (blockLow (pick r₂)) (blockHigh (pick r₂)) :=
        Set.disjoint_left.mp (hblock_disj (pick r₁) (pick r₂) (fun h ↦ hne (hpick_inj h))) hxB₁
      exact hsep_outside (pick r₂) x y hxnotB₂ hy
    refine ⟨?_, hdist⟩
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h0 := hdist x hx₁ x hx₂
    simp only [sub_self, abs_zero] at h0
    omega
  · intro j r x hx y hy
    have hnotbad : pick r ∉ bad := (Finset.mem_sdiff.mp (hpick_good r)).2
    have hnothit : pick r ∉ hit j := fun h ↦
      hnotbad (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)
    have hdisj : Disjoint (Set.Icc (J j).1 (J j).2)
        (Set.Icc (blockLow (pick r)) (blockHigh (pick r))) := by
      by_contra hnd
      exact hnothit (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
    exact hsep_outside (pick r) x y (Set.disjoint_left.mp hdisj hx) hy

/-- Multi-rectangle packaging and spacing in direction $i$: given a generalized
$(n + 1)$-dimensional rectangle $R$ with coordinate-$i$ cardinality at least
$3 d (2 m + |\mathcal{P}| + 1)$ (for $d \ge 1$), a finite collection $\mathcal{P}$ of generalized
$n$-dimensional subrectangles of $\sigma_i(R)$, and $m$ forbidden coordinate-$i$ intervals
$J_0, \dots, J_{m-1}$ of length at most $d$, there exist an interval assignment
$K : \mathcal{P} \to \{[a, b] \subseteq \pi_i(R)\}$ and a collection $\mathcal{Q}$ of
$|\mathcal{P}|$ generalized $(n + 1)$-dimensional subrectangles of $R$ projecting onto
$\mathcal{P}$ with coordinate-$i$ side length at least $d$, pairwise $\ell_\infty$-distance at
least $d$, and $\ell_\infty$-distance at least $d$ from every point and every rectangle whose
$i$-th coordinate lies in $\bigcup_j J_j$. -/
theorem lem_1directionmultiple {m n d : ℕ} (hd : 1 ≤ d) (i : Fin (n + 1))
    (R : GenIntRect (n + 1)) (P : Finset (GenIntRect n))
    (hP_sub : ∀ p ∈ P, p.toSet ⊆ (R.dropCoord i).toSet)
    (J : Fin m → ℤ × ℤ) (hJ : ∀ j : Fin m, (J j).2 - (J j).1 ≤ (d : ℤ))
    (hR : 3 * d * (2 * m + P.card + 1) ≤ R.sideCard i) :
    ∃ (K : P → { p : ℤ × ℤ // p.1 ≤ p.2 }) (Q : Finset (GenIntRect (n + 1))),
      (∀ p : P, Set.Icc (K p).1.1 (K p).1.2 ⊆ Set.Icc (R.lower i) (R.upper i)) ∧
      (∀ p : P, (d : ℤ) ≤ (K p).1.2 - (K p).1.1) ∧
      (∀ p₁ p₂ : P, p₁ ≠ p₂ →
        ∀ x ∈ Set.Icc (K p₁).1.1 (K p₁).1.2, ∀ y ∈ Set.Icc (K p₂).1.1 (K p₂).1.2,
          (d : ℤ) ≤ |x - y|) ∧
      (∀ (j : Fin m) (p : P),
        ∀ x ∈ Set.Icc (J j).1 (J j).2, ∀ y ∈ Set.Icc (K p).1.1 (K p).1.2,
          (d : ℤ) ≤ |x - y|) ∧
      Q.card = P.card ∧
      (∀ q ∈ Q, q.toSet ⊆ R.toSet) ∧
      Q.image (GenIntRect.dropCoord i) = P ∧
      (∀ q ∈ Q, d ≤ q.sideLen i) ∧
      (Q : Set (GenIntRect (n + 1))).PairwiseDisjoint GenIntRect.toSet ∧
      (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → (d : ℕ∞) ≤ setLInfDist q₁.toSet q₂.toSet) ∧
      (∀ q ∈ Q, (d : ℕ∞) ≤ setLInfDist q.toSet
        {x ∈ R.toSet | ∃ j : Fin m, x i ∈ Set.Icc (J j).1 (J j).2}) ∧
      (∀ q ∈ Q, ∀ S : GenIntRect (n + 1),
        (∀ t ∈ Set.Icc (S.lower i) (S.upper i), ∃ j : Fin m, t ∈ Set.Icc (J j).1 (J j).2) →
          (d : ℕ∞) ≤ setLInfDist q.toSet S.toSet) := by
  classical
  have hAB : (3 * d * (2 * m + P.card + 1) : ℤ) ≤ R.upper i - R.lower i + 1 := by
    have hcast : ((3 * d * (2 * m + P.card + 1) : ℕ) : ℤ) ≤ (R.sideCard i : ℤ) := by
      exact_mod_cast hR
    rw [R.natCast_sideCard i] at hcast
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hcast
  obtain ⟨K₀, hK₀_sub, hK₀_len, hK₀_pair, hK₀_J⟩ :=
    lem_dim1packagingandspacing hd (R.lower i) (R.upper i) J hJ hAB
  let e : P ≃ Fin P.card := P.equivFin
  let K : P → { p : ℤ × ℤ // p.1 ≤ p.2 } := fun p ↦ K₀ (e p)
  let liftRect : P → GenIntRect (n + 1) :=
    fun p ↦ GenIntRect.insertCoord i p.val (K p).1.1 (K p).1.2 (K p).2
  have hlift_inj : Function.Injective liftRect := by
    intro p₁ p₂ h
    have hdrop := congr_arg (GenIntRect.dropCoord i) h
    simp only [liftRect, GenIntRect.dropCoord_insertCoord] at hdrop
    exact Subtype.ext hdrop
  let Q : Finset (GenIntRect (n + 1)) := P.attach.image liftRect
  have hK_sub : ∀ p : P, Set.Icc (K p).1.1 (K p).1.2 ⊆ Set.Icc (R.lower i) (R.upper i) :=
    fun p ↦ hK₀_sub (e p)
  have hK_len : ∀ p : P, (d : ℤ) ≤ (K p).1.2 - (K p).1.1 :=
    fun p ↦ hK₀_len (e p)
  have hK_pair : ∀ p₁ p₂ : P, p₁ ≠ p₂ →
      ∀ x ∈ Set.Icc (K p₁).1.1 (K p₁).1.2, ∀ y ∈ Set.Icc (K p₂).1.1 (K p₂).1.2,
        (d : ℤ) ≤ |x - y| :=
    fun p₁ p₂ hne ↦ (hK₀_pair (fun h ↦ hne (e.injective h))).2
  have hK_J : ∀ (j : Fin m) (p : P),
      ∀ x ∈ Set.Icc (J j).1 (J j).2, ∀ y ∈ Set.Icc (K p).1.1 (K p).1.2,
        (d : ℤ) ≤ |x - y| :=
    fun j p ↦ hK₀_J j (e p)
  have hQ_sep : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → (d : ℕ∞) ≤ setLInfDist q₁.toSet q₂.toSet := by
    intro q₁ hq₁ q₂ hq₂ hne
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hq₂
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (by rw [h])
    rw [le_setLInfDist_iff]
    intro x hx y hy
    have hxi : x i ∈ Set.Icc (K p₁).1.1 (K p₁).1.2 :=
      (GenIntRect.mem_insertCoord_toSet_iff.mp hx).2
    have hyi : y i ∈ Set.Icc (K p₂).1.1 (K p₂).1.2 :=
      (GenIntRect.mem_insertCoord_toSet_iff.mp hy).2
    have habs : (d : ℤ) ≤ |x i - y i| := hK_pair p₁ p₂ hpne (x i) hxi (y i) hyi
    have hnat : d ≤ (x i - y i).natAbs := by
      have : (d : ℤ) ≤ ((x i - y i).natAbs : ℤ) := by
        simpa only [Int.natCast_natAbs] using habs
      exact_mod_cast this
    exact hnat.trans (natAbs_le_intLInfNorm (x - y) i)
  have hQ_avoid_any : ∀ q ∈ Q, ∀ x ∈ q.toSet, ∀ y : Fin (n + 1) → ℤ,
      (∃ j : Fin m, y i ∈ Set.Icc (J j).1 (J j).2) → d ≤ intLInfDist x y := by
    intro q hq x hx y ⟨j, hyj⟩
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    have hxi : x i ∈ Set.Icc (K p).1.1 (K p).1.2 :=
      (GenIntRect.mem_insertCoord_toSet_iff.mp hx).2
    have habs : (d : ℤ) ≤ |y i - x i| := hK_J j p (y i) hyj (x i) hxi
    rw [abs_sub_comm] at habs
    have hnat : d ≤ (x i - y i).natAbs := by
      have : (d : ℤ) ≤ ((x i - y i).natAbs : ℤ) := by
        simpa only [Int.natCast_natAbs] using habs
      exact_mod_cast this
    exact hnat.trans (natAbs_le_intLInfNorm (x - y) i)
  refine ⟨K, Q, hK_sub, hK_len, hK_pair, hK_J, ?_, ?_, ?_, ?_, ?_, hQ_sep, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_attach]
  · intro q hq x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hdrop, hxi⟩ := GenIntRect.mem_insertCoord_toSet_iff.mp hx
    have hdropR : dropCoord i x ∈ (R.dropCoord i).toSet := hP_sub p.val p.property hdrop
    have hxiR : x i ∈ Set.Icc (R.lower i) (R.upper i) := hK_sub p hxi
    intro k
    refine Fin.succAboveCases i hxiR (fun j ↦ hdropR j) k
  · ext r
    simp only [Q, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨?_, fun hrP ↦ ⟨liftRect ⟨r, hrP⟩, ⟨r, hrP, rfl⟩, by simp [liftRect]⟩⟩
    rintro ⟨q, ⟨p, hpP, rfl⟩, rfl⟩
    simpa only [liftRect, GenIntRect.dropCoord_insertCoord] using hpP
  · intro q hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    rw [GenIntRect.sideLen_insertCoord_self]
    have hlen := hK_len p
    omega
  · intro q₁ hq₁ q₂ hq₂ hne
    have h1 : (1 : ℕ∞) ≤ setLInfDist q₁.toSet q₂.toSet :=
      (show (1 : ℕ∞) ≤ (d : ℕ∞) by exact_mod_cast hd).trans (hQ_sep q₁ hq₁ q₂ hq₂ hne)
    exact disjoint_of_one_le_setLInfDist h1
  · intro q hq
    rw [le_setLInfDist_iff]
    intro x hx y hy
    exact hQ_avoid_any q hq x hx y hy.2
  · intro q hq S hS
    rw [le_setLInfDist_iff]
    intro x hx y hy
    exact hQ_avoid_any q hq x hx y (hS (y i) (hy i))

end PackagingAndSpacing

section DivisionAndSubdivision

/-- Set-difference rectangle division: removing the union of a finite collection $\mathcal{S}$ of
generalized $n$-dimensional rectangles from a generalized $n$-dimensional rectangle $R$ leaves a
union of at most $(2 |\mathcal{S}| + 1)^n$ pairwise disjoint generalized $n$-dimensional
rectangles. -/
theorem lem_division {n : ℕ} (R : GenIntRect n) (S : Finset (GenIntRect n)) :
    ∃ P : Finset (GenIntRect n),
      P.card ≤ (2 * S.card + 1) ^ n ∧
      (P : Set (GenIntRect n)).PairwiseDisjoint GenIntRect.toSet ∧
      (⋃ Q ∈ P, Q.toSet) = R.toSet \ ⋃ T ∈ S, T.toSet :=
  exists_partition_sdiff_genIntRect_finset R S

/-- One-dimensional $k$-ary interval subdivision: any nonempty integer interval $[A, B]$ of
cardinality $L = B - A + 1$ can be partitioned into at most $k$ (for $k \ge 1$) pairwise disjoint
nonempty subintervals, each of cardinality in $[\lfloor L / k \rfloor, \lfloor L / k \rfloor + 1]$.
-/
private lemma exists_subdivide_interval_le {k : ℕ} (hk : 1 ≤ k) (A B : ℤ) (hAB : A ≤ B) :
    ∃ P : Finset { p : ℤ × ℤ // p.1 ≤ p.2 },
      P.card ≤ k ∧
      (P : Set { p : ℤ × ℤ // p.1 ≤ p.2 }).PairwiseDisjoint (fun p ↦ Set.Icc p.1.1 p.1.2) ∧
      (⋃ p ∈ P, Set.Icc p.1.1 p.1.2) = Set.Icc A B ∧
      ∀ p ∈ P,
        (B - A + 1).toNat / k ≤ (p.1.2 - p.1.1 + 1).toNat ∧
        (p.1.2 - p.1.1 + 1).toNat ≤ (B - A + 1).toNat / k + 1 := by
  classical
  let L : ℕ := (B - A + 1).toNat
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_cast : (L : ℤ) = B - A + 1 := by dsimp only [L]; omega
  let q : ℕ := L / k
  let r : ℕ := L % k
  let m : ℕ := min k L
  have hm_pos : 1 ≤ m := le_min hk hL_pos
  have hm_le_k : m ≤ k := min_le_left k L
  have hdiv_mod : k * q + r = L := Nat.div_add_mod L k
  have hr_lt : r < k := Nat.mod_lt L (by omega)
  let f : ℕ → ℤ := fun s ↦ A + (s : ℤ) * (q : ℤ) + ((min s r : ℕ) : ℤ)
  have hf0 : f 0 = A := by simp [f]
  have hfm : f m = B + 1 := by
    dsimp only [f, m]
    by_cases hkl : k ≤ L
    · rw [min_eq_left hkl, min_eq_right (le_of_lt hr_lt)]
      have hdm : ((k * q + r : ℕ) : ℤ) = (L : ℤ) := by exact_mod_cast hdiv_mod
      push_cast at hdm
      linarith
    · have hlt : L < k := Nat.lt_of_not_ge hkl
      have hq0 : q = 0 := Nat.div_eq_of_lt hlt
      have hrL : r = L := Nat.mod_eq_of_lt hlt
      rw [min_eq_right (le_of_lt hlt), hq0, hrL, min_self]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      linarith
  have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hf_step : ∀ s : ℕ, s < m →
      1 ≤ f (s + 1) - f s ∧ (q : ℤ) ≤ f (s + 1) - f s ∧ f (s + 1) - f s ≤ (q : ℤ) + 1 := by
    intro s hs
    have hdiff : f (s + 1) - f s =
        (q : ℤ) + (((min (s + 1) r : ℕ) : ℤ) - ((min s r : ℕ) : ℤ)) := by
      dsimp only [f]; push_cast; ring
    rw [hdiff]
    by_cases hsr : s < r
    · have h1 : min (s + 1) r = s + 1 := min_eq_left (by omega)
      have h2 : min s r = s := min_eq_left (le_of_lt hsr)
      rw [h1, h2]
      push_cast
      omega
    · have hkl : k ≤ L := by
        by_contra hlt
        have hrL : r = L := Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlt)
        have hmL : m = L := min_eq_right (le_of_lt (Nat.lt_of_not_ge hlt))
        omega
      have hq_pos : 1 ≤ q := Nat.div_pos hkl (by omega)
      have h1 : min (s + 1) r = r := min_eq_right (by omega)
      have h2 : min s r = r := min_eq_right (Nat.le_of_not_lt hsr)
      rw [h1, h2]
      omega
  have hf_mono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → f s₁ ≤ f s₂ := by
    intro s₁ s₂ hle
    dsimp only [f]
    have h1 : (s₁ : ℤ) * (q : ℤ) ≤ (s₂ : ℤ) * (q : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hq_nn
    have h2 : ((min s₁ r : ℕ) : ℤ) ≤ ((min s₂ r : ℕ) : ℤ) := by
      have : min s₁ r ≤ min s₂ r := min_le_min_right r hle
      exact_mod_cast this
    linarith
  let seg : Fin m → { p : ℤ × ℤ // p.1 ≤ p.2 } :=
    fun s ↦ ⟨(f s.val, f (s.val + 1) - 1), by have := (hf_step s.val s.isLt).1; omega⟩
  let P : Finset { p : ℤ × ℤ // p.1 ≤ p.2 } := Finset.univ.image seg
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · calc
      P.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := Finset.card_fin m
      _ ≤ k := hm_le_k
  · intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, P, Finset.mem_image, Finset.mem_univ, true_and] at hp₁ hp₂
    obtain ⟨s₁, rfl⟩ := hp₁
    obtain ⟨s₂, rfl⟩ := hp₂
    have hsne : s₁ ≠ s₂ := fun h ↦ hne (by rw [h])
    change Disjoint (Set.Icc (seg s₁).1.1 (seg s₁).1.2) (Set.Icc (seg s₂).1.1 (seg s₂).1.2)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [Set.mem_Icc, seg] at hx₁ hx₂
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hsne) with hlt | hgt
    · have := hf_mono (show s₁.val + 1 ≤ s₂.val by omega); omega
    · have := hf_mono (show s₂.val + 1 ≤ s₁.val by omega); omega
  · ext x
    simp only [Set.mem_iUnion, exists_prop, P, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨s, rfl⟩, hxlo, hxhi⟩
      have hlo : A ≤ f s.val := hf0 ▸ hf_mono (Nat.zero_le s.val)
      have hhi : f (s.val + 1) ≤ B + 1 := hfm ▸ hf_mono s.isLt
      simp only [seg] at hxlo hxhi
      omega
    · rintro ⟨hxA, hxB⟩
      have hex : ∃ t : ℕ, x < f (t + 1) := ⟨m - 1, by
        have hsub : m - 1 + 1 = m := by omega
        rw [hsub, hfm]; omega⟩
      let s : ℕ := Nat.find hex
      have hs_lt_f : x < f (s + 1) := Nat.find_spec hex
      have hs_lt_m : s < m := by
        have hle : s ≤ m - 1 := Nat.find_min' hex (by
          have hsub : m - 1 + 1 = m := by omega
          rw [hsub, hfm]; omega)
        omega
      have hfs_le : f s ≤ x := by
        cases hs0 : s with
        | zero => rw [hf0]; exact hxA
        | succ s' =>
          have hnot : ¬ x < f (s' + 1) := Nat.find_min hex (by omega)
          omega
      refine ⟨seg ⟨s, hs_lt_m⟩, ⟨⟨s, hs_lt_m⟩, rfl⟩, ?_⟩
      simp only [seg]
      omega
  · intro p hp
    simp only [P, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨s, rfl⟩ := hp
    have hstep := hf_step s.val s.isLt
    simp only [seg]
    change q ≤ (f (s.val + 1) - 1 - f s.val + 1).toNat ∧
      (f (s.val + 1) - 1 - f s.val + 1).toNat ≤ q + 1
    omega

/-- $n$-dimensional $k$-ary rectangle subdivision: for any $k \ge 1$ and any generalized
$n$-dimensional integer rectangle $R$, there exists a partition of $R$ into at most $k^n$ pairwise
disjoint generalized $n$-dimensional subrectangles whose coordinate-$j$ cardinality lies in
$[\lfloor |R_j| / k \rfloor, \lfloor |R_j| / k \rfloor + 1]$ for every $j : \mathrm{Fin}\,n$. -/
theorem exists_subdivide_genIntRect_le {n k : ℕ} (hk : 1 ≤ k) (R : GenIntRect n) :
    ∃ P : Finset (GenIntRect n),
      P.card ≤ k ^ n ∧
      (P : Set (GenIntRect n)).PairwiseDisjoint GenIntRect.toSet ∧
      (⋃ Q ∈ P, Q.toSet) = R.toSet ∧
      ∀ Q ∈ P, ∀ j : Fin n,
        R.sideCard j / k ≤ Q.sideCard j ∧ Q.sideCard j ≤ R.sideCard j / k + 1 := by
  classical
  have h1D : ∀ j : Fin n, ∃ Pj : Finset { p : ℤ × ℤ // p.1 ≤ p.2 },
      Pj.card ≤ k ∧
      (Pj : Set { p : ℤ × ℤ // p.1 ≤ p.2 }).PairwiseDisjoint (fun p ↦ Set.Icc p.1.1 p.1.2) ∧
      (⋃ p ∈ Pj, Set.Icc p.1.1 p.1.2) = Set.Icc (R.lower j) (R.upper j) ∧
      ∀ p ∈ Pj,
        R.sideCard j / k ≤ (p.1.2 - p.1.1 + 1).toNat ∧
        (p.1.2 - p.1.1 + 1).toNat ≤ R.sideCard j / k + 1 :=
    fun j ↦ exists_subdivide_interval_le hk (R.lower j) (R.upper j) (R.le j)
  let Pj : Fin n → Finset { p : ℤ × ℤ // p.1 ≤ p.2 } := fun j ↦ (h1D j).choose
  have hPj_card : ∀ j, (Pj j).card ≤ k := fun j ↦ (h1D j).choose_spec.1
  have hPj_disj : ∀ j, (Pj j : Set { p : ℤ × ℤ // p.1 ≤ p.2 }).PairwiseDisjoint
      (fun p ↦ Set.Icc p.1.1 p.1.2) := fun j ↦ (h1D j).choose_spec.2.1
  have hPj_union : ∀ j, (⋃ p ∈ Pj j, Set.Icc p.1.1 p.1.2) = Set.Icc (R.lower j) (R.upper j) :=
    fun j ↦ (h1D j).choose_spec.2.2.1
  have hPj_size : ∀ j, ∀ p ∈ Pj j,
      R.sideCard j / k ≤ (p.1.2 - p.1.1 + 1).toNat ∧
      (p.1.2 - p.1.1 + 1).toNat ≤ R.sideCard j / k + 1 :=
    fun j ↦ (h1D j).choose_spec.2.2.2
  let toRect : (Fin n → { p : ℤ × ℤ // p.1 ≤ p.2 }) → GenIntRect n :=
    fun f ↦ ⟨fun j ↦ (f j).1.1, fun j ↦ (f j).1.2, fun j ↦ (f j).2⟩
  let P : Finset (GenIntRect n) := (Fintype.piFinset Pj).image toRect
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · calc
      P.card ≤ (Fintype.piFinset Pj).card := Finset.card_image_le
      _ = ∏ j : Fin n, (Pj j).card := Fintype.card_piFinset Pj
      _ ≤ ∏ _j : Fin n, k := Finset.prod_le_prod fun j _ ↦ hPj_card j
      _ = k ^ n := by simp
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    simp only [Finset.mem_coe, P, Finset.mem_image, Fintype.mem_piFinset] at hQ₁ hQ₂
    obtain ⟨f₁, hf₁, rfl⟩ := hQ₁
    obtain ⟨f₂, hf₂, rfl⟩ := hQ₂
    have hex : ∃ j : Fin n, f₁ j ≠ f₂ j := by
      by_contra hall
      push Not at hall
      exact hne (congr_arg toRect (funext hall))
    obtain ⟨j, hj⟩ := hex
    change Disjoint (toRect f₁).toSet (toRect f₂).toSet
    rw [Set.disjoint_left]
    exact fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (hPj_disj j (hf₁ j) (hf₂ j) hj) (hx₁ j) (hx₂ j)
  · ext x
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨?_, fun hxR ↦ ?_⟩
    · rintro ⟨Q, hQP, hxQ⟩
      simp only [P, Finset.mem_image, Fintype.mem_piFinset] at hQP
      obtain ⟨f, hf, rfl⟩ := hQP
      intro j
      exact Set.mem_Icc.mp (hPj_union j ▸ Set.mem_biUnion (hf j) (hxQ j))
    · have hex : ∀ j : Fin n, ∃ p ∈ Pj j, x j ∈ Set.Icc p.1.1 p.1.2 := by
        intro j
        have hxj : x j ∈ Set.Icc (R.lower j) (R.upper j) := hxR j
        rw [← hPj_union j] at hxj
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hxj
        exact ⟨p, hp, hxp⟩
      let f : Fin n → { p : ℤ × ℤ // p.1 ≤ p.2 } := fun j ↦ (hex j).choose
      refine ⟨toRect f, ?_, fun j ↦ (hex j).choose_spec.2⟩
      exact Finset.mem_image.mpr
        ⟨f, Fintype.mem_piFinset.mpr fun j ↦ (hex j).choose_spec.1, rfl⟩
  · intro Q hQP j
    simp only [P, Finset.mem_image, Fintype.mem_piFinset] at hQP
    obtain ⟨f, hf, rfl⟩ := hQP
    simpa only [GenIntRect.sideCard_def, toRect] using hPj_size j (f j) (hf j)

end DivisionAndSubdivision

section Witnesses

/-- Helper pairing two integers into a vector in $\mathbb{Z}^2$. -/
private def vec2 (a b : ℤ) : Fin 2 → ℤ := fun i ↦ if i.val = 0 then a else b

/-- Non-vacuity witness for `lem_1direction`: on the nondegenerate $2$-dimensional rectangle
$R = [0, 5] \times [0, 2]$ with $d = 2$ and direction $0$ (where `R.sideCard 0 = 6 = 2 * 2^2 - 2`),
there is a $2$-separated marker set $M \subseteq R$ of cardinality at least $3$ hitting every
$\mathbf{e}_0$-line through $R$. -/
theorem exists_witness_lem_1direction :
    ∃ (R : GenIntRect 2) (M : Finset (Fin 2 → ℤ)),
      R.IsNondegen ∧ 3 ≤ M.card ∧
      (M : Set (Fin 2 → ℤ)) ⊆ R.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → 2 ≤ intLInfDist x y) ∧
      (∀ x ∈ R.toSet, ∃ a : ℤ, x + a • stdBasisVec 2 0 ∈ M) := by
  let R : GenIntRect 2 :=
    ⟨vec2 0 0, vec2 5 2, fun ⟨k, hk⟩ ↦ by dsimp only [vec2]; split_ifs <;> omega⟩
  have hnd : R.IsNondegen := fun ⟨k, hk⟩ ↦ by dsimp only [R, vec2]; split_ifs <;> omega
  have hR : 2 * 2 ^ 2 - 2 ≤ R.sideCard 0 := by
    rw [GenIntRect.sideCard_def]; dsimp only [R, vec2]; omega
  obtain ⟨M, hsub, hsep, hcov⟩ := lem_1direction (d := 2) (by omega) (0 : Fin 2) R hR
  have hmem : ∀ t : ℤ, 0 ≤ t → t ≤ 2 → vec2 0 t ∈ R.toSet := fun t ht0 ht2 ⟨k, hk⟩ ↦ by
    dsimp only [R, vec2]; split_ifs <;> omega
  obtain ⟨a₀, ha₀⟩ := hcov (vec2 0 0) (hmem 0 (by omega) (by omega))
  obtain ⟨a₁, ha₁⟩ := hcov (vec2 0 1) (hmem 1 (by omega) (by omega))
  obtain ⟨a₂, ha₂⟩ := hcov (vec2 0 2) (hmem 2 (by omega) (by omega))
  let x₀ := vec2 0 0 + a₀ • stdBasisVec 2 0
  let x₁ := vec2 0 1 + a₁ • stdBasisVec 2 0
  let x₂ := vec2 0 2 + a₂ • stdBasisVec 2 0
  have hx₀1 : x₀ 1 = 0 := by
    simp [x₀, vec2, stdBasisVec_ne (show (1 : Fin 2) ≠ 0 by decide)]
  have hx₁1 : x₁ 1 = 1 := by
    simp [x₁, vec2, stdBasisVec_ne (show (1 : Fin 2) ≠ 0 by decide)]
  have hx₂1 : x₂ 1 = 2 := by
    simp [x₂, vec2, stdBasisVec_ne (show (1 : Fin 2) ≠ 0 by decide)]
  have hsub3 : ({x₀, x₁, x₂} : Finset (Fin 2 → ℤ)) ⊆ M := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha₀
    · exact ha₁
    · exact ha₂
  have hcard3 : ({x₀, x₁, x₂} : Finset (Fin 2 → ℤ)).card = 3 := by
    have h01 : x₀ ≠ x₁ := fun h ↦ by have := congr_fun h 1; omega
    have h02 : x₀ ≠ x₂ := fun h ↦ by have := congr_fun h 1; omega
    have h12 : x₁ ≠ x₂ := fun h ↦ by have := congr_fun h 1; omega
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  exact ⟨R, M, hnd, hcard3 ▸ Finset.card_le_card hsub3, hsub, hsep, hcov⟩

/-- Non-vacuity witness for `lem_dim1packagingandspacing`: inside $[0, 29]$ with $d = 2$, $k = 2$,
and the forbidden interval $J_0 = [4, 6]$ of length $2$, there exist two distinct subintervals
$K_0, K_1 \subseteq [0, 29]$ of length at least $2$ separated by at least $2$ from each other and
from $[4, 6]$. -/
theorem exists_witness_lem_dim1packagingandspacing :
    ∃ K : Fin 2 → { p : ℤ × ℤ // p.1 ≤ p.2 },
      K 0 ≠ K 1 ∧
      (∀ r : Fin 2, Set.Icc (K r).1.1 (K r).1.2 ⊆ Set.Icc 0 29) ∧
      (∀ r : Fin 2, (2 : ℤ) ≤ (K r).1.2 - (K r).1.1) ∧
      (∀ x ∈ Set.Icc (K 0).1.1 (K 0).1.2, ∀ y ∈ Set.Icc (K 1).1.1 (K 1).1.2,
        (2 : ℤ) ≤ |x - y|) ∧
      (∀ r : Fin 2, ∀ x ∈ Set.Icc (4 : ℤ) 6, ∀ y ∈ Set.Icc (K r).1.1 (K r).1.2,
        (2 : ℤ) ≤ |x - y|) := by
  let J : Fin 1 → ℤ × ℤ := fun _ ↦ (4, 6)
  obtain ⟨K, hsub, hlen, hpair, hJsep⟩ :=
    lem_dim1packagingandspacing (m := 1) (d := 2) (k := 2) (by omega) 0 29 J
      (fun _ ↦ by dsimp only [J]; omega) (by omega)
  have hne : K 0 ≠ K 1 := by
    intro h
    have hdisj := (hpair (show (0 : Fin 2) ≠ 1 by decide)).1
    have hmem : (K 0).1.1 ∈ Set.Icc (K 0).1.1 (K 0).1.2 := ⟨le_rfl, (K 0).2⟩
    exact Set.disjoint_left.mp hdisj hmem (h ▸ hmem)
  exact ⟨K, hne, hsub, hlen, (hpair (show (0 : Fin 2) ≠ 1 by decide)).2, fun r ↦ hJsep 0 r⟩

/-- Non-vacuity witness for `lem_1directionmultiple`: inside the nondegenerate $2$-dimensional
rectangle $R = [0, 29] \times [0, 3]$ with $d = 2$, direction $0$, forbidden coordinate-$0$
interval $[4, 6]$, and $2$ disjoint projections $[0, 1], [2, 3] \subseteq \sigma_0(R)$, there exist
$2$ pairwise $2$-separated nondegenerate subrectangles of $R$ projecting onto $\{[0, 1], [2, 3]\}$
and separated by $\ell_\infty$-distance at least $2$ from the forbidden slab. -/
theorem exists_witness_lem_1directionmultiple :
    ∃ (R : GenIntRect 2) (P : Finset (GenIntRect 1)) (Q : Finset (GenIntRect 2)),
      R.IsNondegen ∧ P.card = 2 ∧ Q.card = 2 ∧
      (∀ q ∈ Q, q.IsNondegen ∧ q.toSet ⊆ R.toSet ∧ 2 ≤ q.sideLen 0) ∧
      Q.image (GenIntRect.dropCoord 0) = P ∧
      (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → (2 : ℕ∞) ≤ setLInfDist q₁.toSet q₂.toSet) ∧
      (∀ q ∈ Q, (2 : ℕ∞) ≤ setLInfDist q.toSet
        {x ∈ R.toSet | x 0 ∈ Set.Icc (4 : ℤ) 6}) := by
  let R : GenIntRect 2 :=
    ⟨vec2 0 0, vec2 29 3, fun ⟨k, hk⟩ ↦ by dsimp only [vec2]; split_ifs <;> omega⟩
  let p₀ : GenIntRect 1 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by omega⟩
  let p₁ : GenIntRect 1 := ⟨fun _ ↦ 2, fun _ ↦ 3, fun _ ↦ by omega⟩
  have hpne : p₀ ≠ p₁ := fun h ↦ by
    have := congr_fun (congr_arg GenIntRect.lower h) 0
    dsimp only [p₀, p₁] at this; omega
  let P : Finset (GenIntRect 1) := {p₀, p₁}
  have hPcard : P.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hpne]), Finset.card_singleton]
  have hPsub : ∀ p ∈ P, p.toSet ⊆ (R.dropCoord 0).toSet := by
    intro p hp x hx j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hx0 := hx 0
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
    · simp only [p₀, p₁, GenIntRect.dropCoord_lower, GenIntRect.dropCoord_upper, R, vec2,
        Fin.succAbove] at hx0 ⊢
      omega
  have hRside : 3 * 2 * (2 * 1 + P.card + 1) ≤ R.sideCard 0 := by
    rw [hPcard, GenIntRect.sideCard_def]; dsimp only [R, vec2]; omega
  let J : Fin 1 → ℤ × ℤ := fun _ ↦ (4, 6)
  obtain ⟨_, Q, _, _, _, _, hQcard, hQsub, hQimg, hQlen, _, hQsep, hQslab, _⟩ :=
    lem_1directionmultiple (m := 1) (n := 1) (d := 2) (by omega) (0 : Fin 2) R P hPsub J
      (fun _ ↦ by dsimp only [J]; omega) hRside
  have hRnd : R.IsNondegen := fun ⟨k, hk⟩ ↦ by dsimp only [R, vec2]; split_ifs <;> omega
  have hQnd : ∀ q ∈ Q, q.IsNondegen := by
    intro q hq ⟨k, hk⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hl := hQlen q hq
      rw [GenIntRect.sideLen_def] at hl
      change q.lower 0 < q.upper 0
      omega
    · have hk1 : (⟨k, hk⟩ : Fin 2) = (0 : Fin 2).succAbove 0 := by
        apply Fin.ext; simp [Fin.succAbove]; omega
      have hdrop : q.dropCoord 0 ∈ P := hQimg ▸ Finset.mem_image_of_mem _ hq
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hdrop
      rw [hk1]
      change (q.dropCoord 0).lower 0 < (q.dropCoord 0).upper 0
      rcases hdrop with h | h <;> rw [h] <;> dsimp only [p₀, p₁] <;> omega
  refine ⟨R, P, Q, hRnd, hPcard, hQcard.trans hPcard,
    fun q hq ↦ ⟨hQnd q hq, hQsub q hq, hQlen q hq⟩, hQimg, hQsep, fun q hq ↦ ?_⟩
  have heq : {x ∈ R.toSet | ∃ j : Fin 1, x 0 ∈ Set.Icc (J j).1 (J j).2} =
      {x ∈ R.toSet | x 0 ∈ Set.Icc (4 : ℤ) 6} := by
    ext x; simp [J]
  exact heq ▸ hQslab q hq

end Witnesses

end Papers.arxiv_2502_00598
