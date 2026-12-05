module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point
   sets depends polynomially on the dimension", arXiv:2509.15877 (v2),
   https://arxiv.org/abs/2509.15877, DOI: https://doi.org/10.1016/j.jco.2026.102032. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15877.DiscrepancyDiscretization
public import Papers.arxiv_2509_15877.KorobovLattice

import Mathlib.Data.Nat.Bitwise

/-!
# Local Discrepancy Variance and Centered Contributions for Korobov Unions (`arXiv:2509.15877v2`)

Multiset union definition, centered single-lattice discrepancy contributions $Y_r(J)$, exact
dual-hit second-moment formula, sharp $(s - 1) / 2^m$ variance bound, and Lemma 2.4
counterexample for Josef Dick and Friedrich Pillichshammer, *The star discrepancy of a union of
randomly digitally shifted Korobov polynomial lattice point sets depends polynomially on the
dimension* (`arXiv:2509.15877v2`, `Lat_Star_Dis_acc.tex`, Section 2.3).

## Main declarations

* `Papers.«arxiv-2509.15877».randomKorobovUnion`,
  `Papers.«arxiv-2509.15877».korobovPoint_mem_dyadicGridCube`,
  `Papers.«arxiv-2509.15877».korobovPointSet_mem_dyadicGridCube`,
  `Papers.«arxiv-2509.15877».randomKorobovUnion_mem_unitCube`,
  `Papers.«arxiv-2509.15877».randomKorobovUnion_mem_dyadicGridCube`,
  `Papers.«arxiv-2509.15877».coe_ofFn_randomKorobovUnion`,
  `Papers.«arxiv-2509.15877».card_coe_ofFn_randomKorobovUnion`: the $2^{2m}$-point multiset
  union $P = \bigcup_{r=1}^{2^m} (P_p(q_r) \oplus \bm{\sigma}_r)$ in $\mathbb{Q}_{2^m}^s$.
* `Papers.«arxiv-2509.15877».korobovDiscrepancyTerm`,
  `Papers.«arxiv-2509.15877».korobovDiscrepancyTerm_anchoredBox_eq_signedLocalDiscrepancy`,
  `Papers.«arxiv-2509.15877».starDiscrepancy_randomKorobovUnion_le`: centered discrepancy term
  $Y_r(J)$ and discretized star-discrepancy upper bound.
* `Papers.«arxiv-2509.15877».dyadicWalshMulti_digitalShiftVec_korobovPointSet`,
  `Papers.«arxiv-2509.15877».avg_sq_signedLocalDiscrepancy_korobov_eq`,
  `Papers.«arxiv-2509.15877».avg_sq_signedLocalDiscrepancy_korobov_le_sub_one`,
  `Papers.«arxiv-2509.15877».avg_sq_signedLocalDiscrepancy_korobov_le`,
  `Papers.«arxiv-2509.15877».avg_sq_signedLocalDiscrepancy_korobov_le_div`,
  `Papers.«arxiv-2509.15877».integral_sq_signedLocalDiscrepancy_korobov_le`,
  `Papers.«arxiv-2509.15877».integral_sq_signedLocalDiscrepancy_korobov_le_div`,
  `Papers.«arxiv-2509.15877».avg_sq_signedLocalDiscrepancy_korobov_lt`,
  `Papers.«arxiv-2509.15877».lem_EDelta_equality_counterexample`: XOR-difference Walsh linearity,
  exact dual-hit second-moment formula, sharp $(s - 1) / 2^m$ bound, repaired inequalities, and
  counterexample to equality in Lemma 2.4.
* `Papers.«arxiv-2509.15877».abs_korobovDiscrepancyTerm_anchoredBox_le_one`,
  `Papers.«arxiv-2509.15877».measurable_korobovDiscrepancyTerm_prod`,
  `Papers.«arxiv-2509.15877».integral_korobovDiscrepancyTerm_anchoredBox_eq_zero`,
  `Papers.«arxiv-2509.15877».sum_integral_sq_korobovDiscrepancyTerm_le`: range, measurability,
  zero-mean, and variance-sum bounds for $Y_r(J(\bm{b}))$.

## Source correspondence

* `Lat_Star_Dis_acc.tex` (`arXiv:2509.15877v2`), Section 2.3
  (`\label{sec:main}`, `\label{defP}`, `\label{defYr}`, `\label{bd:from2.3}`, `\label{lem_EDelta}`,
  `\label{cond_Yr}`, `\label{Yr_var_bound2}`, `\label{bound_ave_Yr}`).

## Formalization notes

* Statement discrepancy in Lemma 2.4 (`\label{lem_EDelta}`, `Lat_Star_Dis_acc.tex`, Section 2.3,
  `arXiv:2509.15877v2`): the statement writes `=` instead of `\le` for the expected squared local
  discrepancy bound $\frac{s}{2^m} \prod_{j=1}^s b_j (1 - \prod_{j=1}^s b_j)$, whereas the proof
  bounds it by $\le \frac{s - 1}{2^m} \prod_{j=1}^s b_j (1 - \prod_{j=1}^s b_j)$. We prove the
  sharp bound `avg_sq_signedLocalDiscrepancy_korobov_le_sub_one`, repaired inequalities, strict
  inequality `avg_sq_signedLocalDiscrepancy_korobov_lt` whenever $0 < \prod_{j=1}^s b_j < 1$, and
  concrete counterexample `lem_EDelta_equality_counterexample` at $m = 2, s = 2, p(x) = x^2 + x + 1,
  \bm{b} = (1/2, 1/2)$. Only `\le s / 2^m` is used downstream.
-/

public section

namespace Papers.arxiv_2509_15877

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped BigOperators ENNReal Polynomial Papers.arxiv_2509_15877

/-! ### 1. Multiset Union Point Set $P$ and Discrepancy Term $Y_r(J)$ -/

/-- Multiset union $P = \bigcup_{r=1}^{2^m} (P_p(q_r) \oplus \bm{\sigma}_r)$ of $2^m$ digitally
shifted Korobov polynomial lattice point sets, indexed as a $2^{2m}$-point configuration via
`shiftedPointSetUnion`. -/
noncomputable def randomKorobovUnion (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Fin (2 ^ m) → Polynomial (ZMod 2)) (σ : Fin (2 ^ m) → Fin s → ℝ) :
    Fin (2 ^ (2 * m)) → Fin s → ℝ :=
  shiftedPointSetUnion m (fun r ↦ korobovPointSet m p (q r)) σ

/-- Definitional formula for `randomKorobovUnion`. -/
theorem randomKorobovUnion_def (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Fin (2 ^ m) → Polynomial (ZMod 2)) (σ : Fin (2 ^ m) → Fin s → ℝ) :
    randomKorobovUnion m p q σ =
      shiftedPointSetUnion m (fun r ↦ korobovPointSet m p (q r)) σ := by rfl

@[simp, grind =]
theorem randomKorobovUnion_apply (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Fin (2 ^ m) → Polynomial (ZMod 2)) (σ : Fin (2 ^ m) → Fin s → ℝ)
    (idx : Fin (2 ^ (2 * m))) :
    randomKorobovUnion m p q σ idx =
      digitalShiftVec m
        (korobovPoint m p
          (q ⟨idx.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact idx.2)⟩)
          (idx.1 % 2 ^ m))
        (σ ⟨idx.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact idx.2)⟩) := by
  rw [randomKorobovUnion_def, shiftedPointSetUnion_apply, korobovPointSet_apply]

/-- Every Korobov polynomial lattice point $\bm{x}_n(q)$ lies in $\mathbb{Q}_{2^m}^s$. -/
theorem korobovPoint_mem_dyadicGridCube (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) (n : ℕ) :
    korobovPoint m p (s := s) q n ∈ dyadicGridCube m s := by
  refine mem_dyadicGridCube_iff_forall.mpr fun j ↦ ?_
  rw [korobovPoint_apply, laurentTruncate_def]
  exact mem_dyadicGrid_of_sum_digits_lt fun _ _ ↦ ZMod.val_lt _

/-- Every point of `korobovPointSet m p q` lies in $\mathbb{Q}_{2^m}^s$. -/
theorem korobovPointSet_mem_dyadicGridCube (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) (n : Fin (2 ^ m)) :
    korobovPointSet m p (s := s) q n ∈ dyadicGridCube m s := by
  rw [korobovPointSet_apply]; exact korobovPoint_mem_dyadicGridCube m p q n.1

/-- Every point of `randomKorobovUnion m p q σ` lies in the half-open unit cube $[0, 1)^s$. -/
theorem randomKorobovUnion_mem_unitCube (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Fin (2 ^ m) → Polynomial (ZMod 2)) (σ : Fin (2 ^ m) → Fin s → ℝ)
    (idx : Fin (2 ^ (2 * m))) :
    randomKorobovUnion m p q σ idx ∈ unitCube s := by
  rw [randomKorobovUnion_def]
  exact shiftedPointSetUnion_mem_unitCube (fun r n ↦ korobovPointSet_mem_unitCube m p (q r) n) σ idx

/-- Every point of `randomKorobovUnion m p q σ` lies in the dyadic grid $\mathbb{Q}_{2^m}^s$. -/
theorem randomKorobovUnion_mem_dyadicGridCube (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Fin (2 ^ m) → Polynomial (ZMod 2)) (σ : Fin (2 ^ m) → Fin s → ℝ)
    (idx : Fin (2 ^ (2 * m))) :
    randomKorobovUnion m p q σ idx ∈ dyadicGridCube m s := by
  rw [randomKorobovUnion_def]
  exact shiftedPointSetUnion_mem_dyadicGridCube
    (fun r n ↦ korobovPointSet_mem_dyadicGridCube m p (q r) n) σ idx

private lemma finPowTwoMul_lt {m : ℕ} (r n : Fin (2 ^ m)) : r.1 * 2 ^ m + n.1 < 2 ^ (2 * m) := by
  calc r.1 * 2 ^ m + n.1 < r.1 * 2 ^ m + 2 ^ m := Nat.add_lt_add_left n.2 _
    _ = (r.1 + 1) * 2 ^ m := by ring
    _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ r.2
    _ = 2 ^ (2 * m) := by rw [two_mul, pow_add]

private def finPowTwoMulEquivLocal (m : ℕ) : Fin (2 ^ m) × Fin (2 ^ m) ≃ Fin (2 ^ (2 * m)) where
  toFun p := ⟨p.1.1 * 2 ^ m + p.2.1, finPowTwoMul_lt p.1 p.2⟩
  invFun i :=
    (⟨i.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact i.2)⟩,
      ⟨i.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩)
  left_inv := fun ⟨r, n⟩ ↦ by
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only; rw [mul_comm r.1, Nat.mul_add_div hpos, Nat.div_eq_of_lt n.2, add_zero]
    · dsimp only; rw [mul_comm r.1, Nat.mul_add_mod, Nat.mod_eq_of_lt n.2]
  right_inv i := Fin.ext <| by dsimp only; rw [mul_comm _ (2 ^ m)]; exact Nat.div_add_mod i.1 _

/-- Multiset decomposition of `randomKorobovUnion`: the multiset of its $2^{2m}$ points equals the
sum (multiset union with multiplicities) of the $2^m$ digitally shifted Korobov point sets
$P_p(q_r) \oplus \bm{\sigma}_r$. -/
theorem coe_ofFn_randomKorobovUnion (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Fin (2 ^ m) → Polynomial (ZMod 2)) (σ : Fin (2 ^ m) → Fin s → ℝ) :
    ((List.ofFn (randomKorobovUnion m p q σ) : List (Fin s → ℝ)) : Multiset (Fin s → ℝ)) =
      ∑ r : Fin (2 ^ m),
        ((List.ofFn (digitalShiftPointSet m (korobovPointSet m p (q r)) (σ r)) :
          List (Fin s → ℝ)) : Multiset (Fin s → ℝ)) := by
  classical
  have hcount : ∀ {N : ℕ} (f : Fin N → Fin s → ℝ) (a : Fin s → ℝ),
      Multiset.count a (List.ofFn f : Multiset (Fin s → ℝ)) =
        (Finset.univ.filter fun i : Fin N ↦ f i = a).card := by
    intro N f a
    rw [Multiset.coe_count, List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map,
      List.length_map]
    have hnd : (List.finRange N).Nodup := List.nodup_finRange N
    let fs : Finset (Fin N) := ⟨(List.finRange N).filter ((fun x ↦ x == a) ∘ f), hnd.filter _⟩
    rw [← Multiset.coe_card, ← Finset.card_def fs]
    congr 1
  refine Multiset.ext.mpr fun a ↦ ?_
  rw [hcount, Multiset.count_sum']
  simp_rw [hcount, Finset.card_filter]
  rw [← (finPowTwoMulEquivLocal m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hinv := (finPowTwoMulEquivLocal m).left_inv (r, n)
  have hr_eq : (⟨(finPowTwoMulEquivLocal m (r, n)).1 / 2 ^ m,
      Nat.div_lt_of_lt_mul
        (by rw [← pow_add, ← two_mul]; exact (finPowTwoMulEquivLocal m (r, n)).2)⟩ :
      Fin (2 ^ m)) = r := congrArg Prod.fst hinv
  have hn_eq : (⟨(finPowTwoMulEquivLocal m (r, n)).1 % 2 ^ m,
      Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m)) = n := congrArg Prod.snd hinv
  rw [randomKorobovUnion_def, shiftedPointSetUnion_apply, digitalShiftPointSet_apply, hr_eq, hn_eq]

/-- The multiset of points of `randomKorobovUnion m p q σ` has cardinality $2^{2m}$. -/
theorem card_coe_ofFn_randomKorobovUnion (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Fin (2 ^ m) → Polynomial (ZMod 2)) (σ : Fin (2 ^ m) → Fin s → ℝ) :
    ((List.ofFn (randomKorobovUnion m p q σ) : List (Fin s → ℝ)) : Multiset (Fin s → ℝ)).card =
      2 ^ (2 * m) := by simp

/-- Centered single-lattice discrepancy contribution
$Y_r(J) = \frac{1}{2^m} \sum_{n=0}^{2^m - 1} (\mathbf{1}_J(\bm{x}_n(q) \oplus \bm{\sigma})
- \mathbb{E}_{q', \bm{\sigma}'}[\mathbf{1}_J(\bm{x}_n(q') \oplus \bm{\sigma}')])$. -/
noncomputable def korobovDiscrepancyTerm (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) (σ : Fin s → ℝ) (J : Set (Fin s → ℝ)) : ℝ :=
  (1 / (2 : ℝ) ^ m) * ∑ n : Fin (2 ^ m),
    (J.indicator (1 : (Fin s → ℝ) → ℝ) (digitalShiftVec m (korobovPointSet m p q n) σ) -
      (1 / (2 : ℝ) ^ m) * ∑ q' ∈ polyModSet m, (1 / (2 : ℝ) ^ (m * s)) *
        ∑ σ' ∈ dyadicGridCube m s,
          J.indicator (1 : (Fin s → ℝ) → ℝ) (digitalShiftVec m (korobovPointSet m p q' n) σ'))

/-- Definitional formula for `korobovDiscrepancyTerm`. -/
theorem korobovDiscrepancyTerm_def (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) (σ : Fin s → ℝ) (J : Set (Fin s → ℝ)) :
    korobovDiscrepancyTerm m p q σ J =
      (1 / (2 : ℝ) ^ m) * ∑ n : Fin (2 ^ m),
        (J.indicator (1 : (Fin s → ℝ) → ℝ) (digitalShiftVec m (korobovPointSet m p q n) σ) -
          (1 / (2 : ℝ) ^ m) * ∑ q' ∈ polyModSet m, (1 / (2 : ℝ) ^ (m * s)) *
            ∑ σ' ∈ dyadicGridCube m s,
              J.indicator (1 : (Fin s → ℝ) → ℝ)
                (digitalShiftVec m (korobovPointSet m p q' n) σ')) := by rfl

private lemma avg_dyadicGridCube_indicator_anchoredBox {m s : ℕ} {x b : Fin s → ℝ}
    (hx : x ∈ unitCube s) (hb : b ∈ dyadicClosedGridCube m s) :
    (1 / (2 : ℝ) ^ (m * s)) * (∑ σ' ∈ dyadicGridCube m s,
      (NumberTheory.BracketingCover.anchoredBox b).indicator
        (1 : (Fin s → ℝ) → ℝ) (digitalShiftVec m x σ')) = ∏ j : Fin s, b j := by
  let μ₀ := ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))
  have hmeas : Measurable fun u : Fin s → ℝ ↦
      (NumberTheory.BracketingCover.anchoredBox b).indicator
        (1 : (Fin s → ℝ) → ℝ) (digitalShiftVec m x u) :=
    (measurable_const.indicator
      (NumberTheory.BracketingCover.measurableSet_anchoredBox b)).comp
      (measurable_digitalShiftVec_right m x)
  exact (integral_uniformOn_dyadicGridCube (μ := μ₀) (σ := id)
    measurable_id.aemeasurable Measure.map_id hmeas).symm.trans
    (integral_indicator_anchoredBox_digitalShiftVec (μ := μ₀) (σ := id)
      measurable_id.aemeasurable Measure.map_id hx hb)

private lemma volume_real_anchoredBox_dyadic {m s : ℕ} {b : Fin s → ℝ}
    (hb : b ∈ dyadicClosedGridCube m s) :
    MeasureTheory.volume.real (NumberTheory.BracketingCover.anchoredBox b) = ∏ j : Fin s, b j := by
  have hb0 : (0 : Fin s → ℝ) ≤ b :=
    (NumberTheory.BracketingCover.mem_closedUnitCube_iff_le.mp
      (mem_closedUnitCube_of_mem_dyadicClosedGridCube hb)).1
  rw [NumberTheory.BracketingCover.volume_real_anchoredBox hb0,
    NumberTheory.BracketingCover.cornerVolume_def]

/-- On any dyadic anchored box $J(\bm{b})$ with $\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$, the
centered discrepancy term `korobovDiscrepancyTerm m p q σ (anchoredBox b)` coincides with the
signed local discrepancy $\Delta(P_p(q) \oplus \bm{\sigma}, J(\bm{b}))$. -/
theorem korobovDiscrepancyTerm_anchoredBox_eq_signedLocalDiscrepancy {m s : ℕ}
    (p q : Polynomial (ZMod 2)) (σ : Fin s → ℝ) {b : Fin s → ℝ}
    (hb : b ∈ dyadicClosedGridCube m s) :
    korobovDiscrepancyTerm m p q σ (NumberTheory.BracketingCover.anchoredBox b) =
      signedLocalDiscrepancy (digitalShiftPointSet m (korobovPointSet m p q) σ)
        (NumberTheory.BracketingCover.anchoredBox b) := by
  have hN : 2 ^ m ≠ 0 := (Nat.two_pow_pos m).ne'
  have hinner : ∀ n : Fin (2 ^ m),
      (1 / (2 : ℝ) ^ m) * (∑ q' ∈ polyModSet m, (1 / (2 : ℝ) ^ (m * s)) *
        ∑ σ' ∈ dyadicGridCube m s, (NumberTheory.BracketingCover.anchoredBox b).indicator
          (1 : (Fin s → ℝ) → ℝ) (digitalShiftVec m (korobovPointSet m p q' n) σ')) =
        ∏ j : Fin s, b j := fun n ↦ by
    have hq : ∀ q' ∈ polyModSet m, (1 / (2 : ℝ) ^ (m * s)) *
        (∑ σ' ∈ dyadicGridCube m s, (NumberTheory.BracketingCover.anchoredBox b).indicator
          (1 : (Fin s → ℝ) → ℝ) (digitalShiftVec m (korobovPointSet m p q' n) σ')) =
        ∏ j : Fin s, b j := fun q' _ ↦
      avg_dyadicGridCube_indicator_anchoredBox (korobovPointSet_mem_unitCube m p q' n) hb
    rw [Finset.sum_congr rfl hq, Finset.sum_const, card_polyModSet, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
  rw [korobovDiscrepancyTerm_def, signedLocalDiscrepancy_eq_sum_indicator _ _ hN,
    volume_real_anchoredBox_dyadic hb]
  simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, digitalShiftPointSet_apply]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h2m]

/-- Discretized star-discrepancy upper bound for `randomKorobovUnion` over the finite closed dyadic
grid $\overline{\mathbb{Q}}_{2^m}^s$ in terms of `korobovDiscrepancyTerm`, with mesh error
$s / 2^m$. -/
theorem starDiscrepancy_randomKorobovUnion_le (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Fin (2 ^ m) → Polynomial (ZMod 2)) (σ : Fin (2 ^ m) → Fin s → ℝ) :
    NumberTheory.BracketingCover.starDiscrepancy (randomKorobovUnion m p q σ) ≤
      (dyadicClosedGridCube m s).sup' (dyadicClosedGridCube_nonempty m s)
        (fun b ↦ |(1 / (2 : ℝ) ^ m) * ∑ r : Fin (2 ^ m),
          korobovDiscrepancyTerm m p (q r) (σ r)
            (NumberTheory.BracketingCover.anchoredBox b)|) + (s : ℝ) / (2 : ℝ) ^ m := by
  rw [randomKorobovUnion_def]
  refine (starDiscrepancy_shiftedPointSetUnion_le m
    (fun r ↦ korobovPointSet m p (q r)) σ).trans (add_le_add ?_ le_rfl)
  refine Finset.sup'_le (dyadicClosedGridCube_nonempty m s) _ fun b hb ↦ ?_
  have hterm : ∀ r : Fin (2 ^ m),
      signedLocalDiscrepancy (digitalShiftPointSet m (korobovPointSet m p (q r)) (σ r))
        (NumberTheory.BracketingCover.anchoredBox b) =
      korobovDiscrepancyTerm m p (q r) (σ r) (NumberTheory.BracketingCover.anchoredBox b) :=
    fun r ↦ (korobovDiscrepancyTerm_anchoredBox_eq_signedLocalDiscrepancy p (q r) (σ r) hb).symm
  simp_rw [hterm]
  exact Finset.le_sup'
    (fun b' ↦ |(1 / (2 : ℝ) ^ m) * ∑ r : Fin (2 ^ m),
      korobovDiscrepancyTerm m p (q r) (σ r) (NumberTheory.BracketingCover.anchoredBox b')|) hb

/-! ### 2. Local Discrepancy Second Moment and Statement Discrepancy Analysis -/

/-- Dyadic Walsh group-linearity identity for Korobov polynomial lattice points: for $p \ne 0$ and
$\bm{k} \in \{0, \dots, 2^m - 1\}^s$, evaluating $\mathrm{wal}_{\bm{k}}$ at
$\bm{x}_n(q) \oplus \bm{x}_{n'}(q)$ coincides with evaluating at $\bm{x}_{n \oplus n'}(q)$. -/
theorem dyadicWalshMulti_digitalShiftVec_korobovPointSet {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp : p ≠ 0) (q : Polynomial (ZMod 2)) (n n' : Fin (2 ^ m)) {k : Fin s → ℕ}
    (hk : k ∈ freqCube m s) :
    dyadicWalshMulti k
        (digitalShiftVec m (korobovPointSet m p q n) (korobovPointSet m p q n')) =
      dyadicWalshMulti k (korobovPoint m p q (Nat.xor n.1 n'.1)) := by
  apply Complex.ofReal_injective
  rw [coe_dyadicWalshMulti, coe_dyadicWalshMulti, QMC.walshMulti_def, QMC.walshMulti_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hkj : QMC.digitLen 2 (k j) ≤ m := QMC.digitLen_le_of_lt_pow (mem_freqCube_iff.mp hk j)
  rw [QMC.walsh_eq_pow_sum (by norm_num) hkj, QMC.walsh_eq_pow_sum (by norm_num) hkj]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ham : a < m := Finset.mem_range.mp ha
  have hx_mem : korobovPointSet m p q n j ∈ Set.Ico (0 : ℝ) 1 :=
    mem_unitCube.mp (korobovPointSet_mem_unitCube m p q n) j
  rw [digitalShiftVec_apply, realDigit_digitalShift ham hx_mem, korobovPointSet_apply,
    korobovPointSet_apply, realDigit_korobovPoint_xor hp]

private lemma avg_dyadicWalshMulti_korobovPointSet {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp : p ≠ 0) (hp_deg : p.natDegree = m) (q : Polynomial (ZMod 2)) (k : Fin s → ℕ)
    [Decidable (p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ))] :
    (1 / (2 : ℝ) ^ m) * (∑ n : Fin (2 ^ m), dyadicWalshMulti k (korobovPointSet m p q n)) =
      if p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ) then 1 else 0 := by
  apply Complex.ofReal_injective
  have hsum := sum_walshMulti_korobovPointSet hp hp_deg q k
  have hcoe : (((1 / (2 : ℝ) ^ m) *
      ∑ n : Fin (2 ^ m), dyadicWalshMulti k (korobovPointSet m p q n) : ℝ) : ℂ) =
      ((1 / (2 : ℝ) ^ m : ℝ) : ℂ) *
        ∑ n : Fin (2 ^ m), QMC.walshMulti 2 k (korobovPointSet m p q n) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum]; congr 1
    exact Finset.sum_congr rfl fun n _ ↦ coe_dyadicWalshMulti k _
  rw [hcoe, hsum]
  split_ifs
  · have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    push_cast; field_simp [h2m]
  · simp

private lemma nat_xor_eq_zero_iff {a b : ℕ} : Nat.xor a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Nat.xor_self a⟩
  calc a = Nat.xor a 0 := (Nat.xor_zero a).symm
    _ = Nat.xor a (Nat.xor a b) := by rw [h]
    _ = Nat.xor (Nat.xor a a) b := (Nat.xor_assoc a a b).symm
    _ = b := by change (a ^^^ a) ^^^ b = b; rw [Nat.xor_self, Nat.zero_xor]

private lemma avg_dyadicGridCube_sq_signedLocalDiscrepancy {m s N : ℕ} (hN : N ≠ 0)
    {E : Fin N → Fin s → ℝ} (hE : ∀ n, E n ∈ unitCube s)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    (1 / (2 : ℝ) ^ (m * s)) * (∑ σ ∈ dyadicGridCube m s,
      (signedLocalDiscrepancy (digitalShiftPointSet m E σ)
        (NumberTheory.BracketingCover.anchoredBox b)) ^ 2) =
      ∑ k ∈ nonzeroFreqCube m s,
        (dyadicBoxWalshCoeffMulti m k b) ^ 2 *
          ((1 / (N : ℝ)) * ∑ n : Fin N, dyadicWalshMulti k (E n)) ^ 2 := by
  let A : (Fin s → ℕ) → ℝ := fun k ↦
    dyadicBoxWalshCoeffMulti m k b * ((1 / (N : ℝ)) * ∑ n : Fin N, dyadicWalshMulti k (E n))
  have hexp : ∀ σ ∈ dyadicGridCube m s,
      (signedLocalDiscrepancy (digitalShiftPointSet m E σ)
        (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 =
      ∑ k ∈ nonzeroFreqCube m s, ∑ k' ∈ nonzeroFreqCube m s,
        (A k * A k') * dyadicWalshMulti (fun j ↦ Nat.xor (k j) (k' j)) σ := by
    intro σ _
    have hshift_mem : ∀ n, digitalShiftPointSet m E σ n ∈ unitCube s := fun n ↦ by
      rw [digitalShiftPointSet_apply]; exact digitalShiftVec_mem_unitCube (m := m) (hE n) σ
    have h1 := signedLocalDiscrepancy_anchoredBox_eq_sum_walsh (m := m) hN hshift_mem hb
    have h2 : ∑ k ∈ nonzeroFreqCube m s, dyadicBoxWalshCoeffMulti m k b *
        ((1 / (N : ℝ)) * ∑ n : Fin N, dyadicWalshMulti k (digitalShiftPointSet m E σ n)) =
        ∑ k ∈ nonzeroFreqCube m s, A k * dyadicWalshMulti k σ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkl := (mem_nonzeroFreqCube_iff.mp hk).2
      have hshift : ∑ n : Fin N, dyadicWalshMulti k (digitalShiftPointSet m E σ n) =
          (∑ n : Fin N, dyadicWalshMulti k (E n)) * dyadicWalshMulti k σ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [digitalShiftPointSet_apply]; exact dyadicWalshMulti_digitalShiftVec hkl (hE n) σ
      dsimp only [A]; rw [hshift]; ring
    rw [h1, h2, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [← dyadicWalshMulti_mul_dyadicWalshMulti]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  have hpair : ∀ k' ∈ nonzeroFreqCube m s,
      (1 / (2 : ℝ) ^ (m * s)) * (∑ σ ∈ dyadicGridCube m s,
        (A k * A k') * dyadicWalshMulti (fun j ↦ Nat.xor (k j) (k' j)) σ) =
      if k' = k then (A k) ^ 2 else 0 := by
    intro k' hk'
    have hxor_mem : (fun j ↦ Nat.xor (k j) (k' j)) ∈ freqCube m s :=
      mem_freqCube_iff.mpr fun j ↦
        Nat.xor_lt_two_pow ((mem_nonzeroFreqCube_iff.mp hk).2 j)
          ((mem_nonzeroFreqCube_iff.mp hk').2 j)
    rw [← Finset.mul_sum, mul_left_comm, sum_dyadicWalshMulti_dyadicGridCube hxor_mem]
    have hiff : (fun j ↦ Nat.xor (k j) (k' j)) = 0 ↔ k' = k :=
      ⟨fun h ↦ funext fun j ↦ (nat_xor_eq_zero_iff.mp (congrFun h j)).symm,
        fun h ↦ h ▸ funext fun j ↦ Nat.xor_self (k' j)⟩
    by_cases hkk' : k' = k
    · subst hkk'; rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr rfl) hn]; simp [sq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hkk']; simp [hkk']
  rw [Finset.sum_congr rfl hpair, Finset.sum_ite_eq' _ _ (fun _ ↦ (A k) ^ 2),
    ite_eq_left_iff.mpr fun hn ↦ absurd hk hn]
  dsimp only [A]; ring

/-- Exact finite-average second-moment identity for the signed local discrepancy of a randomly
selected and digitally shifted Korobov polynomial lattice point set over $G_m \times
\mathbb{Q}_{2^m}^s$ in terms of dual-lattice divisibility counts. -/
theorem avg_sq_signedLocalDiscrepancy_korobov_eq {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp : p ≠ 0) (hp_deg : p.natDegree = m) {b : Fin s → ℝ}
    (hb : b ∈ dyadicClosedGridCube m s)
    [∀ k : Fin s → ℕ, DecidablePred fun q : Polynomial (ZMod 2) ↦
      p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)] :
    (1 / (2 : ℝ) ^ m) * (∑ q ∈ polyModSet m, (1 / (2 : ℝ) ^ (m * s)) *
      ∑ σ ∈ dyadicGridCube m s,
        (signedLocalDiscrepancy (digitalShiftPointSet m (korobovPointSet m p q) σ)
          (NumberTheory.BracketingCover.anchoredBox b)) ^ 2) =
      ∑ k ∈ nonzeroFreqCube m s, (dyadicBoxWalshCoeffMulti m k b) ^ 2 *
        ((1 / (2 : ℝ) ^ m) * (((polyModSet m).filter fun q ↦
          p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)).card : ℝ)) := by
  have hN : 2 ^ m ≠ 0 := (Nat.two_pow_pos m).ne'
  have hinner : ∀ q ∈ polyModSet m, (1 / (2 : ℝ) ^ (m * s)) *
      (∑ σ ∈ dyadicGridCube m s,
        (signedLocalDiscrepancy (digitalShiftPointSet m (korobovPointSet m p q) σ)
          (NumberTheory.BracketingCover.anchoredBox b)) ^ 2) =
      ∑ k ∈ nonzeroFreqCube m s, (dyadicBoxWalshCoeffMulti m k b) ^ 2 *
        (if p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ) then (1 : ℝ) else 0) := by
    intro q _
    rw [avg_dyadicGridCube_sq_signedLocalDiscrepancy hN (korobovPointSet_mem_unitCube m p q) hb]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
    rw [hcast, avg_dyadicWalshMulti_korobovPointSet hp hp_deg q k]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]
  congr 2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Sharp finite-average local discrepancy second-moment bound for $1 \le s$ and irreducible
modulus $p \in \mathbb{Z}_2[x]$ of degree $m$: the average over $(q, \bm{\sigma}) \in G_m \times
\mathbb{Q}_{2^m}^s$ is bounded by $\frac{s - 1}{2^m} (\prod_{j=1}^s b_j)(1 - \prod_{j=1}^s b_j)$. -/
theorem avg_sq_signedLocalDiscrepancy_korobov_le_sub_one {m s : ℕ} (hs : 1 ≤ s)
    {p : Polynomial (ZMod 2)} (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    (1 / (2 : ℝ) ^ m) * (∑ q ∈ polyModSet m, (1 / (2 : ℝ) ^ (m * s)) *
      ∑ σ ∈ dyadicGridCube m s,
        (signedLocalDiscrepancy (digitalShiftPointSet m (korobovPointSet m p q) σ)
          (NumberTheory.BracketingCover.anchoredBox b)) ^ 2) ≤
      (((s : ℝ) - 1) / (2 : ℝ) ^ m) * (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) := by
  classical
  rw [avg_sq_signedLocalDiscrepancy_korobov_eq hp_irr.ne_zero hp_deg hb]
  have hterm : ∀ k ∈ nonzeroFreqCube m s,
      (dyadicBoxWalshCoeffMulti m k b) ^ 2 * ((1 / (2 : ℝ) ^ m) *
        (((polyModSet m).filter fun q ↦
          p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)).card : ℝ)) ≤
      (((s : ℝ) - 1) / (2 : ℝ) ^ m) * (dyadicBoxWalshCoeffMulti m k b) ^ 2 := by
    intro k hk
    rcases mem_nonzeroFreqCube_iff.mp hk with ⟨hk0, hkl⟩
    have hcard_real : (((polyModSet m).filter fun q ↦
        p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)).card : ℝ) ≤ (s : ℝ) - 1 := by
      calc (((polyModSet m).filter fun q ↦
            p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)).card : ℝ)
          ≤ ((s - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (card_korobov_dual_hits_le hp_irr hp_deg hkl hk0)
        _ = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
    have hdiv : (1 / (2 : ℝ) ^ m) * (((polyModSet m).filter fun q ↦
        p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)).card : ℝ) ≤
        ((s : ℝ) - 1) / (2 : ℝ) ^ m := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hcard_real (by positivity)
    exact (mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)).trans_eq (mul_comm _ _)
  calc ∑ k ∈ nonzeroFreqCube m s, (dyadicBoxWalshCoeffMulti m k b) ^ 2 *
        ((1 / (2 : ℝ) ^ m) * (((polyModSet m).filter fun q ↦
          p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)).card : ℝ))
      ≤ ∑ k ∈ nonzeroFreqCube m s,
          (((s : ℝ) - 1) / (2 : ℝ) ^ m) * (dyadicBoxWalshCoeffMulti m k b) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (((s : ℝ) - 1) / (2 : ℝ) ^ m) * (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) := by
        rw [← Finset.mul_sum, sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_sq hb, mul_assoc]

private lemma prod_mem_Icc_of_mem_dyadicClosedGridCube {m s : ℕ} {b : Fin s → ℝ}
    (hb : b ∈ dyadicClosedGridCube m s) : (∏ j : Fin s, b j) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← volume_real_anchoredBox_dyadic hb]
  exact ⟨measureReal_nonneg,
    NumberTheory.BracketingCover.volume_real_le_one_of_subset_closedUnitCube
      (NumberTheory.BracketingCover.anchoredBox_subset_closedUnitCube
        (mem_closedUnitCube_of_mem_dyadicClosedGridCube hb))⟩

/-- Finite-average local discrepancy second-moment bound across all dimensions $s \in \mathbb{N}$:
for an irreducible modulus $p \in \mathbb{Z}_2[x]$ of degree $m$ and $\bm{b} \in
\overline{\mathbb{Q}}_{2^m}^s$, the average squared local discrepancy over $G_m \times
\mathbb{Q}_{2^m}^s$ is at most $\frac{s}{2^m} (\prod_{j=1}^s b_j)(1 - \prod_{j=1}^s b_j)$. -/
theorem avg_sq_signedLocalDiscrepancy_korobov_le {m s : ℕ}
    {p : Polynomial (ZMod 2)} (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    (1 / (2 : ℝ) ^ m) * (∑ q ∈ polyModSet m, (1 / (2 : ℝ) ^ (m * s)) *
      ∑ σ ∈ dyadicGridCube m s,
        (signedLocalDiscrepancy (digitalShiftPointSet m (korobovPointSet m p q) σ)
          (NumberTheory.BracketingCover.anchoredBox b)) ^ 2) ≤
      ((s : ℝ) / (2 : ℝ) ^ m) * (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · classical
    rw [avg_sq_signedLocalDiscrepancy_korobov_eq hp_irr.ne_zero hp_deg hb]
    have hemp : nonzeroFreqCube m 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦
      (mem_nonzeroFreqCube_iff.mp hk).1 (Subsingleton.elim k 0)
    simp [hemp]
  · refine (avg_sq_signedLocalDiscrepancy_korobov_le_sub_one hs hp_irr hp_deg hb).trans ?_
    have hprod := prod_mem_Icc_of_mem_dyadicClosedGridCube hb
    have hdiv : ((s : ℝ) - 1) / (2 : ℝ) ^ m ≤ (s : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiv (mul_nonneg hprod.1 (sub_nonneg.mpr hprod.2))

/-- Uniform box-independent finite-average second-moment bound $\le s / 2^m$ over $G_m \times
\mathbb{Q}_{2^m}^s$. -/
theorem avg_sq_signedLocalDiscrepancy_korobov_le_div {m s : ℕ}
    {p : Polynomial (ZMod 2)} (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    (1 / (2 : ℝ) ^ m) * (∑ q ∈ polyModSet m, (1 / (2 : ℝ) ^ (m * s)) *
      ∑ σ ∈ dyadicGridCube m s,
        (signedLocalDiscrepancy (digitalShiftPointSet m (korobovPointSet m p q) σ)
          (NumberTheory.BracketingCover.anchoredBox b)) ^ 2) ≤ (s : ℝ) / (2 : ℝ) ^ m := by
  refine (avg_sq_signedLocalDiscrepancy_korobov_le hp_irr hp_deg hb).trans ?_
  have hprod := prod_mem_Icc_of_mem_dyadicClosedGridCube hb
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (by nlinarith [hprod.1, hprod.2])

private lemma measurable_signedLocalDiscrepancy_korobov_prod (m : ℕ) (p : Polynomial (ZMod 2))
    {s : ℕ} {J : Set (Fin s → ℝ)} (hJ : MeasurableSet J) :
    Measurable fun z : Polynomial (ZMod 2) × (Fin s → ℝ) ↦
      signedLocalDiscrepancy (digitalShiftPointSet m (korobovPointSet m p z.1) z.2) J := by
  have hN : 2 ^ m ≠ 0 := (Nat.two_pow_pos m).ne'
  simp_rw [signedLocalDiscrepancy_eq_sum_indicator _ J hN, digitalShiftPointSet_apply]
  refine (measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ ?_)).sub measurable_const
  have hpt : Measurable fun q : Polynomial (ZMod 2) ↦ korobovPointSet m p (s := s) q n :=
    measurable_of_polyZModTwo _
  exact (measurable_const.indicator hJ).comp
    ((measurable_digitalShiftVec m).comp ((hpt.comp measurable_fst).prodMk measurable_snd))

private lemma integral_prod_uniformOn_polyModSet_dyadicGridCube {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m s : ℕ} {q : Ω → Polynomial (ZMod 2)} {σ : Ω → Fin s → ℝ}
    (h_indep : ProbabilityTheory.IndepFun q σ μ)
    (hq_meas : AEMeasurable q μ) (hσ_meas : AEMeasurable σ μ)
    (hq_unif :
      Measure.map q μ = ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2))))
    (hσ_unif :
      Measure.map σ μ = ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    {F : Polynomial (ZMod 2) × (Fin s → ℝ) → ℝ} (hF_meas : Measurable F)
    {C : ℝ} (hF_bdd : ∀ z, ‖F z‖ ≤ C) :
    ∫ ω, F (q ω, σ ω) ∂μ = (1 / (2 : ℝ) ^ m) * ∑ q' ∈ polyModSet m,
      (1 / (2 : ℝ) ^ (m * s)) * ∑ σ' ∈ dyadicGridCube m s, F (q', σ') := by
  let μ₁ := ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2)))
  let μ₂ := ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_uniformOn_polyModSet m
  have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_uniformOn_dyadicGridCube m s
  have hσ₁ : SigmaFinite (μ.map q) := hq_unif ▸ inferInstance
  have hσ₂ : SigmaFinite (μ.map σ) := hσ_unif ▸ inferInstance
  have hmap_prod : μ.map (fun ω ↦ (q ω, σ ω)) = μ₁.prod μ₂ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map' hq_meas hσ_meas hσ₁ hσ₂).mp h_indep,
      hq_unif, hσ_unif]
  have hint_prod : Integrable F (μ₁.prod μ₂) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable C (ae_of_all _ hF_bdd)
  rw [← integral_map (hq_meas.prodMk hσ_meas) hF_meas.aestronglyMeasurable, hmap_prod,
    MeasureTheory.integral_prod F hint_prod, integral_uniformOn_polyModSet_self]
  congr 1
  refine Finset.sum_congr rfl fun q' _ ↦
    integral_uniformOn_dyadicGridCube (μ := μ₂) (σ := id) measurable_id.aemeasurable
      Measure.map_id (hF_meas.comp (measurable_const.prodMk measurable_id))

/-- Bochner-integral local discrepancy second-moment bound across all dimensions $s \in \mathbb{N}$:
for an irreducible modulus $p \in \mathbb{Z}_2[x]$ of degree $m$, independent random variables
$q$ and $\bm{\sigma}$ uniformly distributed on $G_m$ and $\mathbb{Q}_{2^m}^s$, and
$\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$,
$\mathbb{E}[\Delta^2(P_p(q) \oplus \bm{\sigma}, J(\bm{b}))]
\le \frac{s}{2^m} (\prod_{j=1}^s b_j)(1 - \prod_{j=1}^s b_j)$. -/
theorem integral_sq_signedLocalDiscrepancy_korobov_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {q : Ω → Polynomial (ZMod 2)} {σ : Ω → Fin s → ℝ}
    (h_indep : ProbabilityTheory.IndepFun q σ μ)
    (hq_meas : AEMeasurable q μ) (hσ_meas : AEMeasurable σ μ)
    (hq_unif :
      Measure.map q μ = ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2))))
    (hσ_unif :
      Measure.map σ μ = ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ ω, (signedLocalDiscrepancy (digitalShiftPointSet m (korobovPointSet m p (q ω)) (σ ω))
        (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 ∂μ ≤
      ((s : ℝ) / (2 : ℝ) ^ m) * (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) := by
  let F : Polynomial (ZMod 2) × (Fin s → ℝ) → ℝ := fun z ↦
    (signedLocalDiscrepancy (digitalShiftPointSet m (korobovPointSet m p z.1) z.2)
      (NumberTheory.BracketingCover.anchoredBox b)) ^ 2
  have hF_meas : Measurable F :=
    (continuous_pow 2).measurable.comp (measurable_signedLocalDiscrepancy_korobov_prod m p
      (NumberTheory.BracketingCover.measurableSet_anchoredBox b))
  have hF_bdd : ∀ z, ‖F z‖ ≤ 1 := fun z ↦ by
    dsimp only [F]; rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_signedLocalDiscrepancy_anchoredBox_le_one
      (digitalShiftPointSet m (korobovPointSet m p z.1) z.2)
      (mem_closedUnitCube_of_mem_dyadicClosedGridCube hb))
  have heq := integral_prod_uniformOn_polyModSet_dyadicGridCube h_indep hq_meas hσ_meas
    hq_unif hσ_unif hF_meas hF_bdd
  dsimp only [F] at heq; rw [heq]
  exact avg_sq_signedLocalDiscrepancy_korobov_le hp_irr hp_deg hb

/-- Uniform box-independent Bochner-integral second-moment bound $\le s / 2^m$ for a randomly
selected and digitally shifted Korobov polynomial lattice point set. -/
theorem integral_sq_signedLocalDiscrepancy_korobov_le_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {q : Ω → Polynomial (ZMod 2)} {σ : Ω → Fin s → ℝ}
    (h_indep : ProbabilityTheory.IndepFun q σ μ)
    (hq_meas : AEMeasurable q μ) (hσ_meas : AEMeasurable σ μ)
    (hq_unif :
      Measure.map q μ = ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2))))
    (hσ_unif :
      Measure.map σ μ = ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ ω, (signedLocalDiscrepancy (digitalShiftPointSet m (korobovPointSet m p (q ω)) (σ ω))
        (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 ∂μ ≤ (s : ℝ) / (2 : ℝ) ^ m := by
  refine (integral_sq_signedLocalDiscrepancy_korobov_le hp_irr hp_deg h_indep hq_meas hσ_meas
    hq_unif hσ_unif hb).trans ?_
  have hprod := prod_mem_Icc_of_mem_dyadicClosedGridCube hb
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (by nlinarith [hprod.1, hprod.2])

/-- Strict inequality refuting equality in the local discrepancy variance formula for every
interior dyadic box volume $0 < \prod_{j=1}^s b_j < 1$: the expected squared local discrepancy is
strictly smaller than $\frac{s}{2^m} (\prod_{j=1}^s b_j)(1 - \prod_{j=1}^s b_j)$. -/
theorem avg_sq_signedLocalDiscrepancy_korobov_lt {m s : ℕ}
    {p : Polynomial (ZMod 2)} (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s)
    (hprod_pos : 0 < ∏ j : Fin s, b j) (hprod_lt : ∏ j : Fin s, b j < 1) :
    (1 / (2 : ℝ) ^ m) * (∑ q ∈ polyModSet m, (1 / (2 : ℝ) ^ (m * s)) *
      ∑ σ ∈ dyadicGridCube m s,
        (signedLocalDiscrepancy (digitalShiftPointSet m (korobovPointSet m p q) σ)
          (NumberTheory.BracketingCover.anchoredBox b)) ^ 2) <
      ((s : ℝ) / (2 : ℝ) ^ m) * (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp at hprod_lt
  · refine (avg_sq_signedLocalDiscrepancy_korobov_le_sub_one hs hp_irr hp_deg hb).trans_lt ?_
    have hpos_fac : 0 < (∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j) :=
      mul_pos hprod_pos (sub_pos.mpr hprod_lt)
    have hlt_div : ((s : ℝ) - 1) / (2 : ℝ) ^ m < (s : ℝ) / (2 : ℝ) ^ m :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    rw [mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_right hlt_div hpos_fac

/-- Concrete non-degenerate counterexample at $m = 2$, $s = 2$, $p(x) = x^2 + x + 1 \in
\mathbb{Z}_2[x]$, and $\bm{b} = (1/2, 1/2) \in \overline{\mathbb{Q}}_4^2$, verifying all
irreducibility, degree, and dyadic-grid hypotheses while refuting the equality
$\mathbb{E}_{q, \bm{\sigma}}[\Delta^2(P_p(q) \oplus \bm{\sigma}, J(\bm{b}))]
= \frac{s}{2^m} (\prod_{j=1}^s b_j)(1 - \prod_{j=1}^s b_j)$. -/
theorem lem_EDelta_equality_counterexample :
    let p : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
    let b : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    Irreducible p ∧ p.natDegree = 2 ∧ b ∈ dyadicClosedGridCube 2 2 ∧
      (1 / (2 : ℝ) ^ 2) * (∑ q ∈ polyModSet 2, (1 / (2 : ℝ) ^ (2 * 2)) *
        ∑ σ ∈ dyadicGridCube 2 2,
          (signedLocalDiscrepancy (digitalShiftPointSet 2 (korobovPointSet 2 p q) σ)
            (NumberTheory.BracketingCover.anchoredBox b)) ^ 2) ≠
        ((2 : ℝ) / (2 : ℝ) ^ 2) * (∏ j : Fin 2, b j) * (1 - ∏ j : Fin 2, b j) := by
  dsimp only
  have hb : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ dyadicClosedGridCube 2 2 :=
    mem_dyadicClosedGridCube_iff.mpr fun _ ↦ Or.inr ⟨2, by norm_num, by norm_num⟩
  have hprod : (∏ _j : Fin 2, (1 / 2 : ℝ)) = 1 / 4 := by norm_num
  have hlt := avg_sq_signedLocalDiscrepancy_korobov_lt irreducible_X_sq_add_X_add_one
    natDegree_X_sq_add_X_add_one hb (by rw [hprod]; norm_num) (by rw [hprod]; norm_num)
  exact ⟨irreducible_X_sq_add_X_add_one, natDegree_X_sq_add_X_add_one, hb, hlt.ne⟩

/-! ### 3. Range, Zero-Mean, and Variance-Sum Bounds for `korobovDiscrepancyTerm` -/

/-- For every $\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$, the discrepancy term
`korobovDiscrepancyTerm m p q σ (anchoredBox b)` has absolute value at most `1`. -/
theorem abs_korobovDiscrepancyTerm_anchoredBox_le_one {m s : ℕ}
    (p q : Polynomial (ZMod 2)) (σ : Fin s → ℝ) {b : Fin s → ℝ}
    (hb : b ∈ dyadicClosedGridCube m s) :
    |korobovDiscrepancyTerm m p q σ (NumberTheory.BracketingCover.anchoredBox b)| ≤ 1 := by
  rw [korobovDiscrepancyTerm_anchoredBox_eq_signedLocalDiscrepancy p q σ hb]
  exact abs_signedLocalDiscrepancy_anchoredBox_le_one _
    (mem_closedUnitCube_of_mem_dyadicClosedGridCube hb)

/-- Measurability of the centered discrepancy contribution $(q, \bm{\sigma}) \mapsto Y_r(J)$ on
$\mathbb{Z}_2[x] \times \mathbb{R}^s$ for every measurable set $J \subseteq \mathbb{R}^s$. -/
theorem measurable_korobovDiscrepancyTerm_prod (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    {J : Set (Fin s → ℝ)} (hJ : MeasurableSet J) :
    Measurable fun z : Polynomial (ZMod 2) × (Fin s → ℝ) ↦
      korobovDiscrepancyTerm m p z.1 z.2 J := by
  rw [funext fun z : Polynomial (ZMod 2) × (Fin s → ℝ) ↦
    korobovDiscrepancyTerm_def m p z.1 z.2 J]
  refine measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ ?_)
  have hpt : Measurable fun q : Polynomial (ZMod 2) ↦ korobovPointSet m p (s := s) q n :=
    measurable_of_polyZModTwo _
  exact ((measurable_const.indicator hJ).comp
    ((measurable_digitalShiftVec m).comp ((hpt.comp measurable_fst).prodMk measurable_snd))).sub
    measurable_const

/-- Zero-mean property $\mathbb{E}[Y_r(J(\bm{b}))] = 0$ for independent random variables $q$ and
$\bm{\sigma}$ uniformly distributed on $G_m$ and $\mathbb{Q}_{2^m}^s$ and any
$\bm{b} \in \overline{\mathbb{Q}}_{2^m}^s$. -/
theorem integral_korobovDiscrepancyTerm_anchoredBox_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {m s : ℕ} (p : Polynomial (ZMod 2))
    {q : Ω → Polynomial (ZMod 2)} {σ : Ω → Fin s → ℝ}
    (h_indep : ProbabilityTheory.IndepFun q σ μ)
    (hq_meas : AEMeasurable q μ) (hσ_meas : AEMeasurable σ μ)
    (hq_unif :
      Measure.map q μ = ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2))))
    (hσ_unif :
      Measure.map σ μ = ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∫ ω, korobovDiscrepancyTerm m p (q ω) (σ ω)
      (NumberTheory.BracketingCover.anchoredBox b) ∂μ = 0 := by
  let F : Polynomial (ZMod 2) × (Fin s → ℝ) → ℝ := fun z ↦
    korobovDiscrepancyTerm m p z.1 z.2 (NumberTheory.BracketingCover.anchoredBox b)
  have hF_meas : Measurable F := measurable_korobovDiscrepancyTerm_prod m p
    (NumberTheory.BracketingCover.measurableSet_anchoredBox b)
  have hF_bdd : ∀ z, ‖F z‖ ≤ 1 := fun z ↦ by
    rw [Real.norm_eq_abs]; exact abs_korobovDiscrepancyTerm_anchoredBox_le_one p z.1 z.2 hb
  have heq := integral_prod_uniformOn_polyModSet_dyadicGridCube h_indep hq_meas hσ_meas
    hq_unif hσ_unif hF_meas hF_bdd
  dsimp only [F] at heq; rw [heq]
  have hinner : ∀ q' ∈ polyModSet m, (1 / (2 : ℝ) ^ (m * s)) *
      ∑ σ' ∈ dyadicGridCube m s,
        korobovDiscrepancyTerm m p q' σ' (NumberTheory.BracketingCover.anchoredBox b) = 0 := by
    intro q' _
    simp_rw [korobovDiscrepancyTerm_anchoredBox_eq_signedLocalDiscrepancy p q' _ hb]
    exact avg_signedLocalDiscrepancy_digitalShiftPointSet_eq_zero
      (korobovPointSet_mem_unitCube m p q') hb
  rw [Finset.sum_eq_zero hinner, mul_zero]

/-- Aggregated second-moment bound $\sum_{r=1}^{2^m} \mathbb{E}[Y_r(J(\bm{b}))^2] \le s$ across
$2^m$ pairs $(q_r, \bm{\sigma}_r)$ with independent uniform marginals on $G_m \times
\mathbb{Q}_{2^m}^s$. -/
theorem sum_integral_sq_korobovDiscrepancyTerm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {q : Fin (2 ^ m) → Ω → Polynomial (ZMod 2)} {σ : Fin (2 ^ m) → Ω → Fin s → ℝ}
    (h_indep : ∀ r, ProbabilityTheory.IndepFun (q r) (σ r) μ)
    (hq_meas : ∀ r, AEMeasurable (q r) μ) (hσ_meas : ∀ r, AEMeasurable (σ r) μ)
    (hq_unif : ∀ r,
      Measure.map (q r) μ = ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2))))
    (hσ_unif : ∀ r,
      Measure.map (σ r) μ = ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    {b : Fin s → ℝ} (hb : b ∈ dyadicClosedGridCube m s) :
    ∑ r : Fin (2 ^ m), (∫ ω, (korobovDiscrepancyTerm m p (q r ω) (σ r ω)
      (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 ∂μ) ≤ (s : ℝ) := by
  have hterm : ∀ r ∈ (Finset.univ : Finset (Fin (2 ^ m))),
      ∫ ω, (korobovDiscrepancyTerm m p (q r ω) (σ r ω)
        (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 ∂μ ≤ (s : ℝ) / (2 : ℝ) ^ m := by
    intro r _
    simp_rw [korobovDiscrepancyTerm_anchoredBox_eq_signedLocalDiscrepancy p _ _ hb]
    exact integral_sq_signedLocalDiscrepancy_korobov_le_div hp_irr hp_deg
      (h_indep r) (hq_meas r) (hσ_meas r) (hq_unif r) (hσ_unif r) hb
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]

end Papers.arxiv_2509_15877
