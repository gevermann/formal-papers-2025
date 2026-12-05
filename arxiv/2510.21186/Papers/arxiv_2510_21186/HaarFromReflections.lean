module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Sho Matsumoto, "Weingarten
   Calculus with Virtual Isometries", arXiv:2510.21186v1, https://arxiv.org/abs/2510.21186, DOI:
   https://doi.org/10.3842/SIGMA.2026.077. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21186.RankOneMoments

/-!
# Section 2.5: Haar-Distributed Matrices from Reflections (`arXiv:2510.21186v1`)

This module formalizes Section 2.5 (`\label{sec:compute-integral}`,
`CollinsMatsumoto20251024.tex:780-869`) of Benoît Collins and Sho Matsumoto, *"Weingarten Calculus
with Virtual Isometries"* (`arXiv:2510.21186v1`, *SIGMA* 22 (2026), 077), under standard Lean
axioms:
- **Lemma 2.15**: block-embedded reflection factors
  $\tilde{R}_{r+1} = R_{r+1}(X_{r+1}) \oplus I_{n-(r+1)} \in \mathrm{U}(n)$, the descending
  product $\tilde{R}_n \tilde{R}_{n-1} \cdots \tilde{R}_1$ having the normalized Haar law on
  $\mathrm{U}(n)$, and agreement of its last $k$ columns with the truncated product
  $\tilde{R}_n \tilde{R}_{n-1} \cdots \tilde{R}_{n-k+1}$;
- Explicit expressions for the last two columns of $U \in \mathrm{U}(n)$ ($n \ge 2$) in terms of
  $R_n(X_n)$ and $R_{n-1}(X_{n-1})$;
- Sphere expectations of quadratic and quartic reflection entries proved from
  `rankOneDiffMatrix_moment` via $R = I - P$;
- Complete worked derivations of the degree-$2$ Haar moments
  $\mathbb{E}[u_{n-1,n-1} u_{n,n} \overline{u_{n-1,n} u_{n,n-1}}] = -\frac{1}{n(n+1)(n-1)} =
  \mathrm{Wg}_{2,n}((1\ 2))$ and
  $\mathbb{E}[|u_{n-1,n-1} u_{n,n}|^2] = \frac{1}{(n-1)(n+1)} = \mathrm{Wg}_{2,n}(e_2)$ via the
  reflection factorization.

## Main declarations

- `embeddedReflectionFactor`, `descendingReflectionProduct`, `descendingReflectionTailProduct`:
  $\tilde{R}_{r+1}$, $\tilde{R}_n \cdots \tilde{R}_1$, and $\tilde{R}_n \cdots \tilde{R}_{n-k+1}$.
- `haar_eq_map_descendingReflectionProduct`, `descendingReflectionProduct_last_cols_eq`,
  `haar_last_cols_eq_map_descendingReflectionTailProduct`: Lemma 2.15.
- `penultIndex`, `twoStepReflection_last_two_cols`, `descendingReflectionTailProduct_two_eq`,
  `descendingReflectionProduct_last_two_cols`: last-two-columns expansion (`L799-805`).
- `reflection_last_col_cov_moment`, `reflection_penult_last_cross_moment`,
  `reflection_penult_last_norm_sq_moment`: intermediate reflection moments (`L819-826`,
  `L848-852`).
- `haar_penult_last_swap_moment_via_reflections`,
  `haar_penult_last_diag_moment_via_reflections`: worked Haar moment evaluations recovering
  $\mathrm{Wg}_{2,n}((1\ 2))$ and $\mathrm{Wg}_{2,n}(e_2)$ (`L808-861`).

## Source correspondence

- `CollinsMatsumoto20251024.tex:785-794`: `embeddedReflectionFactor`,
  `descendingReflectionProduct`, `descendingReflectionTailProduct`,
  `haar_eq_map_descendingReflectionProduct`, `descendingReflectionProduct_last_cols_eq`,
  `haar_last_cols_eq_map_descendingReflectionTailProduct`.
- `CollinsMatsumoto20251024.tex:799-805`: `penultIndex`, `twoStepReflection_last_two_cols`,
  `descendingReflectionTailProduct_two_eq`, `descendingReflectionProduct_last_two_cols`.
- `CollinsMatsumoto20251024.tex:808-835`: `reflection_last_col_cov_moment`,
  `reflection_penult_last_cross_moment`, `haar_penult_last_swap_moment_eq_reflection_sum`,
  `haar_penult_last_swap_moment_via_reflections`.
- `CollinsMatsumoto20251024.tex:838-861`: `reflection_penult_last_norm_sq_moment`,
  `haar_penult_last_diag_moment_eq_reflection_sum`,
  `haar_penult_last_diag_moment_via_reflections`.

## Formalization Notes

None in Section 2.5.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21186

open MeasureTheory Metric ProbabilityTheory Weingarten TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Embedded Reflection Factors and Descending Product -/

/-- The block-embedded reflection factor $\tilde{R}_{r+1}(x) = R_{r+1}(x_{r+1}) \oplus
I_{n-(r+1)} \in \mathrm{U}(n)$ (`\label{lem:BNN_g}`, `CollinsMatsumoto20251024.tex:789-790`). -/
def embeddedReflectionFactor {n : ℕ}
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1)
    (r : Fin n) : Matrix.unitaryGroup (Fin n) ℂ :=
  Matrix.blockEmbed r.isLt (Matrix.reflectionUnitary (x r))

theorem embeddedReflectionFactor_def {n : ℕ}
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1)
    (r : Fin n) :
    embeddedReflectionFactor x r =
      Matrix.blockEmbed r.isLt (Matrix.reflectionUnitary (x r)) := by
  rfl

theorem embeddedReflectionFactor_eq_virtualIsometryFactor {n : ℕ}
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1)
    (r : Fin n) :
    embeddedReflectionFactor x r = Matrix.virtualIsometryFactor x r := by
  rfl

@[simp]
theorem embeddedReflectionFactor_apply_lt_lt {n : ℕ}
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1)
    (r : Fin n) {i j : Fin n} (hi : i.1 < r.1 + 1) (hj : j.1 < r.1 + 1) :
    (embeddedReflectionFactor x r).1 i j =
      reflectionMatrix (x r : EuclideanSpace ℂ (Fin (r.1 + 1))) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
  rw [embeddedReflectionFactor_def, Matrix.coe_blockEmbed,
    Matrix.blockEmbedMat_apply_lt_lt _ hi hj, Matrix.coe_reflectionUnitary,
    ← reflectionMatrix_succ]

theorem embeddedReflectionFactor_apply_castLE {n : ℕ}
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1)
    (r : Fin n) (i j : Fin (r.1 + 1)) :
    (embeddedReflectionFactor x r).1 (Fin.castLE r.isLt i) (Fin.castLE r.isLt j) =
      reflectionMatrix (x r : EuclideanSpace ℂ (Fin (r.1 + 1))) i j := by
  simp [i.isLt, j.isLt]

@[simp]
theorem embeddedReflectionFactor_apply_lt_ge {n : ℕ}
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1)
    (r : Fin n) {i j : Fin n} (hi : i.1 < r.1 + 1) (hj : r.1 + 1 ≤ j.1) :
    (embeddedReflectionFactor x r).1 i j = 0 := by
  rw [embeddedReflectionFactor_def, Matrix.coe_blockEmbed,
    Matrix.blockEmbedMat_apply_lt_ge _ hi hj]

@[simp]
theorem embeddedReflectionFactor_apply_ge {n : ℕ}
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1)
    (r : Fin n) {i j : Fin n} (hi : r.1 + 1 ≤ i.1) :
    (embeddedReflectionFactor x r).1 i j = if i = j then 1 else 0 := by
  rw [embeddedReflectionFactor_def, Matrix.coe_blockEmbed, Matrix.blockEmbedMat_apply_ge _ hi]

@[fun_prop]
private lemma measurable_embeddedReflectionFactor {n : ℕ} (r : Fin n) :
    Measurable fun x : ∀ s : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (s.1 + 1))) 1 ↦
      embeddedReflectionFactor x r :=
  (Matrix.measurable_blockEmbed r.isLt).comp
    (Matrix.measurable_reflectionUnitary.comp (measurable_pi_apply r))

/-- Descending reflection product $\tilde{R}_n \tilde{R}_{n-1} \cdots \tilde{R}_1 \in
\mathrm{U}(n)$ built from sphere vectors $x = (x_1, \dots, x_n)$ (`\label{lem:BNN_g}`,
`CollinsMatsumoto20251024.tex:791-792`). -/
def descendingReflectionProduct (n : ℕ)
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ((List.finRange n).reverse.map (embeddedReflectionFactor x)).prod

theorem descendingReflectionProduct_def (n : ℕ)
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1) :
    descendingReflectionProduct n x =
      ((List.finRange n).reverse.map (embeddedReflectionFactor x)).prod := by
  rfl

/-- `descendingReflectionProduct` agrees with the canonical iterated reflection product
`Matrix.virtualIsometryProd`. -/
theorem descendingReflectionProduct_eq_virtualIsometryProd (n : ℕ)
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1) :
    descendingReflectionProduct n x = Matrix.virtualIsometryProd n x := by
  rw [descendingReflectionProduct_def, Matrix.virtualIsometryProd_eq_list_prod]; rfl

@[fun_prop]
theorem measurable_descendingReflectionProduct (n : ℕ) :
    Measurable (descendingReflectionProduct n) := by
  rw [show descendingReflectionProduct n = Matrix.virtualIsometryProd n from
    funext (descendingReflectionProduct_eq_virtualIsometryProd n)]
  exact Matrix.measurable_virtualIsometryProd n

/-- Top-$k$ truncated reflection product $\tilde{R}_n \tilde{R}_{n-1} \cdots \tilde{R}_{n-k+1}
\in \mathrm{U}(n)$ (`\label{lem:BNN_g}`, `CollinsMatsumoto20251024.tex:793`). -/
def descendingReflectionTailProduct {n : ℕ} (k : ℕ)
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  (((List.finRange n).drop (n - k)).reverse.map (embeddedReflectionFactor x)).prod

theorem descendingReflectionTailProduct_def {n : ℕ} (k : ℕ)
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1) :
    descendingReflectionTailProduct k x =
      (((List.finRange n).drop (n - k)).reverse.map (embeddedReflectionFactor x)).prod := by
  rfl

/-- `descendingReflectionTailProduct k` agrees with `Matrix.virtualIsometryTail (n - k)`. -/
theorem descendingReflectionTailProduct_eq_virtualIsometryTail {n : ℕ} (k : ℕ)
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1) :
    descendingReflectionTailProduct k x = Matrix.virtualIsometryTail (n - k) x := by
  rfl

@[simp]
theorem descendingReflectionTailProduct_zero {n : ℕ}
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1) :
    descendingReflectionTailProduct 0 x = 1 := by
  rw [descendingReflectionTailProduct_def, Nat.sub_zero, List.drop_eq_nil_of_le (by simp)]; rfl

@[simp]
theorem descendingReflectionTailProduct_self (n : ℕ)
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1) :
    descendingReflectionTailProduct n x = descendingReflectionProduct n x := by
  simp [descendingReflectionTailProduct_def, descendingReflectionProduct_def]

private lemma measurable_list_prod_unitary {α : Type*} [MeasurableSpace α] {n : ℕ} :
    ∀ L : List (α → Matrix.unitaryGroup (Fin n) ℂ),
      (∀ f ∈ L, Measurable f) → Measurable fun x ↦ (L.map (fun f ↦ f x)).prod
  | [], _ => measurable_const
  | f :: L, hL => by
    have hmul : Measurable fun q : Matrix.unitaryGroup (Fin n) ℂ ×
        Matrix.unitaryGroup (Fin n) ℂ ↦ q.1 * q.2 :=
      Measurable.subtype_mk ((measurable_subtype_coe.comp measurable_fst).mul
        (measurable_subtype_coe.comp measurable_snd))
    simp only [List.map_cons, List.prod_cons]
    exact hmul.comp ((hL f List.mem_cons_self).prodMk
      (measurable_list_prod_unitary L fun g hg ↦ hL g (List.mem_cons_of_mem f hg)))

@[fun_prop]
theorem measurable_descendingReflectionTailProduct {n : ℕ} (k : ℕ) :
    Measurable (descendingReflectionTailProduct (n := n) k) := by
  let L := (((List.finRange n).drop (n - k)).reverse).map fun r
      (x : ∀ s : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (s.1 + 1))) 1) ↦
    embeddedReflectionFactor x r
  rw [show descendingReflectionTailProduct (n := n) k = fun x ↦ (L.map (fun f ↦ f x)).prod from
    funext fun x ↦ by dsimp only [L]; rw [descendingReflectionTailProduct_def, List.map_map]; rfl]
  exact measurable_list_prod_unitary L fun f hf ↦ by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf; exact measurable_embeddedReflectionFactor r

/-- Pushing the product of independent uniform sphere measures forward by
`descendingReflectionProduct n` yields the normalized Haar probability measure on $\mathrm{U}(n)$
(`\label{lem:BNN_g}`, `CollinsMatsumoto20251024.tex:791-792`). -/
theorem haar_eq_map_descendingReflectionProduct (n : ℕ) :
    (sphereProdMeasure n).map (descendingReflectionProduct n) =
      haarProb (Matrix.unitaryGroup (Fin n) ℂ) := by
  rw [show descendingReflectionProduct n = Matrix.virtualIsometryProd n from
    funext (descendingReflectionProduct_eq_virtualIsometryProd n)]
  exact map_virtualIsometryProd_sphereProdMeasure n

/-- For $k \le n$, every entry in the last $k$ columns ($n - k \le j$) of
`descendingReflectionProduct n x` agrees with that of `descendingReflectionTailProduct k x`
(`\label{lem:BNN_g}`, `CollinsMatsumoto20251024.tex:793-794`). -/
theorem descendingReflectionProduct_last_cols_eq {n k : ℕ} (hk : k ≤ n)
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1)
    (i j : Fin n) (hj : n - k ≤ j.1) :
    (descendingReflectionProduct n x).1 i j = (descendingReflectionTailProduct k x).1 i j := by
  rw [descendingReflectionProduct_eq_virtualIsometryProd,
    descendingReflectionTailProduct_eq_virtualIsometryTail]
  exact Matrix.virtualIsometryProd_col_eq_tail (Nat.le.intro (Nat.sub_add_cancel hk)) x i hj

/-- Distributional form of the last-$k$-columns truncation (`\label{lem:BNN_g}`,
`CollinsMatsumoto20251024.tex:793-794`): under `haarProb` on $\mathrm{U}(n)$, the joint law of
the last $k$ columns coincides with their pushforward law under
`descendingReflectionTailProduct k`. -/
theorem haar_last_cols_eq_map_descendingReflectionTailProduct {n k : ℕ} (hk : k ≤ n) :
    (haarProb (Matrix.unitaryGroup (Fin n) ℂ)).map
        (fun U ↦ fun i (j : {j : Fin n // n - k ≤ j.1}) ↦ U.1 i j.1) =
      ((sphereProdMeasure n).map (descendingReflectionTailProduct k)).map
        (fun U ↦ fun i (j : {j : Fin n // n - k ≤ j.1}) ↦ U.1 i j.1) := by
  let proj : Matrix.unitaryGroup (Fin n) ℂ → Fin n → {j : Fin n // n - k ≤ j.1} → ℂ :=
    fun U i j ↦ U.1 i j.1
  have hmeas_proj : Measurable proj :=
    (continuous_pi fun (i : Fin n) ↦ continuous_pi fun (j : {j : Fin n // n - k ≤ j.1}) ↦
      Continuous.matrix_elem continuous_subtype_val i j.1).measurable
  rw [← haar_eq_map_descendingReflectionProduct n,
    Measure.map_map hmeas_proj (measurable_descendingReflectionProduct n),
    Measure.map_map hmeas_proj (measurable_descendingReflectionTailProduct k)]
  congr 1; funext x i j; exact descendingReflectionProduct_last_cols_eq hk x i j.1 j.2

/-! ### 2. Last-Two-Columns Expansion (`CollinsMatsumoto20251024.tex:799-805`) -/

/-- The penultimate index $n - 2$ in `Fin n` for $n \ge 2$ (representing $n - 1$ in $1$-based
indexing). -/
def penultIndex {n : ℕ} (hn : 2 ≤ n) : Fin n :=
  ⟨n - 2, by omega⟩

theorem penultIndex_val {n : ℕ} (hn : 2 ≤ n) : (penultIndex hn).1 = n - 2 := by
  rfl

private lemma penultIndex_lt_lastIndex {n : ℕ} (hn : 2 ≤ n) :
    penultIndex hn < lastIndex (by omega : 1 ≤ n) := by
  rw [Fin.lt_def, penultIndex_val, lastIndex_val]; omega

private lemma penultIndex_ne_lastIndex {n : ℕ} (hn : 2 ≤ n) :
    penultIndex hn ≠ lastIndex (by omega : 1 ≤ n) :=
  ne_of_lt (penultIndex_lt_lastIndex hn)

/-- Explicit formulas for the last two columns of the two-step reflection product
$R_n(x_n) (R_{n-1}(x_{n-1}) \oplus 1) \in \mathrm{U}(n)$ (`CollinsMatsumoto20251024.tex:801-805`).
-/
theorem twoStepReflection_last_two_cols {n : ℕ} (hn : 2 ≤ n)
    (x_n : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
    (x_pred : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n - 1))) 1) (i : Fin n) :
    ((reflectionUnitaryN x_n *
          Matrix.blockEmbed (Nat.sub_le n 1) (reflectionUnitaryN x_pred)).1
        i (penultIndex hn) =
      ∑ j : Fin (n - 1),
        reflectionMatrix (x_n : EuclideanSpace ℂ (Fin n)) i (Fin.castLE (Nat.sub_le n 1) j) *
          reflectionMatrix (x_pred : EuclideanSpace ℂ (Fin (n - 1))) j
            (lastIndex (by omega : 1 ≤ n - 1))) ∧
    ((reflectionUnitaryN x_n *
          Matrix.blockEmbed (Nat.sub_le n 1) (reflectionUnitaryN x_pred)).1
        i (lastIndex (by omega : 1 ≤ n)) =
      reflectionMatrix (x_n : EuclideanSpace ℂ (Fin n)) i (lastIndex (by omega : 1 ≤ n))) := by
  refine ⟨?_, ?_⟩
  · rw [Submonoid.coe_mul, Matrix.mul_apply, coe_reflectionUnitaryN, Matrix.coe_blockEmbed,
      coe_reflectionUnitaryN]
    have hsub :
        (∑ l : Fin n,
            reflectionMatrix (x_n : EuclideanSpace ℂ (Fin n)) i l *
              Matrix.blockEmbedMat (n := n)
                (reflectionMatrix (x_pred : EuclideanSpace ℂ (Fin (n - 1))))
                l (penultIndex hn)) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.1 < n - 1),
            reflectionMatrix (x_n : EuclideanSpace ℂ (Fin n)) i l *
              Matrix.blockEmbedMat (n := n)
                (reflectionMatrix (x_pred : EuclideanSpace ℂ (Fin (n - 1))))
                l (penultIndex hn) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_).symm
      have hlge : n - 1 ≤ l.1 := Nat.not_lt.mp (by simpa using hl)
      have hne : l ≠ penultIndex hn := fun h ↦ by
        have hv := congrArg Fin.val h; rw [penultIndex_val] at hv; omega
      rw [Matrix.blockEmbedMat_apply_ge _ hlge, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        mul_zero]
    rw [hsub]
    have hp_lt : (penultIndex hn).1 < n - 1 := by rw [penultIndex_val]; omega
    symm
    refine Finset.sum_bij (fun (j : Fin (n - 1)) _ ↦ Fin.castLE (Nat.sub_le n 1) j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun a _ b _ hab ↦ Fin.castLE_injective (Nat.sub_le n 1) hab)
      (fun l hl ↦ ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ ↦ ?_
    have hj_lt : (Fin.castLE (Nat.sub_le n 1) j).1 < n - 1 := j.isLt
    rw [Matrix.blockEmbedMat_apply_lt_lt _ hj_lt hp_lt]
    congr 2; exact Fin.ext (by rw [penultIndex_val, lastIndex_val]; omega)
  · rw [Matrix.mul_blockEmbed_apply_ge (Nat.sub_le n 1) _ _ i (by rw [lastIndex_val]),
      coe_reflectionUnitaryN]

private lemma list_finRange_drop_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (List.finRange n).drop (n - 2) = [penultIndex hn, lastIndex (by omega : 1 ≤ n)] := by
  apply List.ext_getElem
  · simp; omega
  · intro k _ hk2
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hk2
    rcases k with _ | ⟨_ | k⟩
    · simp only [List.getElem_drop, add_zero, List.getElem_finRange, List.getElem_cons_zero]
      exact Fin.ext (by simp [penultIndex_val])
    · simp only [List.getElem_drop, List.getElem_finRange, List.getElem_cons_succ,
        List.getElem_cons_zero]
      exact Fin.ext (by simp only [Fin.val_cast, lastIndex_val]; omega)
    · omega

/-- For $n \ge 2$, the top-$2$ truncated reflection product $\tilde{R}_n \tilde{R}_{n-1}$ equals
$R_n(x_n) (R_{n-1}(x_{n-1}) \oplus 1)$. -/
theorem descendingReflectionTailProduct_two_eq {n : ℕ} (hn : 2 ≤ n)
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1) :
    descendingReflectionTailProduct 2 x =
      reflectionUnitaryN
          (Matrix.sphereCast (by rw [lastIndex_val]; omega) (x (lastIndex (by omega)))) *
        Matrix.blockEmbed (Nat.sub_le n 1)
          (reflectionUnitaryN
            (Matrix.sphereCast (by rw [penultIndex_val]; omega) (x (penultIndex hn)))) := by
  rw [descendingReflectionTailProduct_def, list_finRange_drop_sub_two hn]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr 1
  · rw [embeddedReflectionFactor_def]
    have hstep : ∀ (m : ℕ) (hm : m + 1 = n) (hm' : m + 1 ≤ n)
        (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1),
        Matrix.blockEmbed hm' (Matrix.reflectionUnitary v) =
          reflectionUnitaryN (Matrix.sphereCast hm v) := fun m hm hm' v ↦ by
      subst hm; apply Subtype.ext
      rw [Matrix.coe_blockEmbed, coe_reflectionUnitaryN, Matrix.coe_reflectionUnitary,
        Matrix.sphereCast_rfl, reflectionMatrix_succ]
      ext a b; exact Matrix.blockEmbedMat_apply_lt_lt _ a.isLt b.isLt
    exact hstep _ (by rw [lastIndex_val]; omega) (lastIndex (by omega)).isLt _
  · rw [embeddedReflectionFactor_def]
    have hstep : ∀ (m d : ℕ) (hm : m + 1 = d) (hdn : d ≤ n) (hm' : m + 1 ≤ n)
        (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1),
        Matrix.blockEmbed hm' (Matrix.reflectionUnitary v) =
          Matrix.blockEmbed hdn (reflectionUnitaryN (Matrix.sphereCast hm v)) :=
      fun m d hm hdn hm' v ↦ by
        subst hm; congr 1; exact Subtype.ext (by
          rw [Matrix.coe_reflectionUnitary, coe_reflectionUnitaryN, Matrix.sphereCast_rfl,
            reflectionMatrix_succ])
    exact hstep _ (n - 1) (by rw [penultIndex_val]; omega) (Nat.sub_le n 1)
      (penultIndex hn).isLt _

/-- Explicit formulas for the last two columns of `descendingReflectionProduct n x` for $n \ge 2$
(`CollinsMatsumoto20251024.tex:800-805`). -/
theorem descendingReflectionProduct_last_two_cols {n : ℕ} (hn : 2 ≤ n)
    (x : ∀ r : Fin n, Metric.sphere (0 : EuclideanSpace ℂ (Fin (r.1 + 1))) 1) (i : Fin n) :
    let x_n : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      Matrix.sphereCast (by rw [lastIndex_val]; omega) (x (lastIndex (by omega)))
    let x_pred : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n - 1))) 1 :=
      Matrix.sphereCast (by rw [penultIndex_val]; omega) (x (penultIndex hn))
    ((descendingReflectionProduct n x).1 i (penultIndex hn) =
      ∑ j : Fin (n - 1),
        reflectionMatrix (x_n : EuclideanSpace ℂ (Fin n)) i (Fin.castLE (Nat.sub_le n 1) j) *
          reflectionMatrix (x_pred : EuclideanSpace ℂ (Fin (n - 1))) j
            (lastIndex (by omega : 1 ≤ n - 1))) ∧
    ((descendingReflectionProduct n x).1 i (lastIndex (by omega : 1 ≤ n)) =
      reflectionMatrix (x_n : EuclideanSpace ℂ (Fin n)) i (lastIndex (by omega : 1 ≤ n))) := by
  intro x_n x_pred
  rw [descendingReflectionProduct_last_cols_eq hn x i (penultIndex hn) (by rw [penultIndex_val]),
    descendingReflectionProduct_last_cols_eq hn x i (lastIndex (by omega))
      (by rw [lastIndex_val]; omega),
    descendingReflectionTailProduct_two_eq hn x]
  exact twoStepReflection_last_two_cols hn x_n x_pred i

private lemma integral_haar_last_two_cols_eq {n : ℕ} (hn : 2 ≤ n)
    (G : (Fin n → ℂ) → (Fin n → ℂ) → ℂ) (hG : Continuous (Function.uncurry G)) :
    ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        G (fun i ↦ U.1 i (penultIndex hn)) (fun i ↦ U.1 i (lastIndex (by omega : 1 ≤ n)))
        ∂haarProb (Matrix.unitaryGroup (Fin n) ℂ) =
      ∫ x_n : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∫ x_pred : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n - 1))) 1,
          G (fun i ↦ ∑ j : Fin (n - 1),
                reflectionMatrix (x_n : EuclideanSpace ℂ (Fin n)) i
                    (Fin.castLE (Nat.sub_le n 1) j) *
                  reflectionMatrix (x_pred : EuclideanSpace ℂ (Fin (n - 1))) j
                    (lastIndex (by omega : 1 ≤ n - 1)))
            (fun i ↦ reflectionMatrix (x_n : EuclideanSpace ℂ (Fin n)) i
                (lastIndex (by omega : 1 ≤ n)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (n - 1))))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let f : Matrix.unitaryGroup (Fin (m + 2)) ℂ → ℂ := fun U ↦
    G (fun i ↦ U.1 i (penultIndex hn)) (fun i ↦ U.1 i (lastIndex (by omega : 1 ≤ m + 2)))
  have hf_cont : Continuous f :=
    hG.comp ((continuous_pi fun i ↦ Continuous.matrix_elem continuous_subtype_val i _).prodMk
      (continuous_pi fun i ↦ Continuous.matrix_elem continuous_subtype_val i _))
  change ∫ U, f U ∂haarProb (Matrix.unitaryGroup (Fin (m + 2)) ℂ) = _
  rw [integral_unitaryGroup_haarProb_eq_integral_integral
    (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x_n ↦ ?_); dsimp only
  have hg_cont : Continuous fun V : Matrix.unitaryGroup (Fin (m + 1)) ℂ ↦
      f (Matrix.reflectionUnitary x_n * Matrix.unitaryBlockDiagOne V) :=
    hf_cont.comp ((continuous_const_mul (Matrix.reflectionUnitary x_n)).comp
      Matrix.continuous_unitaryBlockDiagOne)
  rw [integral_unitaryGroup_haarProb_eq_integral_integral
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x_pred ↦ ?_); dsimp only
  have hconst : ∀ W : Matrix.unitaryGroup (Fin m) ℂ,
      f (Matrix.reflectionUnitary x_n *
          Matrix.unitaryBlockDiagOne
            (Matrix.reflectionUnitary x_pred * Matrix.unitaryBlockDiagOne W)) =
        G (fun i ↦ ∑ j : Fin (m + 1),
              reflectionMatrix (x_n : EuclideanSpace ℂ (Fin (m + 2))) i
                  (Fin.castLE (Nat.sub_le (m + 2) 1) j) *
                reflectionMatrix (x_pred : EuclideanSpace ℂ (Fin (m + 1))) j
                  (lastIndex (by omega : 1 ≤ m + 1)))
          (fun i ↦ reflectionMatrix (x_n : EuclideanSpace ℂ (Fin (m + 2))) i
              (lastIndex (by omega : 1 ≤ m + 2))) := fun W ↦ by
    have hprod :
        Matrix.reflectionUnitary x_n *
            Matrix.unitaryBlockDiagOne
              (Matrix.reflectionUnitary x_pred * Matrix.unitaryBlockDiagOne W) =
          (reflectionUnitaryN x_n *
              Matrix.blockEmbed (Nat.sub_le (m + 2) 1) (reflectionUnitaryN x_pred)) *
            Matrix.blockEmbed (by omega : m ≤ m + 2) W := by
      rw [← Matrix.blockEmbed_succ, ← Matrix.blockEmbed_succ, map_mul,
        Matrix.blockEmbed_trans, ← mul_assoc]
      congr 2
      · exact Subtype.ext (by
          rw [Matrix.coe_reflectionUnitary, coe_reflectionUnitaryN, reflectionMatrix_succ])
      · congr 1; exact Subtype.ext (by
          rw [Matrix.coe_reflectionUnitary, coe_reflectionUnitaryN, reflectionMatrix_succ])
    dsimp only [f]; rw [hprod]
    have hc1 := Matrix.mul_blockEmbed_apply_ge (by omega : m ≤ m + 2)
      (reflectionUnitaryN x_n *
        Matrix.blockEmbed (Nat.sub_le (m + 2) 1) (reflectionUnitaryN x_pred)) W
    congr 1
    · funext i; rw [hc1 i (by rw [penultIndex_val]; omega),
        (twoStepReflection_last_two_cols hn x_n x_pred i).1]; rfl
    · funext i; rw [hc1 i (by rw [lastIndex_val]; omega),
        (twoStepReflection_last_two_cols hn x_n x_pred i).2]
  simp_rw [hconst, integral_const, probReal_univ, one_smul]; rfl

/-! ### 3. Intermediate Reflection Moments (`L819-826`, `L848-852`) -/

private lemma integral_sphere_congr {d : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    (g : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ) (h : ∀ x, f x = g x) :
    ∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) =
      ∫ x, g x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) :=
  integral_congr_ae (Filter.Eventually.of_forall h)

private lemma integral_sphere_sub_add_sub {d : ℕ}
    {f₀ f₁ f₂ f₃ : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℂ}
    (h₀ : Integrable f₀ (uniformSphereMeasure (EuclideanSpace ℂ (Fin d))))
    (h₁ : Integrable f₁ (uniformSphereMeasure (EuclideanSpace ℂ (Fin d))))
    (h₂ : Integrable f₂ (uniformSphereMeasure (EuclideanSpace ℂ (Fin d))))
    (h₃ : Integrable f₃ (uniformSphereMeasure (EuclideanSpace ℂ (Fin d)))) :
    ∫ x, (f₀ x - f₁ x) + (f₃ x - f₂ x) ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) =
      (∫ x, f₀ x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) -
        ∫ x, f₁ x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin d))) +
      (∫ x, f₃ x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) -
        ∫ x, f₂ x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin d))) := by
  have ha :
      ∫ x, (f₀ x - f₁ x) + (f₃ x - f₂ x) ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) =
        (∫ x, (f₀ x - f₁ x) ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin d))) +
          ∫ x, (f₃ x - f₂ x) ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin d)) :=
    integral_add (h₀.sub h₁) (h₃.sub h₂)
  rw [ha, integral_sub h₀ h₁, integral_sub h₃ h₂]

private lemma norm_reflectionMatrix_entry_le_one {d : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) (i j : Fin d) :
    ‖reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) i j‖ ≤ 1 := by
  have hx : ‖(x : EuclideanSpace ℂ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hdiag := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M i i).re)
    (Matrix.mem_unitaryGroup_iff.mp (reflectionMatrix_mem_unitaryGroup hx))
  simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Complex.mul_conj,
    Matrix.one_apply, ↓reduceIte, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hdiag
  have hsq : Complex.normSq (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) i j) ≤ 1 := by
    linarith [Finset.single_le_sum
      (fun k _ ↦ Complex.normSq_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) i k))
      (Finset.mem_univ j)]
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) i j)]

private lemma measurable_reflectionMatrix_entry {d : ℕ} (i j : Fin d) :
    Measurable fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) i j :=
  ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_reflectionMatrix)).comp
    measurable_subtype_coe

private lemma measurable_rankOneDiff_entry {d : ℕ} (i j : Fin d) :
    Measurable fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin d)) i j :=
  ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_rankOneDiffMatrix)).comp
    measurable_subtype_coe

private def pMon {d m l : ℕ} (i j : Fin m → Fin d) (i' j' : Fin l → Fin d)
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) : ℂ :=
  (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin d)) (i r) (j r)) *
    ∏ s : Fin l,
      starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin d)) (i' s) (j' s))

private lemma integrable_pMon {d m l : ℕ} (i j : Fin m → Fin d) (i' j' : Fin l → Fin d) :
    Integrable (pMon i j i' j') (uniformSphereMeasure (EuclideanSpace ℂ (Fin d))) := by
  have hm1 : Measurable fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      ∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin d)) (i r) (j r) :=
    Finset.measurable_prod _ fun r _ ↦ measurable_rankOneDiff_entry (i r) (j r)
  have hm2 : Measurable fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      ∏ s : Fin l,
        starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin d)) (i' s) (j' s)) :=
    Finset.measurable_prod _ fun s _ ↦
      Complex.continuous_conj.measurable.comp (measurable_rankOneDiff_entry (i' s) (j' s))
  refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable ((2 : ℝ) ^ m * (2 : ℝ) ^ l)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [pMon, norm_mul, norm_prod]
  have hb1 : (∏ r : Fin m, ‖rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin d)) (i r) (j r)‖) ≤
      (2 : ℝ) ^ m := by
    simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin m)))
      (fun _ _ ↦ norm_nonneg _)
      fun r _ ↦ norm_rankOneDiffMatrix_apply_le_two (x := x) (i r) (j r)
  have hb2 : (∏ s : Fin l,
      ‖starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin d)) (i' s) (j' s))‖) ≤
      (2 : ℝ) ^ l := by
    have hpt : ∀ s ∈ (Finset.univ : Finset (Fin l)),
        ‖starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin d)) (i' s) (j' s))‖ ≤
          (2 : ℝ) := fun s _ ↦ by
      rw [Complex.norm_conj]; exact norm_rankOneDiffMatrix_apply_le_two (x := x) (i' s) (j' s)
    simpa using Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hpt
  exact mul_le_mul hb1 hb2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)

private lemma seqMult_vecEmpty {d : ℕ} (k : Fin d) : seqMult k ![] = 0 := by simp

private lemma seqMult_vecCons {m d : ℕ} (k a : Fin d) (u : Fin m → Fin d) :
    seqMult k (Matrix.vecCons a u) = (if a = k then 1 else 0) + seqMult k u := by
  rw [seqMult_def, seqMult_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp; by_cases hak : a = k <;> simp [hak]

private lemma risingFactorial_two (z : ℂ) : risingFactorial z 2 = z * (z + 1) := by
  rw [risingFactorial_succ, risingFactorial_one]; simp

private lemma pMon_integral_two {n m l : ℕ} (hn : 1 ≤ n) {a b : Fin n}
    (ha : a < lastIndex hn) (hb : b < lastIndex hn)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n)
    (hp : IsSeqPerm (Fin.append i j') (Fin.append j i'))
    (hzero : ∀ k < lastIndex hn, k ≠ a → k ≠ b → seqMult k (Fin.append i j') = 0) :
    ∫ x, pMon i j i' j' x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (if a = b then ((seqMult a (Fin.append i j')).factorial : ℂ)
       else ((seqMult a (Fin.append i j')).factorial : ℂ) *
         ((seqMult b (Fin.append i j')).factorial : ℂ)) *
        (risingFactorial (n : ℂ) (seqMult (lastIndex hn) (Fin.append i j')) /
          (risingFactorial (n : ℂ) m * risingFactorial (n : ℂ) l)) := by
  have hfun : (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ pMon i j i' j' x) =
      fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
          ∏ s : Fin l,
            starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' s) (j' s)) := rfl
  rw [hfun, rankOneDiffMatrix_moment_eq_of_isSeqPerm hn i j i' j' hp]
  congr 1
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    rw [Finset.prod_eq_single a]
    · intro k hk hka
      rw [hzero k (Finset.mem_filter.mp hk).2 hka hka, Nat.factorial_zero, Nat.cast_one]
    · intro h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; exact absurd ha h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    have ha_mem : a ∈ Finset.univ.filter (· < lastIndex hn) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    have hb_mem : b ∈ (Finset.univ.filter (· < lastIndex hn)).erase a :=
      Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    rw [← Finset.mul_prod_erase _ _ ha_mem, ← Finset.mul_prod_erase _ _ hb_mem]
    have hrest : (∏ k ∈ ((Finset.univ.filter (· < lastIndex hn)).erase a).erase b,
        ((seqMult k (Fin.append i j')).factorial : ℂ)) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        obtain ⟨hkb, hk'⟩ := Finset.mem_erase.mp hk
        obtain ⟨hka, hk''⟩ := Finset.mem_erase.mp hk'
        rw [hzero k (Finset.mem_filter.mp hk'').2 hka hkb, Nat.factorial_zero, Nat.cast_one]
    rw [hrest, mul_one]

/-- Covariance moment of the last column of $R_{n-1}$ (`CollinsMatsumoto20251024.tex:819`):
for $n \ge 2$ and $j, l \in \mathrm{Fin}(n - 1)$,
$\mathbb{E}[s_{j, n-1} \overline{s_{l, n-1}}] = \delta_{j, l} / (n - 1)$. -/
theorem reflection_last_col_cov_moment {n : ℕ} (hn : 2 ≤ n) (j l : Fin (n - 1)) :
    ∫ s : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n - 1))) 1,
        reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) j (lastIndex (by omega)) *
          starRingEnd ℂ
            (reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) l (lastIndex (by omega)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (n - 1))) =
      if j = l then 1 / ((n : ℂ) - 1) else 0 := by
  have hn1 : 1 ≤ n - 1 := by omega
  refine Eq.trans (integral_sphere_congr (fun s ↦
      (s : EuclideanSpace ℂ (Fin (n - 1))) j *
        starRingEnd ℂ ((s : EuclideanSpace ℂ (Fin (n - 1))) l)) fun s ↦ by
    have hs : ‖(s : EuclideanSpace ℂ (Fin (n - 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
    rw [reflectionMatrix_apply_last hn1 hs j, reflectionMatrix_apply_last hn1 hs l]) ?_
  by_cases hjl : j = l
  · subst hjl; simp only [↓reduceIte]
    let e : Fin (n - 1) → ℕ := fun k ↦ if k = j then 1 else 0
    refine Eq.trans (integral_sphere_congr (fun s ↦
        ∏ k : Fin (n - 1), (((‖(s : EuclideanSpace ℂ (Fin (n - 1))) k‖ : ℂ)) ^ (2 * e k)))
      fun s ↦ ?_) ?_
    · symm; rw [Finset.prod_eq_single j]
      · simp only [e, ↓reduceIte, mul_one]
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      · intro k _ hkj; simp [e, hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [sphere_monomial_norm_sq_moment hn1 e]
      have hnum : (∏ k : Fin (n - 1), ((e k).factorial : ℂ)) = 1 :=
        Finset.prod_eq_one fun k _ ↦ by by_cases hk : k = j <;> simp [e, hk]
      have hsum : (∑ k : Fin (n - 1), e k) = 1 := by simp [e]
      rw [hnum, hsum, risingFactorial_one, Nat.cast_sub (by omega : 1 ≤ n)]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjl]
    let e₁ : Fin (n - 1) → ℕ := fun k ↦ if k = j then 1 else 0
    let e₂ : Fin (n - 1) → ℕ := fun k ↦ if k = l then 1 else 0
    refine Eq.trans (integral_sphere_congr (fun s ↦
        ∏ k : Fin (n - 1), ((s : EuclideanSpace ℂ (Fin (n - 1))) k) ^ e₁ k *
          starRingEnd ℂ (((s : EuclideanSpace ℂ (Fin (n - 1))) k) ^ e₂ k)) fun s ↦ ?_)
      (sphere_monomial_moment_eq_zero_of_ne hn1 fun h ↦ by
        have := congrFun h j; simp [e₁, e₂, hjl] at this)
    symm
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_univ l⟩)]
    have hrest : (∏ k ∈ ((Finset.univ : Finset (Fin (n - 1))).erase j).erase l,
        ((s : EuclideanSpace ℂ (Fin (n - 1))) k) ^ e₁ k *
          starRingEnd ℂ (((s : EuclideanSpace ℂ (Fin (n - 1))) k) ^ e₂ k)) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        obtain ⟨hkl, hkj⟩ := Finset.mem_erase.mp hk
        simp [e₁, e₂, Finset.ne_of_mem_erase hkj, hkl]
    rw [hrest, mul_one]; simp [e₁, e₂, hjl, Ne.symm hjl]

private lemma cross_moment_off_diag_zero {n : ℕ} (hn : 2 ≤ n) {a b : Fin n}
    (ha : a < lastIndex (by omega : 1 ≤ n)) (hb : b < lastIndex (by omega : 1 ≤ n))
    (hab : a ≠ b) :
    let l := lastIndex (by omega : 1 ≤ n)
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) a b *
          reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
          starRingEnd ℂ
            (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) a l *
              reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l b)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
  have hn1 : 1 ≤ n := by omega
  change ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) a b *
        reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex hn1) (lastIndex hn1) *
        starRingEnd ℂ
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) a (lastIndex hn1) *
            reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex hn1) b)
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0
  let l := lastIndex hn1; have hal : a ≠ l := ne_of_lt ha; have hlb : l ≠ b := (ne_of_lt hb).symm
  have hcongr : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) a b *
        reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
        starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) a l *
          reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l b) =
        pMon ![a, l] ![b, l] ![a, l] ![l, b] x - pMon ![a] ![b] ![a, l] ![l, b] x :=
    fun x ↦ by
      rw [reflectionMatrix_apply_eq_one_sub _ a b, reflectionMatrix_apply_eq_one_sub _ l l,
        reflectionMatrix_apply_eq_one_sub _ a l, reflectionMatrix_apply_eq_one_sub _ l b]
      simp only [pMon, hab, hal, hlb, ↓reduceIte, Fin.prod_univ_succ, Fin.prod_univ_zero,
        Matrix.cons_val_zero, Matrix.cons_val_succ, map_mul, map_sub, map_zero]; ring
  have hne : ∀ k < lastIndex hn1, k ≠ a → k ≠ b → l ≠ k := fun _ hk _ _ ↦ (ne_of_lt hk).symm
  rw [integral_sphere_congr _ hcongr,
    integral_sub (integrable_pMon ![a, l] ![b, l] ![a, l] ![l, b])
      (integrable_pMon ![a] ![b] ![a, l] ![l, b]),
    pMon_integral_two hn1 ha hb ![a, l] ![b, l] ![a, l] ![l, b]
      ((isSeqPerm_iff_forall_seqMult_eq _ _).mpr fun k ↦ by
        simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty]; ring)
      (fun k hk hka hkb ↦ by
        simp [seqMult_append, seqMult_vecCons, hka.symm, hkb.symm, hne k hk hka hkb]),
    pMon_integral_two hn1 ha hb ![a] ![b] ![a, l] ![l, b]
      ((isSeqPerm_iff_forall_seqMult_eq _ _).mpr fun k ↦ by
        simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty]; ring)
      (fun k hk hka hkb ↦ by
        simp [seqMult_append, seqMult_vecCons, hka.symm, hkb.symm, hne k hk hka hkb])]
  simp only [hab, ↓reduceIte, seqMult_append, seqMult_vecCons, seqMult_vecEmpty,
    hal, hal.symm, hlb, hlb.symm, hab.symm, l]
  rw [risingFactorial_one, risingFactorial_two]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  field_simp [hn_ne, hn1_ne]; ring

private lemma cross_moment_diag_eq {n : ℕ} (hn : 2 ≤ n) {a : Fin n}
    (ha : a < lastIndex (by omega : 1 ≤ n)) :
    let l := lastIndex (by omega : 1 ≤ n)
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) a a *
          reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
          starRingEnd ℂ
            (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) a l *
              reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l a)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      -1 / ((n : ℂ) * ((n : ℂ) + 1)) := by
  have hn1 : 1 ≤ n := by omega
  change ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) a a *
        reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex hn1) (lastIndex hn1) *
        starRingEnd ℂ
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) a (lastIndex hn1) *
            reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex hn1) a)
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = -1 / ((n : ℂ) * ((n : ℂ) + 1))
  let l := lastIndex hn1; have hal : a ≠ l := ne_of_lt ha
  have hcongr : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) a a *
        reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
        starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) a l *
          reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l a) =
        (pMon ![] ![] ![a, l] ![l, a] x - pMon ![l] ![l] ![a, l] ![l, a] x) +
          (pMon ![a, l] ![a, l] ![a, l] ![l, a] x - pMon ![a] ![a] ![a, l] ![l, a] x) :=
    fun x ↦ by
      rw [reflectionMatrix_apply_eq_one_sub _ a a, reflectionMatrix_apply_eq_one_sub _ l l,
        reflectionMatrix_apply_eq_one_sub _ a l, reflectionMatrix_apply_eq_one_sub _ l a]
      simp only [pMon, hal, hal.symm, ↓reduceIte, Fin.prod_univ_succ, Fin.prod_univ_zero,
        Matrix.cons_val_zero, Matrix.cons_val_succ, map_mul, map_sub, map_zero]; ring
  have hp : ∀ {m : ℕ} (u : Fin m → Fin n),
      IsSeqPerm (Fin.append u ![l, a]) (Fin.append u ![a, l]) := fun u ↦
    (isSeqPerm_iff_forall_seqMult_eq _ _).mpr fun k ↦ by
      simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty]; ring
  have hne : ∀ k < lastIndex hn1, k ≠ a → l ≠ k := fun _ hk _ ↦ (ne_of_lt hk).symm
  rw [integral_sphere_congr (fun x ↦
      (pMon ![] ![] ![a, l] ![l, a] x - pMon ![l] ![l] ![a, l] ![l, a] x) +
        (pMon ![a, l] ![a, l] ![a, l] ![l, a] x - pMon ![a] ![a] ![a, l] ![l, a] x)) hcongr,
    integral_sphere_sub_add_sub (integrable_pMon ![] ![] ![a, l] ![l, a])
      (integrable_pMon ![l] ![l] ![a, l] ![l, a]) (integrable_pMon ![a] ![a] ![a, l] ![l, a])
      (integrable_pMon ![a, l] ![a, l] ![a, l] ![l, a]),
    pMon_integral_two hn1 ha ha ![] ![] ![a, l] ![l, a] (hp ![])
      (fun k hk hka _ ↦ by
        simp [seqMult_append, seqMult_vecCons, hka.symm, hne k hk hka]),
    pMon_integral_two hn1 ha ha ![l] ![l] ![a, l] ![l, a] (hp ![l])
      (fun k hk hka _ ↦ by
        simp [seqMult_append, seqMult_vecCons, hka.symm, hne k hk hka]),
    pMon_integral_two hn1 ha ha ![a, l] ![a, l] ![a, l] ![l, a] (hp ![a, l])
      (fun k hk hka _ ↦ by
        simp [seqMult_append, seqMult_vecCons, hka.symm, hne k hk hka]),
    pMon_integral_two hn1 ha ha ![a] ![a] ![a, l] ![l, a] (hp ![a])
      (fun k hk hka _ ↦ by
        simp [seqMult_append, seqMult_vecCons, hka.symm, hne k hk hka])]
  simp only [↓reduceIte, seqMult_append, seqMult_vecCons, seqMult_vecEmpty, hal, hal.symm, l,
    risingFactorial_zero, risingFactorial_one]
  rw [risingFactorial_two]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  norm_num; field_simp [hn_ne, hn1_ne]; ring

/-- Cross-entry moment of $R_n$ (`CollinsMatsumoto20251024.tex:820, 824-826`): for $n \ge 2$ and
$j \in \mathrm{Fin}(n - 1)$,
$\mathbb{E}[r_{n-1, j} r_{n, n} \overline{r_{n-1, n} r_{n, j}}]$ equals $0$ for $j < n - 2$ and
$-1 / (n(n + 1))$ at $j = n - 2$, proved via $R_n = I_n - P_n$ and `rankOneDiffMatrix_moment`. -/
theorem reflection_penult_last_cross_moment {n : ℕ} (hn : 2 ≤ n) (j : Fin (n - 1)) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
            (Fin.castLE (Nat.sub_le n 1) j) *
          reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
            (lastIndex (by omega)) *
          starRingEnd ℂ
            (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
                (lastIndex (by omega)) *
              reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
                (Fin.castLE (Nat.sub_le n 1) j))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if j.1 < n - 2 then 0 else -1 / ((n : ℂ) * ((n : ℂ) + 1)) := by
  by_cases hj : j.1 < n - 2
  · simp only [hj, ↓reduceIte]
    refine cross_moment_off_diag_zero hn (penultIndex_lt_lastIndex hn)
      (by rw [Fin.lt_def, lastIndex_val]; exact j.isLt) fun h ↦ ?_
    have hv := congrArg Fin.val h; rw [penultIndex_val] at hv; simp at hv; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    have hjeq : Fin.castLE (Nat.sub_le n 1) j = penultIndex hn := by
      apply Fin.ext; rw [penultIndex_val]; have := j.isLt; simp; omega
    rw [hjeq]; exact cross_moment_diag_eq hn (penultIndex_lt_lastIndex hn)

private lemma rankOneDiff_norm_sq_mul_last_refl_norm_sq {n : ℕ} (hn : 2 ≤ n) {a b : Fin n}
    (ha : a < lastIndex (by omega : 1 ≤ n)) (hb : b < lastIndex (by omega : 1 ≤ n)) :
    let l := lastIndex (by omega : 1 ≤ n)
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) a b *
          starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) a b)) *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
            starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (if a = b then 2 else 1) / ((n : ℂ) ^ 2 * ((n : ℂ) + 1)) := by
  have hn1 : 1 ≤ n := by omega
  change ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) a b *
        starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) a b)) *
        (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex hn1) (lastIndex hn1) *
          starRingEnd ℂ
            (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex hn1) (lastIndex hn1)))
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
    (if a = b then 2 else 1) / ((n : ℂ) ^ 2 * ((n : ℂ) + 1))
  let l := lastIndex hn1; have hal : a ≠ l := ne_of_lt ha; have hbl : b ≠ l := ne_of_lt hb
  have hcongr : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) a b *
        starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) a b)) *
        (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
          starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l)) =
        (pMon ![a] ![b] ![a] ![b] x - pMon ![a, l] ![b, l] ![a] ![b] x) +
          (pMon ![a, l] ![b, l] ![a, l] ![b, l] x - pMon ![a] ![b] ![a, l] ![b, l] x) :=
    fun x ↦ by
      rw [reflectionMatrix_apply_eq_one_sub _ l l]
      simp only [pMon, ↓reduceIte, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, map_sub, map_one]; ring
  have hne : ∀ k < lastIndex hn1, k ≠ a → k ≠ b → l ≠ k := fun _ hk _ _ ↦ (ne_of_lt hk).symm
  have hp₀ : IsSeqPerm (Fin.append ![a] ![b]) (Fin.append ![b] ![a]) :=
    (isSeqPerm_iff_forall_seqMult_eq _ _).mpr fun k ↦ by simp only [seqMult_append]; ring
  have hp₁ : IsSeqPerm (Fin.append ![a, l] ![b]) (Fin.append ![b, l] ![a]) :=
    (isSeqPerm_iff_forall_seqMult_eq _ _).mpr fun k ↦ by
      simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty]; ring
  have hp₂ : IsSeqPerm (Fin.append ![a, l] ![b, l]) (Fin.append ![b, l] ![a, l]) :=
    (isSeqPerm_iff_forall_seqMult_eq _ _).mpr fun k ↦ by simp only [seqMult_append]; ring
  have hp₃ : IsSeqPerm (Fin.append ![a] ![b, l]) (Fin.append ![b] ![a, l]) :=
    (isSeqPerm_iff_forall_seqMult_eq _ _).mpr fun k ↦ by
      simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty]; ring
  rw [integral_sphere_congr (fun x ↦
      (pMon ![a] ![b] ![a] ![b] x - pMon ![a, l] ![b, l] ![a] ![b] x) +
        (pMon ![a, l] ![b, l] ![a, l] ![b, l] x - pMon ![a] ![b] ![a, l] ![b, l] x)) hcongr,
    integral_sphere_sub_add_sub (integrable_pMon ![a] ![b] ![a] ![b])
      (integrable_pMon ![a, l] ![b, l] ![a] ![b])
      (integrable_pMon ![a] ![b] ![a, l] ![b, l])
      (integrable_pMon ![a, l] ![b, l] ![a, l] ![b, l]),
    pMon_integral_two hn1 ha hb ![a] ![b] ![a] ![b] hp₀
      (fun k _ hka hkb ↦ by
        simp [seqMult_append, seqMult_vecCons, hka.symm, hkb.symm]),
    pMon_integral_two hn1 ha hb ![a, l] ![b, l] ![a] ![b] hp₁
      (fun k hk hka hkb ↦ by
        simp [seqMult_append, seqMult_vecCons, hka.symm, hkb.symm, hne k hk hka hkb]),
    pMon_integral_two hn1 ha hb ![a, l] ![b, l] ![a, l] ![b, l] hp₂
      (fun k hk hka hkb ↦ by
        simp [seqMult_append, seqMult_vecCons, hka.symm, hkb.symm, hne k hk hka hkb]),
    pMon_integral_two hn1 ha hb ![a] ![b] ![a, l] ![b, l] hp₃
      (fun k hk hka hkb ↦ by
        simp [seqMult_append, seqMult_vecCons, hka.symm, hkb.symm, hne k hk hka hkb])]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, seqMult_append, seqMult_vecCons, seqMult_vecEmpty, hal, hal.symm, l,
      risingFactorial_one]
    rw [risingFactorial_two]; norm_num; field_simp [hn_ne, hn1_ne]; ring
  · simp only [hab, Ne.symm hab, ↓reduceIte, seqMult_append, seqMult_vecCons, seqMult_vecEmpty,
      hal, hal.symm, hbl, hbl.symm, l, risingFactorial_one]
    rw [risingFactorial_two]; norm_num; field_simp [hn_ne, hn1_ne]; ring

private lemma last_refl_norm_sq_moments {n : ℕ} (hn : 2 ≤ n) {a : Fin n}
    (ha : a < lastIndex (by omega : 1 ≤ n)) :
    let l := lastIndex (by omega : 1 ≤ n)
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
          starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 1 / (n : ℂ)) ∧
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) a a *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
            starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      1 / ((n : ℂ) * ((n : ℂ) + 1))) := by
  have hn1 : 1 ≤ n := by omega
  change (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex hn1) (lastIndex hn1) *
          starRingEnd ℂ
            (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex hn1) (lastIndex hn1))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 1 / (n : ℂ)) ∧
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) a a *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex hn1) (lastIndex hn1) *
            starRingEnd ℂ
              (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex hn1) (lastIndex hn1)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      1 / ((n : ℂ) * ((n : ℂ) + 1)))
  let l := lastIndex hn1
  have hal : a ≠ l := ne_of_lt ha
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hne : ∀ k < lastIndex hn1, k ≠ a → l ≠ k := fun _ hk _ ↦ (ne_of_lt hk).symm
  refine ⟨?_, ?_⟩
  · have hcongr : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
          starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l) =
          (pMon (d := n) ![] ![] ![] ![] x - pMon ![l] ![l] ![] ![] x) +
            (pMon ![l] ![l] ![l] ![l] x - pMon ![] ![] ![l] ![l] x) := fun x ↦ by
      rw [reflectionMatrix_apply_eq_one_sub _ l l]
      simp only [pMon, ↓reduceIte, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
        map_sub, map_one]; ring
    rw [integral_sphere_congr (fun x ↦
        (pMon (d := n) ![] ![] ![] ![] x - pMon ![l] ![l] ![] ![] x) +
          (pMon ![l] ![l] ![l] ![l] x - pMon ![] ![] ![l] ![l] x)) hcongr,
      integral_sphere_sub_add_sub (integrable_pMon (d := n) ![] ![] ![] ![])
        (integrable_pMon ![l] ![l] ![] ![]) (integrable_pMon ![] ![] ![l] ![l])
        (integrable_pMon ![l] ![l] ![l] ![l]),
      pMon_integral_two hn1 ha ha ![] ![] ![] ![] (isSeqPerm_refl _) (fun _ _ _ _ ↦ by simp),
      pMon_integral_two hn1 ha ha ![l] ![l] ![] ![] (isSeqPerm_refl _)
        (fun k hk hka _ ↦ by simp [seqMult_append, seqMult_vecCons, hne k hk hka]),
      pMon_integral_two hn1 ha ha ![l] ![l] ![l] ![l] (isSeqPerm_refl _)
        (fun k hk hka _ ↦ by simp [seqMult_append, seqMult_vecCons, hne k hk hka]),
      pMon_integral_two hn1 ha ha ![] ![] ![l] ![l] (isSeqPerm_refl _)
        (fun k hk hka _ ↦ by simp [seqMult_append, seqMult_vecCons, hne k hk hka])]
    simp only [↓reduceIte, seqMult_append, seqMult_vecCons, seqMult_vecEmpty, hal.symm, l,
      risingFactorial_zero, risingFactorial_one]
    rw [risingFactorial_two]; norm_num; field_simp [hn_ne]; ring
  · have hcongr : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) a a *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
            starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l)) =
          (pMon ![a] ![a] ![] ![] x - pMon ![a, l] ![a, l] ![] ![] x) +
            (pMon ![a, l] ![a, l] ![l] ![l] x - pMon ![a] ![a] ![l] ![l] x) := fun x ↦ by
      rw [reflectionMatrix_apply_eq_one_sub _ l l]
      simp only [pMon, ↓reduceIte, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, map_sub, map_one]; ring
    rw [integral_sphere_congr (fun x ↦
        (pMon ![a] ![a] ![] ![] x - pMon ![a, l] ![a, l] ![] ![] x) +
          (pMon ![a, l] ![a, l] ![l] ![l] x - pMon ![a] ![a] ![l] ![l] x)) hcongr,
      integral_sphere_sub_add_sub (integrable_pMon ![a] ![a] ![] ![])
        (integrable_pMon ![a, l] ![a, l] ![] ![]) (integrable_pMon ![a] ![a] ![l] ![l])
        (integrable_pMon ![a, l] ![a, l] ![l] ![l]),
      pMon_integral_two hn1 ha ha ![a] ![a] ![] ![] (isSeqPerm_refl _)
        (fun _ _ hka _ ↦ by simp [seqMult_append, seqMult_vecCons, hka.symm]),
      pMon_integral_two hn1 ha ha ![a, l] ![a, l] ![] ![] (isSeqPerm_refl _)
        (fun k hk hka _ ↦ by
          simp [seqMult_append, seqMult_vecCons, hka.symm, hne k hk hka]),
      pMon_integral_two hn1 ha ha ![a, l] ![a, l] ![l] ![l] (isSeqPerm_refl _)
        (fun k hk hka _ ↦ by
          simp [seqMult_append, seqMult_vecCons, hka.symm, hne k hk hka]),
      pMon_integral_two hn1 ha ha ![a] ![a] ![l] ![l] (isSeqPerm_refl _)
        (fun k hk hka _ ↦ by
          simp [seqMult_append, seqMult_vecCons, hka.symm, hne k hk hka])]
    simp only [↓reduceIte, seqMult_append, seqMult_vecCons, seqMult_vecEmpty, hal, hal.symm, l,
      risingFactorial_zero, risingFactorial_one]
    rw [risingFactorial_two]; norm_num; field_simp [hn_ne, hn1_ne]; ring

/-- Norm-square moment of $r_{n-1, j} r_{n, n}$ (`CollinsMatsumoto20251024.tex:848-852`, see also
`\label{example:two_r}`): for $n \ge 2$ and $j \in \mathrm{Fin}(n - 1)$,
$\mathbb{E}[|r_{n-1, j} r_{n, n}|^2]$ equals $1 / (n^2(n + 1))$ when $j < n - 2$ and
$(n^2 - n + 2) / (n^2(n + 1))$ at $j = n - 2$, proved via $R_n = I_n - P_n$ and
`rankOneDiffMatrix_moment`. -/
theorem reflection_penult_last_norm_sq_moment {n : ℕ} (hn : 2 ≤ n) (j : Fin (n - 1)) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
            (Fin.castLE (Nat.sub_le n 1) j) *
          reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
            (lastIndex (by omega))) *
          starRingEnd ℂ
            (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
                (Fin.castLE (Nat.sub_le n 1) j) *
              reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
                (lastIndex (by omega)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if j.1 < n - 2 then 1 / ((n : ℂ) ^ 2 * ((n : ℂ) + 1))
      else ((n : ℂ) ^ 2 - (n : ℂ) + 2) / ((n : ℂ) ^ 2 * ((n : ℂ) + 1)) := by
  let p := penultIndex hn; let l := lastIndex (by omega : 1 ≤ n)
  let j' := Fin.castLE (Nat.sub_le n 1) j
  by_cases hj : j.1 < n - 2
  · simp only [hj, ↓reduceIte]
    have hpj : p ≠ j' := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [p, j'] at hv; rw [penultIndex_val] at hv; omega
    have hcongr : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) p j' *
          reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l) *
          starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) p j' *
            reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l) =
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p j' *
          starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p j')) *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
            starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l)) := fun x ↦ by
      rw [reflectionMatrix_apply_eq_one_sub _ p j']
      simp only [hpj, ↓reduceIte, zero_sub, map_mul, map_neg]; ring
    rw [integral_sphere_congr _ hcongr,
      rankOneDiff_norm_sq_mul_last_refl_norm_sq hn (penultIndex_lt_lastIndex hn)
        (by rw [Fin.lt_def, lastIndex_val]; exact j.isLt),
      ite_eq_right_iff.mpr fun h ↦ absurd h hpj]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    have hjeq : j' = p := by
      apply Fin.ext; dsimp [j', p]; rw [penultIndex_val]; have := j.isLt; omega
    change ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) p j' *
          reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l) *
          starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) p j' *
            reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = _
    rw [hjeq]
    let RL : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ := fun x ↦
      reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l *
        starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l)
    have hRL_meas : Measurable RL := (measurable_reflectionMatrix_entry l l).mul
      (Complex.continuous_conj.measurable.comp (measurable_reflectionMatrix_entry l l))
    have hRL_le : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ‖RL x‖ ≤ 1 := fun x ↦ by
      dsimp [RL]; rw [norm_mul, Complex.norm_conj]
      have h1 := norm_reflectionMatrix_entry_le_one x l l
      nlinarith [norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l)]
    have hRL_int : Integrable RL (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) :=
      Integrable.of_bound hRL_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hRL_le)
    have hP_int : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p * RL x)
        (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) :=
      Integrable.of_bound ((measurable_rankOneDiff_entry p p).mul hRL_meas).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul]; have h1 := hRL_le x
          nlinarith [norm_rankOneDiffMatrix_apply_le_two (x := x) p p, norm_nonneg (RL x)])
    have hPc_int : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p) * RL x)
        (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) :=
      Integrable.of_bound ((Complex.continuous_conj.measurable.comp
        (measurable_rankOneDiff_entry p p)).mul hRL_meas).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul, Complex.norm_conj]; have h1 := hRL_le x
          nlinarith [norm_rankOneDiffMatrix_apply_le_two (x := x) p p, norm_nonneg (RL x)])
    have hPP_int : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p *
          starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p)) * RL x)
        (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) :=
      Integrable.of_bound (((measurable_rankOneDiff_entry p p).mul
        (Complex.continuous_conj.measurable.comp (measurable_rankOneDiff_entry p p))).mul
        hRL_meas).aestronglyMeasurable 4
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul, norm_mul, Complex.norm_conj]
          have h1 := hRL_le x; have hp2 := norm_rankOneDiffMatrix_apply_le_two (x := x) p p
          have hpp : ‖rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p‖ *
              ‖rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p‖ ≤ 4 := by
            nlinarith [norm_nonneg (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p)]
          nlinarith [norm_nonneg (RL x)])
    have hcongr : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) p p *
          reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l) *
          starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) p p *
            reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l) =
        (RL x - rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p * RL x) +
          ((rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p *
              starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p)) * RL x -
            starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p) * RL x) :=
      fun x ↦ by
        dsimp only [RL]; rw [reflectionMatrix_apply_eq_one_sub _ p p]
        simp only [↓reduceIte, map_mul, map_sub, map_one]; ring
    rw [integral_sphere_congr _ hcongr,
      integral_sphere_sub_add_sub hRL_int hP_int hPc_int hPP_int]
    obtain ⟨hm_RL, hm_P⟩ := last_refl_norm_sq_moments hn (penultIndex_lt_lastIndex hn)
    have hm_Pc : ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p) * RL x
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
        1 / ((n : ℂ) * ((n : ℂ) + 1)) := by
      have hconj_eq : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p) * RL x =
          starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) p p * RL x) :=
        fun x ↦ by dsimp [RL]; simp [mul_comm]
      rw [integral_sphere_congr _ hconj_eq, integral_conj, hm_P]; simp
    have hm_PP := rankOneDiff_norm_sq_mul_last_refl_norm_sq hn
      (penultIndex_lt_lastIndex hn) (penultIndex_lt_lastIndex hn)
    dsimp only [RL]
    rw [hm_RL, hm_P, hm_Pc, hm_PP]; simp only [↓reduceIte]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    field_simp [hn_ne, hn1_ne]; ring

/-! ### 4. Worked Haar Moment Calculations (`CollinsMatsumoto20251024.tex:808-861`) -/

private lemma haar_two_moment_eq_weingartenFun {n : ℕ} (hn : 2 ≤ n) (τ₀ : Equiv.Perm (Fin 2)) :
    let idx : Fin 2 → Fin n := ![penultIndex hn, lastIndex (by omega)]
    ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin 2, U.1 (idx r) (idx r)) *
          (∏ r : Fin 2, starRingEnd ℂ (U.1 (idx r) (idx (τ₀ r))))
        ∂haarProb (Matrix.unitaryGroup (Fin n) ℂ) =
      weingartenFun (n : ℂ) τ₀ := by
  intro idx
  have hinj : Function.Injective idx := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl |
      exact absurd hab (penultIndex_ne_lastIndex hn) |
      exact absurd hab.symm (penultIndex_ne_lastIndex hn)
  rw [unitaryWeingarten_formula]
  have hsingle : ∀ (ρ π : Equiv.Perm (Fin 2)),
      (∏ r : Fin 2, if idx (ρ r) = idx (π r) then (1 : ℂ) else 0) =
        if ρ = π then 1 else 0 := fun ρ π ↦ by
    by_cases h : ρ = π
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      have hne : ¬ ∀ r : Fin 2, ρ r = π r := fun hall ↦ h (Equiv.Perm.ext hall)
      push Not at hne; obtain ⟨r, hr⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hinj.ne hr])
  have h1 : ∀ σ : Equiv.Perm (Fin 2),
      (∏ r : Fin 2, if idx (σ r) = idx r then (1 : ℂ) else 0) = if σ = 1 then 1 else 0 :=
    fun σ ↦ hsingle σ 1
  have h2 : ∀ τ : Equiv.Perm (Fin 2),
      (∏ r : Fin 2, if idx (τ r) = idx (τ₀ r) then (1 : ℂ) else 0) = if τ = τ₀ then 1 else 0 :=
    fun τ ↦ hsingle τ τ₀
  simp_rw [h1, h2]
  simp [Weingarten.weingartenFun_inv]

private lemma integrable_refl_four_prod {d : ℕ} (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Fin d) :
    Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₁ b₁ *
        reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₂ b₂ *
        starRingEnd ℂ
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₃ b₃ *
            reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₄ b₄))
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin d))) := by
  have hm := ((measurable_reflectionMatrix_entry a₁ b₁).mul
    (measurable_reflectionMatrix_entry a₂ b₂)).mul
    (Complex.continuous_conj.measurable.comp
      ((measurable_reflectionMatrix_entry a₃ b₃).mul
        (measurable_reflectionMatrix_entry a₄ b₄)))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul]
  have h1 := norm_reflectionMatrix_entry_le_one x a₁ b₁
  have h2 := norm_reflectionMatrix_entry_le_one x a₂ b₂
  have h3 := norm_reflectionMatrix_entry_le_one x a₃ b₃
  have h4 := norm_reflectionMatrix_entry_le_one x a₄ b₄
  have h12 : ‖reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₁ b₁‖ *
      ‖reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₂ b₂‖ ≤ 1 := by
    nlinarith [norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₁ b₁),
      norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₂ b₂)]
  have h34 : ‖reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₃ b₃‖ *
      ‖reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₄ b₄‖ ≤ 1 := by
    nlinarith [norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₃ b₃),
      norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₄ b₄)]
  nlinarith [mul_nonneg (norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₁ b₁))
    (norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₂ b₂)),
    mul_nonneg (norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₃ b₃))
    (norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₄ b₄))]

private lemma integrable_refl_two_prod {d : ℕ} (a₁ b₁ a₂ b₂ : Fin d) :
    Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₁ b₁ *
        starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₂ b₂))
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin d))) := by
  have hm := (measurable_reflectionMatrix_entry a₁ b₁).mul
    (Complex.continuous_conj.measurable.comp (measurable_reflectionMatrix_entry a₂ b₂))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_conj]
  have h1 := norm_reflectionMatrix_entry_le_one x a₁ b₁
  have h2 := norm_reflectionMatrix_entry_le_one x a₂ b₂
  nlinarith [norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₁ b₁),
    norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin d)) a₂ b₂)]

private lemma integral_sphere_twoStep_bilinear {n : ℕ} (hn : 2 ≤ n)
    (AR : Fin (n - 1) → Fin (n - 1) → Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ)
    (hAR : ∀ j l, Integrable (AR j l) (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    (G : (Fin n → ℂ) → (Fin n → ℂ) → ℂ) (hG : Continuous (Function.uncurry G))
    (hexp : ∀ (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
        (s : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n - 1))) 1),
      G (fun i ↦ ∑ j : Fin (n - 1),
            reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i (Fin.castLE (Nat.sub_le n 1) j) *
              reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) j (lastIndex (by omega)))
        (fun i ↦ reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i (lastIndex (by omega))) =
      ∑ j : Fin (n - 1), ∑ l : Fin (n - 1), AR j l x *
        (reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) j (lastIndex (by omega)) *
          starRingEnd ℂ
            (reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) l (lastIndex (by omega))))) :
    ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        G (fun i ↦ U.1 i (penultIndex hn)) (fun i ↦ U.1 i (lastIndex (by omega)))
        ∂haarProb (Matrix.unitaryGroup (Fin n) ℂ) =
      ∑ j : Fin (n - 1), ∑ l : Fin (n - 1),
        (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          AR j l x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) *
          (∫ s : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n - 1))) 1,
            reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) j (lastIndex (by omega)) *
              starRingEnd ℂ
                (reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) l (lastIndex (by omega)))
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (n - 1)))) := by
  let l_pred := lastIndex (by omega : 1 ≤ n - 1)
  rw [integral_haar_last_two_cols_eq hn G hG]
  have hinner : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (∫ s : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n - 1))) 1,
        G (fun i ↦ ∑ j : Fin (n - 1),
              reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i (Fin.castLE (Nat.sub_le n 1) j) *
                reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) j l_pred)
          (fun i ↦ reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i (lastIndex (by omega)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (n - 1)))) =
      ∑ j : Fin (n - 1), ∑ l : Fin (n - 1), AR j l x *
        ∫ s : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n - 1))) 1,
          reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) j l_pred *
            starRingEnd ℂ (reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) l l_pred)
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (n - 1))) := fun x ↦ by
    rw [integral_sphere_congr _ (hexp x),
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦
        (integrable_refl_two_prod j l_pred l l_pred).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦
      (integrable_refl_two_prod j l_pred l l_pred).const_mul _]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  rw [integral_sphere_congr _ hinner,
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ (hAR j l).mul_const _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ (hAR j l).mul_const _]
  exact Finset.sum_congr rfl fun l _ ↦ integral_mul_const _ _

/-- Factored reflection-sum expansion of
$\mathbb{E}[u_{n-1, n-1} u_{n, n} \overline{u_{n-1, n} u_{n, n-1}}]$
(`CollinsMatsumoto20251024.tex:813-815`). -/
theorem haar_penult_last_swap_moment_eq_reflection_sum {n : ℕ} (hn : 2 ≤ n) :
    ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        U.1 (penultIndex hn) (penultIndex hn) *
          U.1 (lastIndex (by omega)) (lastIndex (by omega)) *
          starRingEnd ℂ
            (U.1 (penultIndex hn) (lastIndex (by omega)) *
              U.1 (lastIndex (by omega)) (penultIndex hn))
        ∂haarProb (Matrix.unitaryGroup (Fin n) ℂ) =
      ∑ j : Fin (n - 1), ∑ l : Fin (n - 1),
        (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
            reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
                (Fin.castLE (Nat.sub_le n 1) j) *
              reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
                (lastIndex (by omega)) *
              starRingEnd ℂ
                (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
                    (lastIndex (by omega)) *
                  reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
                    (Fin.castLE (Nat.sub_le n 1) l))
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) *
          (∫ s : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n - 1))) 1,
              reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) j (lastIndex (by omega)) *
                starRingEnd ℂ
                  (reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) l (lastIndex (by omega)))
              ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (n - 1)))) := by
  let p := penultIndex hn; let l_n := lastIndex (by omega : 1 ≤ n)
  let l_pred := lastIndex (by omega : 1 ≤ n - 1)
  let G : (Fin n → ℂ) → (Fin n → ℂ) → ℂ := fun c₁ c₂ ↦
    c₁ p * c₂ l_n * starRingEnd ℂ (c₂ p * c₁ l_n)
  have hG : Continuous (Function.uncurry G) :=
    (((continuous_apply p).comp continuous_fst).mul
      ((continuous_apply l_n).comp continuous_snd)).mul
      (Complex.continuous_conj.comp (((continuous_apply p).comp continuous_snd).mul
        ((continuous_apply l_n).comp continuous_fst)))
  let AR (j l : Fin (n - 1)) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : ℂ :=
    reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) p (Fin.castLE (Nat.sub_le n 1) j) *
      reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l_n l_n *
      starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) p l_n *
        reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l_n (Fin.castLE (Nat.sub_le n 1) l))
  exact integral_sphere_twoStep_bilinear hn AR
    (fun j l ↦ integrable_refl_four_prod p (Fin.castLE (Nat.sub_le n 1) j) l_n l_n p l_n
      l_n (Fin.castLE (Nat.sub_le n 1) l))
    G hG fun x s ↦ by
      dsimp only [G, AR]
      rw [map_mul, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [map_mul]; ring

/-- Worked calculation of the swap Haar unitary moment via complex reflections
(`CollinsMatsumoto20251024.tex:808-835`): for $n \ge 2$, the Haar expectation
$\mathbb{E}[u_{n-1, n-1} u_{n, n} \overline{u_{n-1, n} u_{n, n-1}}]$ equals the factored
reflection sum, evaluates via reflection moments to $-1 / (n(n + 1)(n - 1))$, and equals
$\mathrm{Wg}_{2, n}((1\ 2))$. -/
theorem haar_penult_last_swap_moment_via_reflections {n : ℕ} (hn : 2 ≤ n) :
    let I := ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
      U.1 (penultIndex hn) (penultIndex hn) *
        U.1 (lastIndex (by omega)) (lastIndex (by omega)) *
        starRingEnd ℂ
          (U.1 (penultIndex hn) (lastIndex (by omega)) *
            U.1 (lastIndex (by omega)) (penultIndex hn))
      ∂haarProb (Matrix.unitaryGroup (Fin n) ℂ)
    (I =
      ∑ j : Fin (n - 1), ∑ l : Fin (n - 1),
        (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
            reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
                (Fin.castLE (Nat.sub_le n 1) j) *
              reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
                (lastIndex (by omega)) *
              starRingEnd ℂ
                (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
                    (lastIndex (by omega)) *
                  reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
                    (Fin.castLE (Nat.sub_le n 1) l))
            ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) *
          (∫ s : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n - 1))) 1,
              reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) j (lastIndex (by omega)) *
                starRingEnd ℂ
                  (reflectionMatrix (s : EuclideanSpace ℂ (Fin (n - 1))) l (lastIndex (by omega)))
              ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin (n - 1))))) ∧
    (I = -1 / ((n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) - 1))) ∧
    (I = weingartenFun (n : ℂ) (Equiv.swap (0 : Fin 2) 1)) := by
  intro I
  have hsum := haar_penult_last_swap_moment_eq_reflection_sum hn
  have hval : I = -1 / ((n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) - 1)) := by
    dsimp only [I]; rw [hsum]; simp_rw [reflection_last_col_cov_moment hn]
    have hdiag : ∀ j : Fin (n - 1),
        (∑ l : Fin (n - 1),
          (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
              reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
                  (Fin.castLE (Nat.sub_le n 1) j) *
                reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
                  (lastIndex (by omega)) *
                starRingEnd ℂ
                  (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
                      (lastIndex (by omega)) *
                    reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
                      (Fin.castLE (Nat.sub_le n 1) l))
              ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) *
            if j = l then 1 / ((n : ℂ) - 1) else 0) =
        (if j.1 < n - 2 then 0 else -1 / ((n : ℂ) * ((n : ℂ) + 1))) *
          (1 / ((n : ℂ) - 1)) := fun j ↦ by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]; rw [reflection_penult_last_cross_moment hn j]
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hdiag]
    rw [Finset.sum_eq_single (lastIndex (by omega : 1 ≤ n - 1))]
    · have hnot : ¬ (lastIndex (by omega : 1 ≤ n - 1)).1 < n - 2 := by
        rw [lastIndex_val]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
      have hnm1_ne : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
      field_simp [hn_ne, hn1_ne, hnm1_ne]
    · intro j _ hjne
      have hjlt : j.1 < n - 2 := by
        have := j.isLt
        have hne_val : j.1 ≠ n - 2 := fun hv ↦ hjne (Fin.ext (by rw [lastIndex_val]; omega))
        omega
      simp [hjlt]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hwg : I = weingartenFun (n : ℂ) (Equiv.swap (0 : Fin 2) 1) := by
    rw [← haar_two_moment_eq_weingartenFun hn (Equiv.swap (0 : Fin 2) 1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp [Fin.prod_univ_two, mul_assoc]
  exact ⟨hsum, hval, hwg⟩

/-- Factored single-sum reflection expansion of
$\mathbb{E}[|u_{n-1, n-1} u_{n, n}|^2]$ (`CollinsMatsumoto20251024.tex:841-844`). -/
theorem haar_penult_last_diag_moment_eq_reflection_sum {n : ℕ} (hn : 2 ≤ n) :
    ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        U.1 (penultIndex hn) (penultIndex hn) *
          U.1 (lastIndex (by omega)) (lastIndex (by omega)) *
          starRingEnd ℂ
            (U.1 (penultIndex hn) (penultIndex hn) *
              U.1 (lastIndex (by omega)) (lastIndex (by omega)))
        ∂haarProb (Matrix.unitaryGroup (Fin n) ℂ) =
      (1 / ((n : ℂ) - 1)) * ∑ j : Fin (n - 1),
        ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
              (Fin.castLE (Nat.sub_le n 1) j) *
            reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
              (lastIndex (by omega))) *
            starRingEnd ℂ
              (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
                  (Fin.castLE (Nat.sub_le n 1) j) *
                reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
                  (lastIndex (by omega)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  let p := penultIndex hn; let l_n := lastIndex (by omega : 1 ≤ n)
  let G : (Fin n → ℂ) → (Fin n → ℂ) → ℂ := fun c₁ c₂ ↦
    c₁ p * c₂ l_n * starRingEnd ℂ (c₁ p * c₂ l_n)
  have hG : Continuous (Function.uncurry G) :=
    (((continuous_apply p).comp continuous_fst).mul
      ((continuous_apply l_n).comp continuous_snd)).mul
      (Complex.continuous_conj.comp (((continuous_apply p).comp continuous_fst).mul
        ((continuous_apply l_n).comp continuous_snd)))
  let AR (j l : Fin (n - 1)) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : ℂ :=
    (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) p (Fin.castLE (Nat.sub_le n 1) j) *
      reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l_n l_n) *
      starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) p
          (Fin.castLE (Nat.sub_le n 1) l) *
        reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l_n l_n)
  rw [integral_sphere_twoStep_bilinear hn AR
    (fun j l ↦ integrable_refl_four_prod p (Fin.castLE (Nat.sub_le n 1) j) l_n l_n
      p (Fin.castLE (Nat.sub_le n 1) l) l_n l_n)
    G hG fun x s ↦ by
      dsimp only [G, AR]
      simp_rw [map_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [map_mul]; ring]
  simp_rw [reflection_last_col_cov_moment hn]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, AR]
    rw [mul_comm _ (1 / ((n : ℂ) - 1))]
  · intro l _ hlj; simp [Ne.symm hlj]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Worked calculation of the diagonal Haar unitary moment via complex reflections
(`CollinsMatsumoto20251024.tex:838-861`): for $n \ge 2$, the Haar expectation
$\mathbb{E}[u_{n-1, n-1} u_{n, n} \overline{u_{n-1, n-1} u_{n, n}}]$ equals the reduced
reflection sum, evaluates via reflection moments to $1 / ((n - 1)(n + 1))$, and equals
$\mathrm{Wg}_{2, n}(e_2)$. -/
theorem haar_penult_last_diag_moment_via_reflections {n : ℕ} (hn : 2 ≤ n) :
    let I := ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
      U.1 (penultIndex hn) (penultIndex hn) *
        U.1 (lastIndex (by omega)) (lastIndex (by omega)) *
        starRingEnd ℂ
          (U.1 (penultIndex hn) (penultIndex hn) *
            U.1 (lastIndex (by omega)) (lastIndex (by omega)))
      ∂haarProb (Matrix.unitaryGroup (Fin n) ℂ)
    (I =
      (1 / ((n : ℂ) - 1)) * ∑ j : Fin (n - 1),
        ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
              (Fin.castLE (Nat.sub_le n 1) j) *
            reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
              (lastIndex (by omega))) *
            starRingEnd ℂ
              (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (penultIndex hn)
                  (Fin.castLE (Nat.sub_le n 1) j) *
                reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (lastIndex (by omega))
                  (lastIndex (by omega)))
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) ∧
    (I = 1 / (((n : ℂ) - 1) * ((n : ℂ) + 1))) ∧
    (I = weingartenFun (n : ℂ) (1 : Equiv.Perm (Fin 2))) := by
  intro I
  have hsum := haar_penult_last_diag_moment_eq_reflection_sum hn
  have hval : I = 1 / (((n : ℂ) - 1) * ((n : ℂ) + 1)) := by
    dsimp only [I]; rw [hsum]; simp_rw [reflection_penult_last_norm_sq_moment hn]
    have hn1' : 1 ≤ n - 1 := by omega
    let l_pred := lastIndex hn1'
    let S := (Finset.univ : Finset (Fin (n - 1))).filter fun j ↦ j.1 < n - 2
    have hmem_not : l_pred ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, l_pred, lastIndex_val]; omega
    have hins : insert l_pred S = Finset.univ := by
      ext j; simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      by_cases hlt : j.1 < n - 2
      · exact Or.inr hlt
      · left; apply Fin.ext; rw [lastIndex_val]; have := j.isLt; omega
    have hcard_S : S.card = n - 2 := by
      have hc := congrArg Finset.card hins
      rw [Finset.card_insert_of_notMem hmem_not, Finset.card_univ, Fintype.card_fin] at hc
      have hcard_eq : S.card + 1 = n - 1 := by simpa [add_comm] using hc
      omega
    rw [← hins, Finset.sum_insert hmem_not]
    have hl_not : ¬ l_pred.1 < n - 2 := by rw [lastIndex_val]; omega
    have hsum_S : (∑ j ∈ S,
        if j.1 < n - 2 then 1 / ((n : ℂ) ^ 2 * ((n : ℂ) + 1))
        else ((n : ℂ) ^ 2 - (n : ℂ) + 2) / ((n : ℂ) ^ 2 * ((n : ℂ) + 1))) =
        ((n : ℂ) - 2) * (1 / ((n : ℂ) ^ 2 * ((n : ℂ) + 1))) := by
      have hcongr : (∑ j ∈ S,
          if j.1 < n - 2 then 1 / ((n : ℂ) ^ 2 * ((n : ℂ) + 1))
          else ((n : ℂ) ^ 2 - (n : ℂ) + 2) / ((n : ℂ) ^ 2 * ((n : ℂ) + 1))) =
          ∑ _j ∈ S, (1 / ((n : ℂ) ^ 2 * ((n : ℂ) + 1))) :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_filter.mp hj).2 h
      rw [hcongr, Finset.sum_const, hcard_S, nsmul_eq_mul, Nat.cast_sub hn]; push_cast; rfl
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl_not, hsum_S]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    have hnm1_ne : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
    field_simp [hn_ne, hn1_ne, hnm1_ne]; ring
  have hwg : I = weingartenFun (n : ℂ) (1 : Equiv.Perm (Fin 2)) := by
    rw [← haar_two_moment_eq_weingartenFun hn (1 : Equiv.Perm (Fin 2))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp [Fin.prod_univ_two, mul_assoc]
  exact ⟨hsum, hval, hwg⟩

end Papers.arxiv_2510_21186

end
